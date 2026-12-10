#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Turn gfx1250 rj_isa_diff region pairs into Lean equivalence proofs (docs/auto.md).

For each entry of oracle/isadiff/cdna5/auto/manifest.json the generator reads the case (the
region's code and contract, as `export_lean.py --arch cdna5` does), decodes both sides with the
Lean describe helper (`RjIsa.Logic.Cdna5.Auto.Describe`), picks each instruction's family lemma
(`RjIsa.Logic.Cdna5.Auto.Family`) and writes

  RjIsa/Logic/Export/Cdna5/Auto/Gen/<Module>.lean   the exported goal (unless the cdna5 export
                                                    already has it: `goal` in the manifest)
  RjIsa/Logic/Export/Cdna5/Auto/<Module>.lean       the proof: per-instruction `InstOk`, the two
                                                    programs, the V5 `equivAt`/`equiv`, the
                                                    machine theorem, `goal_holds`, `keep_holds`

Commands (run on nod, from the repository root):

  auto5.py prove [--only M ...] [--manifest F] [--out-status F]
      generate, elaborate each proof module (`lake env lean`), print one line per entry:
      PROVED (elaboration time), FAILED instruction k <mnemonic>: <reason>, or FAILED compare
      <live-out>: <residual goal>; write the status file (default
      oracle/isadiff/cdna5/auto/status.json), keep the modules that prove and the index
      RjIsa/Logic/Export/Cdna5/Auto.lean.
  auto5.py gen [--check]
      regenerate the goal modules, the proof modules of the entries the status file lists as
      PROVED and the index, without elaborating; --check compares them with the tree.
"""

import argparse
import json
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import export_lean  # noqa: E402

MANIFEST = ROOT / "oracle/isadiff/cdna5/auto/manifest.json"
STATUS = ROOT / "oracle/isadiff/cdna5/auto/status.json"
OUT_DIR = ROOT / "RjIsa/Logic/Export/Cdna5/Auto"
GEN_DIR = OUT_DIR / "Gen"
INDEX = ROOT / "RjIsa/Logic/Export/Cdna5/Auto.lean"
NS = "RjIsa.Logic.Export.Cdna5.Auto"

# Lane-wise unary entries: entry -> (MirrorU lemma, lane function).
MIRROR_U = {
    "rj_arith_v_mov_b32_w32": ("mirrorU_mov", "id"),
}
# Lane-wise binary entries: entry -> (MirrorB lemma, lane function).
MIRROR_B = {
    "rj_arith_v_and_b32_w32": ("mirrorB_and", "(· &&& ·)"),
    "rj_arith_v_or_b32_w32": ("mirrorB_or", "(· ||| ·)"),
    "rj_arith_v_xor_b32_w32": ("mirrorB_xor", "(· ^^^ ·)"),
    "rj_arith_v_add_nc_u32_w32": ("mirrorB_add", "addNc"),
}


class Fail(Exception):
    pass


def lean_env():
    import os
    env = dict(os.environ)
    env["PATH"] = f"{Path.home()}/.elan/bin:{Path.home()}/.local/bin:" + env.get("PATH", "")
    env.setdefault("LEAN_NUM_THREADS", "6")
    return env


def run_lean(path):
    """Elaborate one file; (ok, output, seconds)."""
    t0 = time.monotonic()
    p = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, env=lean_env(),
                       capture_output=True, text=True)
    return p.returncode == 0, p.stdout + p.stderr, time.monotonic() - t0


def describe(words):
    """The describe helper's JSON objects for a window."""
    if not words:
        return []
    arr = ", ".join(f"0x{w:08x}#32" for w in words)
    src = ("import RjIsa.Logic.Cdna5.Auto.Describe\n"
           f"#eval (RjIsa.Logic.Cdna5.Auto.Describe.describe #[{arr}]).forM IO.println\n")
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT / ".lake", delete=False) as f:
        f.write(src)
        tmp = Path(f.name)
    try:
        ok, out, _ = run_lean(tmp)
    finally:
        tmp.unlink()
    if not ok:
        raise Fail(f"describe failed: {out[:400]}")
    return [json.loads(line) for line in out.splitlines() if line.startswith("{")]


def bv(v):
    return f"0x{int(v, 16):x}#32"


def src_term(o):
    """(SrcK term, SrcIs proof) of a decoded source, or None."""
    if o["vgpr"] is not None:
        return f"(.vgpr {o['vgpr']})", "(srcIs_reg (by decide))"
    if o["sgpr"] is not None:
        return f"(.sgpr {o['sgpr']})", "(srcIs_reg (by decide))"
    if o["const"] is not None:
        return f"(.const {bv(o['const'])})", "(srcIs_const fun _ _ => rfl)"
    return None


def family(i, asm):
    """(writes term, InstOk proof text, written VGPRs) of one described instruction."""
    k, n = i["k"], i.get("n")
    mn = asm.split()[0] if asm else f"class {i.get('cls')}"
    where = f"instruction {k} {mn}"
    if "error" in i:
        raise Fail(f"{where}: does not decode")
    if not i["plain"]:
        raise Fail(f"{where}: not a plain ALU class (memory, branch, trap, wait or MSB "
                   "instruction; the plain issue step does not cover it)")
    words = ", ".join(f"{bv(w)}" for w in i["words"])
    d = f"(d := {{ cls := {i['cls']}, words := #[{words}] }})"
    common = f"{d} (by decide) (by decide) (by decide) (by rfl) rfl"
    form = i["form"] or {}
    if i["empty"] and not i["dsts"]:
        return "wNone", f"instOk_empty {common} (fun _ => rfl)", []
    v = i.get("vint")
    if v is None:
        raise Fail(f"{where}: no family lemma for form {form.get('name')} "
                   f"({'SALU' if form.get('salu') else 'not VINT'})")
    shape, entry = v["shape"], v["entry"]
    dsts, srcs = i["dsts"], i["srcs"]
    if shape == "unary":
        if entry not in MIRROR_U:
            raise Fail(f"{where}: no lane-wise lemma (MirrorU) for {entry}")
        lem, fn = MIRROR_U[entry]
        r = dsts[0]["vgpr"] if dsts else None
        a = src_term(srcs[0]) if srcs else None
        if r is None or a is None:
            raise Fail(f"{where}: operands outside the unary family (destination not a VGPR or "
                       "source not a VGPR, SGPR s0-s101 or constant)")
        return (f"(wUnary {r} {fn} {a[0]})",
                f"instOk_unary {common} rfl rfl rfl {lem} (by body_rfl) rfl {a[1]}", [r])
    if shape == "binary":
        if entry not in MIRROR_B:
            raise Fail(f"{where}: no lane-wise lemma (MirrorB) for {entry}")
        lem, fn = MIRROR_B[entry]
        r = dsts[0]["vgpr"] if dsts else None
        a = src_term(srcs[0]) if len(srcs) > 0 else None
        c = src_term(srcs[1]) if len(srcs) > 1 else None
        if r is None or a is None or c is None:
            raise Fail(f"{where}: operands outside the binary family (destination not a VGPR or "
                       "a source not a VGPR, SGPR s0-s101 or constant)")
        return (f"(wBinary {r} {fn} {a[0]} {c[0]})",
                f"instOk_binary {common} rfl rfl rfl {lem} (by body_rfl) rfl {a[1]} {c[1]}", [r])
    if shape in ("permlane16", "permlane16_x"):
        cross = "true" if shape.endswith("_x") else "false"
        r = dsts[0]["vgpr"] if dsts else None
        if r is None or len(srcs) < 3 or srcs[0]["vgpr"] is None or srcs[1]["ssrc"] is None \
                or srcs[2]["ssrc"] is None:
            raise Fail(f"{where}: operands outside the permlane16 family (VGPR source and "
                       "destination, SGPR selectors)")
        a, k1, k2 = srcs[0]["vgpr"], srcs[1]["ssrc"], srcs[2]["ssrc"]
        return (f"(wPerm {cross} {r} {a} {k1} {k2})",
                f"instOk_perm {cross} {common} rfl rfl rfl (by body_rfl) rfl rfl rfl rfl", [r])
    raise Fail(f"{where}: no family lemma for VINT shape {shape} ({entry})")


def side(desc, lines, tag, code):
    """The instance theorems, program and footprint of one side."""
    asms = [a for _, _, a in lines]
    thms, prog, vg = [], [], set()
    for idx, i in enumerate(desc):
        asm = asms[idx] if idx < len(asms) else ""
        w, proof, rs = family(i, asm)
        vg.update(rs)
        thms.append(f"/-- `{asm}` -/\ntheorem {tag}{i['k']} (b : BitVec 64) :\n"
                    f"    InstOk b {code} {i['k']} {i['n']} {w} :=\n  {proof}\n")
        prog.append((i["n"], w, f"{tag}{i['k']}"))
    return thms, prog, sorted(vg)


def prog_text(tag, code, prog):
    items = ", ".join(f"({n}, {w})" for n, w, _ in prog)
    oks = "".join(f"{t} b, " for _, _, t in prog)
    fp = " ".join(f"(fpOk_cons (nw_{'wNone' if w == 'wNone' else w.split()[0][1:]}{nw_args(w)})"
                  for _, w, _ in prog)
    return (f"/-- The {tag} program. -/\ndef {tag}Prog : RjIsa.Logic.Cdna5.Auto.Prog := [{items}]\n\n"
            f"theorem {tag}Prog_ok (b : BitVec 64) : ProgOk b {code} 0 {tag}Prog :=\n"
            f"  ⟨{oks}rfl⟩\n\n"
            f"theorem {tag}Prog_fp : FpOk {tag}Fp {tag}Prog :=\n"
            f"  {fp} (fpOk_nil _){')' * len(prog)}\n")


def nw_args(w):
    if w == "wNone":
        return ""
    parts = w.strip("()").split()
    if parts[0] == "wUnary":
        return " (fun _ => rfl) _ _"
    if parts[0] == "wBinary":
        return " (fun _ => rfl) _ _ _"
    if parts[0] == "wPerm":
        return " _ (fun _ => rfl) _ _ _"
    raise Fail(f"no footprint lemma for {w}")


def footprint(tag, vgprs):
    cond = " || ".join(f"r == {r}" for r in vgprs) or "false"
    return (f"/-- The {tag} side's footprint: the PC and the VGPRs it writes. -/\n"
            f"def {tag}Fp : RjIsa.Logic.Export.Footprint\n"
            f"  | .pcLo | .pcHi => true\n"
            f"  | .vgpr r _ => {cond}\n"
            f"  | _ => false\n")


def lane_regs(g):
    rs = []
    for it in g["items"]:
        m = re.match(r"\.lanes (\d+) ", it)
        if m:
            rs.append(int(m.group(1)))
    return rs


def goal_module(g, module, entry):
    text = export_lean.render5(g, module, entry)
    text = text.replace(f"RjIsa.Logic.Export.Cdna5.Gen.{module}", f"{NS}.Gen.{module}")
    text = text.replace("Generated by `tools/isadiff/export_lean.py --arch cdna5`",
                        "Generated by `tools/isadiff/auto5.py` (the `export_lean.py --arch cdna5` "
                        "goal)")
    return text


def proof_module(g, module, entry, goal_ns, goal_import):
    (old_pc, old_words, old_lines), (new_pc, new_words, new_lines) = g["old"], g["new"]
    d_old, d_new = describe(old_words), describe(new_words)
    t_old, p_old, v_old = side(d_old, old_lines, "old", "oldCode")
    t_new, p_new, v_new = side(d_new, new_lines, "new", "newCode")
    rs = lane_regs(g)
    if not rs:
        raise Fail("compare: the contract observes no VGPR lanes")
    if g["mode"] != 0xF0:
        raise Fail(f"compare: MODE {g['mode']:#x} (the generated theorems need VGPR-MSB bank 0, "
                   "MODE 0xf0)")
    rsl = "[" + ", ".join(str(r) for r in rs) + "]"
    keep = "[" + ", ".join(str(r) for r in g["keep"]) + "]"
    pick = " | ".join("rfl" for _ in rs)
    doc = (f"# Automated proof: {entry['title']}\n\n"
           f"Generated by `tools/isadiff/auto5.py` from `{entry['case']}` (region "
           f"`{g['region']}`); do not edit. The goal is `{goal_ns}.goal`.\n\n"
           f"old: {len(d_old)} instruction(s), new: {len(d_new)}; live-out lanes of "
           f"{', '.join('v' + str(r) for r in rs)}.")
    return f"""-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Auto.Adapt
import RjIsa.Logic.Cdna5.Auto.Tactic
import RjIsa.Logic.Examples.Cdna5.Machine
import RjIsa.Logic.Export.Cdna5.Proofs.Pr247220
import {goal_import}

/-!
{doc}
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace {NS}.{module}

open RjIsa RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Export.Cdna5.Auto
open {goal_ns} (oldCode newCode oldBase newBase goal keep)

{chr(10).join(t_old)}
{chr(10).join(t_new)}
{footprint("old", v_old)}
{footprint("new", v_new)}
{prog_text("old", "oldCode", p_old)}
{prog_text("new", "newCode", p_new)}
/-- **V5**: from every `Ready` wave the two sides at `b₁`, `b₂` run to their ends on the plain
issue machine and agree on the live-out lanes. -/
theorem equivAt (b₁ b₂ : BitVec 64) :
    Equiv (aluMachine cfg) Ready (obs (lanesOf {rsl})) (region b₁ oldCode) (region b₂ newCode) :=
  equiv_of_progs (by decide) (by decide) (oldProg_ok b₁) (newProg_ok b₂) fun s hr x hx => by
    obtain ⟨r, hr', l, hl, rfl⟩ := mem_lanesOf hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
    rcases hr' with {pick}
    all_goals (simp only [oldProg, newProg]; lane_equiv)

/-- V5 on the cdna5 issue machine, both sides at `b`. -/
theorem equiv (b : BitVec 64) :
    Equiv (Logic.Cdna5.machine cfg) Ready (obs (lanesOf {rsl})) (region b oldCode)
      (region b newCode) :=
  Logic.Cdna5.Equiv.of_alu (equivAt b b)

/-- V5 on the gfx1250 wave machine (`RjIsa.Logic.Examples.Cdna5.Machine.lift`). -/
theorem machine {{inp : RjIsa.Machine.Inputs}} (hrel : ∀ k, inp.releases k = [])
    (b₁ b₂ : BitVec 64) (hp : Examples.Cdna5.Machine.Placed b₁ oldCode.size b₂ newCode.size) :
    Examples.Cdna5.Machine.MEquiv inp (lanesOf {rsl}) b₁ oldCode b₂ newCode :=
  Examples.Cdna5.Machine.lift hrel hp (equivAt b₁ b₂)

/-- **The exported goal holds.** -/
theorem goal_holds : goal :=
  goal_of_auto (equivAt oldBase newBase) rfl rfl (Proofs.Pr247220.msb_f0 rfl) (lanesOf_cover _)
    (progA_of (oldProg_ok oldBase) oldProg_fp (by decide) ⟨rfl, rfl⟩)
    (progA_of (newProg_ok newBase) newProg_fp (by decide) ⟨rfl, rfl⟩) (by decide)

/-- **The keep-inactive clause holds.** -/
theorem keep_holds : keep :=
  keep_of_auto (ks := {keep}) (equivAt oldBase newBase) (Proofs.Pr247220.msb_f0 rfl)
    (lanesOf_cover _)
    (progA_of (oldProg_ok oldBase) oldProg_fp (by decide) ⟨rfl, rfl⟩)
    (progA_of (newProg_ok newBase) newProg_fp (by decide) ⟨rfl, rfl⟩) (by decide)

end {NS}.{module}
"""


def classify(out, text, g):
    """The first failure of an elaboration, as a report line."""
    lines = text.split("\n")
    m = re.search(r":(\d+):\d+: error: (.*?)(?=\n\S+\.lean:\d+:\d+: |\Z)", out, re.S)
    if not m:
        return "FAILED elaboration: " + out.strip()[:300]
    ln, msg = int(m.group(1)), m.group(2).strip()
    thm = None
    for i in range(ln - 1, -1, -1):
        t = re.match(r"theorem (\w+)", lines[i])
        if t:
            thm = t.group(1)
            break
    t = re.match(r"(old|new)(\d+)$", thm or "")
    if t:
        side_name, k = t.group(1), int(t.group(2))
        asm = next((a for p, _, a in g[side_name][2]
                    if int(p, 16) == g[side_name][0] + 4 * k), "")
        return f"FAILED instruction {k} ({side_name}) {asm.split()[0] if asm else ''}: " + \
            " ".join(msg.split())[:400]
    if thm == "equivAt":
        goal = msg.split("residual goal:", 1)[-1]
        lane = re.search(r"Cell\.vgpr (\d+) l", goal)
        where = f"v{lane.group(1)} lane l" if lane else "live-out lane"
        return f"FAILED compare {where}: " + " ".join(goal.split())[:600]
    return f"FAILED {thm or 'module'}: " + " ".join(msg.split())[:400]


def load_entries(path):
    return json.loads(Path(path).read_text())["entries"]


def plan_of(e):
    case, results = export_lean.load(ROOT / e["case"])
    return export_lean.plan(case, results, e.get("region", "r0"), "cdna5")


def goal_names(e):
    if e.get("goal"):
        return e["goal"], e["goal"]
    return f"{NS}.Gen.{e['module']}", f"{NS}.Gen.{e['module']}"


def render(e):
    """(goal module text or None, proof module text) of an entry; Fail on refusal."""
    g = plan_of(e)
    goal_ns, goal_import = goal_names(e)
    gm = None if e.get("goal") else goal_module(g, e["module"], e)
    return g, gm, proof_module(g, e["module"], e, goal_ns, goal_import)


def index_text(entries, status):
    mods = []
    for e in entries:
        if not e.get("goal"):
            mods.append(f"{NS}.Gen.{e['module']}")
        if status.get(e["module"], {}).get("status") == "PROVED":
            mods.append(f"{NS}.{e['module']}")
    body = "\n".join(f"import {m}" for m in mods)
    return (f"-- SPDX-License-Identifier: MIT\n-- Generated by tools/isadiff/auto5.py; do not edit.\n"
            f"{body}\n")


def build(mods):
    if not mods:
        return
    subprocess.run(["lake", "build", *mods], cwd=ROOT, env=lean_env(), check=True,
                   capture_output=True, text=True)


def cmd_prove(a):
    entries = load_entries(a.manifest)
    status_path = Path(a.out_status) if a.out_status else STATUS
    status = json.loads(status_path.read_text()) if status_path.exists() else {}
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    GEN_DIR.mkdir(parents=True, exist_ok=True)
    worst = 0
    for e in entries:
        if a.only and e["module"] not in a.only:
            continue
        mod = e["module"]
        path = OUT_DIR / f"{mod}.lean"
        try:
            g = plan_of(e)
            goal_ns, goal_import = goal_names(e)
            if not e.get("goal"):
                (GEN_DIR / f"{mod}.lean").write_text(goal_module(g, mod, e))
            build([goal_import])
            text = proof_module(g, mod, e, goal_ns, goal_import)
        except (Fail, export_lean.Refused) as ex:
            line, secs = f"FAILED {ex}", 0.0
            if path.exists():
                path.unlink()
        else:
            path.write_text(text)
            ok, out, secs = run_lean(path)
            if ok:
                line = "PROVED"
            else:
                line = classify(out, text, g)
                failed = ROOT / ".lake/auto5-failed"
                failed.mkdir(parents=True, exist_ok=True)
                (failed / f"{mod}.lean").write_text(text)
                (failed / f"{mod}.log").write_text(out)
                path.unlink()
        st = "PROVED" if line == "PROVED" else "FAILED"
        if st != e.get("expect", st):
            worst = 1
        status[mod] = {"status": st, "line": line, "seconds": round(secs, 1)}
        print(f"{mod}: {line} ({secs:.1f}s)", flush=True)
    status_path.write_text(json.dumps(status, indent=1, sort_keys=True) + "\n")
    if not a.out_status:
        INDEX.write_text(index_text(entries, status))
    return worst


def cmd_gen(a):
    entries = load_entries(a.manifest)
    status = json.loads(STATUS.read_text()) if STATUS.exists() else {}
    want = {}
    for e in entries:
        mod = e["module"]
        proved = status.get(mod, {}).get("status") == "PROVED"
        g = plan_of(e)
        goal_ns, goal_import = goal_names(e)
        if not e.get("goal"):
            want[GEN_DIR / f"{mod}.lean"] = goal_module(g, mod, e)
        if proved:
            want[OUT_DIR / f"{mod}.lean"] = proof_module(g, mod, e, goal_ns, goal_import)
    want[INDEX] = index_text(entries, status)
    bad = []
    for p, text in want.items():
        if a.check:
            if not p.exists() or p.read_text() != text:
                bad.append(str(p.relative_to(ROOT)))
        else:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
    if bad:
        print("auto5 gen --check: differs from a regeneration:\n  " + "\n  ".join(bad))
        return 1
    print(f"auto5 gen{' --check' if a.check else ''}: {len(want)} file(s) ok")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--manifest", default=str(MANIFEST))
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("prove")
    p.add_argument("--only", nargs="*")
    p.add_argument("--out-status")
    g = sub.add_parser("gen")
    g.add_argument("--check", action="store_true")
    a = ap.parse_args(argv)
    return cmd_prove(a) if a.cmd == "prove" else cmd_gen(a)


if __name__ == "__main__":
    sys.exit(main())
