# lean-rj-isa

A Lean 4 model of rocjitsu's AMDGPU instruction execution: machine state, decoder and
per-instruction semantics, with arithmetic from [lean-rj-arith](https://github.com/lialan/lean-rj-arith).
It runs standalone, inside rocjitsu as an execution backend (`native | lean | shadow`), and is the
object of the verification layer. The plan is `docs/plan.md`; decisions in force are in
`docs/decisions.md`.

Pins: rocm-systems `e74d2436` (rocjitsu is the specification), lean-rj-arith `afb4a5b`, Lean
`v4.36.0` (`inventory/upstream.lock.json`).

## Build and check (on nod)

```
export RJ=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
scripts/ci.sh
```

`isalint` enforces the proof-library rules (no `sorry`, no project axioms, no execution
shortcuts, Lean-core axiom allowlist, no FFI in the import closure, `Upstream:` provenance);
`tools/check_lean_citations.py` checks every `Upstream:` citation against the pinned tree and
`inventory/upstream_citations.manifest.json`.

## Dependency boundary

This library depends on [lean-rj-arith](https://github.com/lialan/lean-rj-arith)
for arithmetic and owns the instruction semantics, architectural register constraints
and machine dependencies that use it. [lean-rj-llvm-tv](https://github.com/lialan/lean-rj-llvm-tv)
pins this library for both its CLI and its standalone PR checks. Keep LLVM syntax,
opcode mapping, control-flow analysis and transformation checks downstream.

Add each architecture rule here once. Cite its reference or state its assumptions,
check the rule and negative cases, then update downstream pins and replay the affected
checks. A conditional theorem does not establish the hardware assumption it uses.
