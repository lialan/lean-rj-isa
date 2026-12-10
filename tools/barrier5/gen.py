# SPDX-License-Identifier: MIT
"""gfx1250 barrier witnesses (p8-cluster): cases, recording, manifest.

Every case is a gfx1250 program (assembled with `llvm-mc -mcpu=gfx1250`, `.long` for the words
it does not accept) launched on a whole gfx1250 device by `oracle/barrier5` (`barrier5rec`): one
dispatch of `wgs` workgroups of `waves` wave32 waves, optionally as clusters of `cluster`
workgroups, with `named_blocks` named-barrier blocks in the kernel descriptor. The recorder writes
every wave's state at dispatch and at its end; `isatest_barrier5` replays the dispatch on the
Lean machine (`RjIsa.Machine.Cdna5.ClusterDispatch`) and compares every wave's end state.

A case's result must not depend on how the engine interleaves the CUs (the Lean dispatch runs
each CU in turn): cross-CU cases read only state that the barriers fix (masked signal counts).

    gen.py record --out DIR [--build DIR]   assemble, record every case, write DIR/manifest.json
    gen.py check DIR                        the records match the manifest (sha256, cases)
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile

LLVM = '/opt/rocm/lib/llvm/bin'
RJ = os.environ.get('RJ', os.path.expanduser('~/rj-arith-upstream/rocm-systems/emulation/rocjitsu'))
CONFIG = 'configs/gfx1250_mi455x.json'

# The wave's index in its workgroup into s4 (v0 holds the work-item id x). TTMP9 holds the
# workgroup id (the cluster id in a clustered dispatch), TTMP6[3:0] the rank in the cluster.
WAVE_ID = ['v_readfirstlane_b32 s4, v0', 's_lshr_b32 s4, s4, 5']

CASES = [
    # One workgroup of four waves: the first signal of the round, the state mid-round and after.
    dict(name='wg_isfirst', waves=4, asm=[
        's_barrier_signal_isfirst -1', 's_cselect_b32 s10, 1, 0',
        's_get_barrier_state s12, -1', 's_barrier_wait -1',
        's_get_barrier_state s11, -1', 's_endpgm']),
    # Three rounds of the workgroup barrier.
    dict(name='wg_rounds', waves=3, asm=[
        's_mov_b32 s20, 3', 's_mov_b32 s21, 0',
        'loop:', 's_barrier_signal -1', 's_barrier_wait -1', 's_add_co_u32 s21, s21, 1',
        's_get_barrier_state s22, -1',
        's_sub_co_u32 s20, s20, 1', 's_cmp_lg_u32 s20, 0', 's_cbranch_scc1 loop',
        's_get_barrier_state s11, -1', 's_endpgm']),
    # The trap barrier is privileged: a user wave's signal, wait and state do nothing.
    dict(name='wg_trap_unpriv', waves=2, asm=[
        's_barrier_signal_isfirst -2', 's_cselect_b32 s10, 1, 0', 's_barrier_wait -2',
        's_get_barrier_state s11, -2', 's_get_barrier_state s12, -1',
        's_barrier_signal -1', 's_barrier_wait -1', 's_endpgm']),
    # Wave 0 ends while the others wait: its release completes the round.
    dict(name='retire_completes', waves=3, asm=WAVE_ID + [
        's_cmp_eq_u32 s4, 0', 's_cbranch_scc0 sig',
        's_mov_b32 s20, 12', 'spin:', 's_sub_co_u32 s20, s20, 1', 's_cmp_lg_u32 s20, 0',
        's_cbranch_scc1 spin', 's_endpgm',
        'sig:', 's_barrier_signal -1', 's_get_barrier_state s12, -1', 's_barrier_wait -1',
        's_get_barrier_state s11, -1', 's_endpgm']),
    # Wave 0 ends before the others signal: the round needs one signal fewer.
    dict(name='retire_first', waves=3, asm=WAVE_ID + [
        's_cmp_eq_u32 s4, 0', 's_cbranch_scc1 done',
        's_nop 0', 's_nop 0', 's_nop 0', 's_nop 0',
        's_barrier_signal_isfirst -1', 's_cselect_b32 s10, 1, 0', 's_barrier_wait -1',
        's_get_barrier_state s11, -1', 'done:', 's_endpgm']),
    # Two named barriers of two waves each (M0 member counts), then their states.
    dict(name='named_pairs', waves=4, named_blocks=1, asm=WAVE_ID + [
        's_lshr_b32 s5, s4, 1', 's_add_co_u32 s5, s5, 1', 's_or_b32 m0, s5, 0x20000',
        's_barrier_join m0', 's_barrier_signal_isfirst m0', 's_cselect_b32 s10, 1, 0',
        's_get_barrier_state s12, m0', 's_barrier_wait 0', 's_get_barrier_state s11, m0',
        's_get_barrier_state s13, 1', 's_get_barrier_state s14, 2',
        's_get_barrier_state s15, 4', 's_get_barrier_state s16, 5', 's_endpgm']),
    # A named barrier initialised for three waves; one leaves, the other two complete it.
    dict(name='named_leave', waves=3, named_blocks=1, asm=WAVE_ID + [
        's_mov_b32 m0, 0x30001', 's_barrier_join m0', 's_barrier_init m0',
        's_get_barrier_state s12, 1',
        's_cmp_eq_u32 s4, 2', 's_cbranch_scc0 stay',
        's_barrier_leave', 's_cselect_b32 s10, 1, 0', 's_barrier_leave',
        's_cselect_b32 s13, 1, 0', 's_get_barrier_state s11, 1', 's_endpgm',
        'stay:', 's_nop 0', 's_nop 0', 's_barrier_signal 1', 's_barrier_wait 0',
        's_get_barrier_state s11, 1', 's_barrier_leave', 's_cselect_b32 s10, 1, 0', 's_endpgm']),
    # Two rounds of a named barrier; a wait without a joined barrier returns at once.
    dict(name='named_rounds', waves=2, named_blocks=2, asm=[
        's_barrier_wait 0', 's_mov_b32 m0, 0x20007', 's_barrier_join 7',
        's_barrier_signal m0', 's_barrier_wait 0', 's_get_barrier_state s11, 7',
        's_barrier_signal 7', 's_barrier_wait 0', 's_get_barrier_state s12, 7',
        's_get_barrier_state s13, 8', 's_get_barrier_state s14, 9', 's_barrier_join 9',
        's_barrier_signal 9', 's_get_barrier_state s15, 7', 's_endpgm']),
    # Ids outside the allocation and named barriers without members are ignored.
    dict(name='named_ignored', waves=2, named_blocks=1, asm=[
        's_barrier_signal_isfirst 3', 's_cselect_b32 s10, 1, 0', 's_get_barrier_state s11, 3',
        's_mov_b32 m0, 0x20005', 's_barrier_signal_isfirst m0', 's_cselect_b32 s12, 1, 0',
        's_barrier_join 5', 's_barrier_wait 0', 's_barrier_init 5',
        's_barrier_signal_isfirst 0', 's_cselect_b32 s13, 1, 0', 's_get_barrier_state s14, 0',
        's_barrier_wait -3', 's_barrier_wait -4',
        's_get_barrier_state s15, -3', 's_get_barrier_state s16, -4', 's_endpgm']),
    # A one-wave workgroup has no barrier group.
    dict(name='one_wave', waves=1, wgs=2, named_blocks=1, asm=[
        's_barrier_signal_isfirst -1', 's_cselect_b32 s10, 1, 0', 's_barrier_wait -1',
        's_get_barrier_state s11, -1', 's_barrier_join 1', 's_barrier_wait 0',
        's_barrier_leave', 's_cselect_b32 s12, 1, 0', 's_endpgm']),
    # Wake-ups: s_wakeup and s_wakeup_barrier 0 credit the peers; a sleeping wave is woken.
    dict(name='wakeup', waves=3, named_blocks=1, asm=WAVE_ID + [
        's_cmp_eq_u32 s4, 0', 's_cbranch_scc0 sleeper',
        's_nop 0', 's_nop 0', 's_wakeup', '.long 0xbe805780', 's_mov_b32 s10, 1', 's_endpgm',
        'sleeper:', 's_sleep 1', 's_sleep 1', 's_mov_b32 s10, 2', 's_endpgm']),
    # s_wakeup_barrier 1 with peers on no named barrier that hold no credit: the recipients
    # cannot be determined (unimplemented instruction).
    dict(name='wakeup_named_error', waves=2, named_blocks=1, asm=WAVE_ID + [
        's_cmp_eq_u32 s4, 0', 's_cbranch_scc0 other',
        '.long 0xbe805781', 's_mov_b32 s10, 1', 's_endpgm',
        'other:', 's_nop 0', 's_nop 0', 's_nop 0', 's_mov_b32 s10, 2', 's_endpgm']),
    # s_wakeup_barrier 1 after every peer joined named barrier 1 wakes them.
    dict(name='wakeup_named', waves=2, named_blocks=1, asm=WAVE_ID + [
        's_barrier_join 1', 's_cmp_eq_u32 s4, 0', 's_cbranch_scc0 other',
        's_nop 0', '.long 0xbe805781', 's_mov_b32 s10, 1', 's_endpgm',
        'other:', 's_sleep 1', 's_mov_b32 s10, 2', 's_endpgm']),
    # Four workgroups, each with its own workgroup and named barriers.
    dict(name='multi_wg', waves=2, wgs=4, named_blocks=1, asm=[
        's_barrier_signal -1', 's_barrier_wait -1', 's_get_barrier_state s11, -1',
        's_mov_b32 m0, 0x20002', 's_barrier_join m0', 's_barrier_signal m0', 's_barrier_wait 0',
        's_get_barrier_state s12, 2', 's_add_co_u32 s13, ttmp9, 100', 's_endpgm']),
    # A cluster of two workgroups on two CUs: one wave per workgroup signals, every wave waits;
    # the state between two rounds with its signal count masked.
    dict(name='cluster_pair', waves=2, wgs=2, cluster=2, asm=WAVE_ID + [
        's_cmp_eq_u32 s4, 0', 's_cbranch_scc0 w1', 's_barrier_signal -3',
        'w1:', 's_barrier_wait -3', 's_get_barrier_state s11, -3',
        's_and_b32 s11, s11, 0xff00ffff', 's_get_barrier_state s12, -4',
        's_cmp_eq_u32 s4, 0', 's_cbranch_scc0 w2', 's_barrier_signal -3',
        'w2:', 's_barrier_wait -3', 's_endpgm']),
    # Two clusters of two workgroups.
    dict(name='cluster_two', waves=1, wgs=4, cluster=2, asm=[
        's_barrier_signal -3', 's_barrier_wait -3', 's_get_barrier_state s11, -3',
        's_and_b32 s11, s11, 0xff00ffff', 's_barrier_signal -3', 's_barrier_wait -3',
        's_add_co_u32 s13, ttmp9, 100', 's_endpgm']),
    # The first workgroup of the cluster ends at once; the other's round completes without it.
    dict(name='cluster_early_end', waves=1, wgs=2, cluster=2, asm=[
        's_and_b32 s3, ttmp6, 15', 's_cmp_eq_u32 s3, 0', 's_cbranch_scc1 done', 's_barrier_signal -3', 's_barrier_wait -3',
        's_mov_b32 s10, 1', 'done:', 's_endpgm']),
]

DEFAULTS = dict(waves=1, wgs=1, cluster=0, named_blocks=0, vgprs=8, sgprs=32, wg_id_x=0,
                workitem=0)


def sha256(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def with_waits(lines):
    """`s_wait_kmcnt 0` after every instruction that returns its result through KMcnt."""
    out = []
    for l in lines:
        out.append(l)
        if l.startswith(('s_get_barrier_state', 's_barrier_signal_isfirst')):
            out.append('s_wait_kmcnt 0')
    return out


def assemble(lines, tmp):
    src = os.path.join(tmp, 'case.s')
    obj = os.path.join(tmp, 'case.o')
    binf = os.path.join(tmp, 'case.bin')
    with open(src, 'w') as f:
        f.write('.text\n' + ''.join(l + '\n' if l.endswith(':') else '  ' + l + '\n'
                                     for l in lines))
    subprocess.run([f'{LLVM}/llvm-mc', '-arch=amdgcn', '-mcpu=gfx1250', '-filetype=obj', src,
                    '-o', obj], check=True)
    subprocess.run([f'{LLVM}/llvm-objcopy', '-O', 'binary', '--only-section=.text', obj, binf],
                   check=True)
    data = open(binf, 'rb').read()
    assert len(data) % 4 == 0
    return [int.from_bytes(data[i:i + 4], 'little') for i in range(0, len(data), 4)]


def record(args):
    exe = os.path.join(args.build, 'bin', 'barrier5rec')
    os.makedirs(args.out, exist_ok=True)
    entries = []
    with tempfile.TemporaryDirectory() as tmp:
        for case in CASES:
            c = dict(DEFAULTS, **case)
            words = assemble(with_waits(c['asm']), tmp)
            spec = os.path.join(tmp, c['name'] + '.spec')
            with open(spec, 'w') as f:
                f.write(f"case {c['name']}\ncode {' '.join('%08x' % w for w in words)}\n")
                for k in ('waves', 'wgs', 'cluster', 'named_blocks', 'vgprs', 'sgprs', 'wg_id_x',
                          'workitem'):
                    f.write(f'{k} {c[k]}\n')
            out = os.path.join(args.out, c['name'] + '.json')
            subprocess.run([exe, '--spec', spec, '--out', out, '--config',
                            os.path.join(RJ, CONFIG), '--config-label', CONFIG], check=True)
            rec = json.load(open(out))
            ends = {}
            for w in rec['waves']:
                ends[w['end']] = ends.get(w['end'], 0) + 1
            entries.append(dict(case=c['name'], asm=c['asm'], sha256=sha256(out),
                                waves=len(rec['waves']), ends=ends,
                                engine=rec['outcome']['engine']))
            print(f"{c['name']}: {len(rec['waves'])} waves {ends} {rec['outcome']['engine']}")
    man = dict(v=1, schema='lean-rj-isa/barrier5-manifest/v1', config=CONFIG,
               recorder_source=sha256(os.path.join(os.path.dirname(__file__), '..', '..',
                                                   'oracle', 'barrier5', 'src',
                                                   'barrier5rec.cpp')),
               generator=sha256(__file__), cases=entries)
    with open(os.path.join(args.out, 'manifest.json'), 'w') as f:
        json.dump(man, f, indent=1)
        f.write('\n')


def check(args):
    man = json.load(open(os.path.join(args.dir, 'manifest.json')))
    bad = 0
    names = {c['name'] for c in CASES}
    if names != {e['case'] for e in man['cases']}:
        print('cases differ from the generator')
        bad += 1
    for e in man['cases']:
        p = os.path.join(args.dir, e['case'] + '.json')
        if not os.path.exists(p) or sha256(p) != e['sha256']:
            print(f"{e['case']}: sha256 differs")
            bad += 1
    print(f"{len(man['cases'])} cases, {bad} failures")
    return 1 if bad else 0


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    r = sub.add_parser('record')
    r.add_argument('--out', required=True)
    r.add_argument('--build', default=os.path.expanduser('~/rjisa-builds/barrier5'))
    c = sub.add_parser('check')
    c.add_argument('dir')
    a = ap.parse_args()
    if a.cmd == 'record':
        record(a)
        return 0
    return check(a)


if __name__ == '__main__':
    sys.exit(main())
