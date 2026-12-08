#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Dump the amdisa IR facts the form inventory needs, as JSON on stdout.

Runs under the amdisa virtual environment (it imports rocjitsu's amdisa read-only from RJ_DIR;
nothing is written to the source tree, run it with `python3 -I -B`). The inputs per arch are the
ones scripts/generate-amdisa.sh passes for that arch: the MR-ISA XML, its `--isa-additions` and,
for cdna5, the `--isa-variants` manifest.

Usage: amdisa_ir.py RJ_DIR ARCH
"""
import hashlib
import json
import os
import sys

# (base XML, additions, variants) relative to shared/machine-readable-isa/isa, as in
# emulation/rocjitsu/scripts/generate-amdisa.sh.
INPUTS = {
    'cdna4': ('amdgpu_isa_cdna4.xml', ['amdgpu_isa_cdna4_legacy_math.xml'], None),
    'cdna5': ('amdgpu_isa_cdna5.xml', ['amdgpu_isa_cdna5_gfx1251_delta.xml'],
              'amdgpu_isa_cdna5_variants.json'),
}
ISA_DIR = 'shared/machine-readable-isa/isa'


def sha256(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def main():
    if len(sys.argv) != 3 or sys.argv[2] not in INPUTS:
        sys.exit(__doc__)
    rj, arch = os.path.abspath(sys.argv[1]), sys.argv[2]
    root = os.path.normpath(os.path.join(rj, '..', '..'))
    sys.path.insert(0, os.path.join(rj, 'lib', 'python'))
    sys.dont_write_bytecode = True
    from amdisa.isa_profile import Cdna4Profile, Cdna5Profile
    from amdisa.isa_variants import load_isa_variants
    from amdisa.parser import Parser
    from amdisa.semantics import derive_all_semantics

    base, additions, variants = INPUTS[arch]
    path = lambda name: os.path.join(root, ISA_DIR, name)
    profile = {'cdna4': Cdna4Profile, 'cdna5': Cdna5Profile}[arch]()
    spec = Parser(path(base), profile, [path(a) for a in additions]).parse()
    if variants:
        load_isa_variants(spec, path(variants))
    sem = derive_all_semantics(spec)

    insts = {}
    for enc in spec.inst_encodings:
        for inst in enc.insts:
            name = inst.fmt_name
            if name in insts:
                sys.exit(f'amdisa_ir: duplicate generated class name {name}')
            s = sem[inst.name] if inst.name in sem else None
            insts[name] = {
                'mnemonic': inst.name,
                'ir_encoding': inst.enc_name,
                'table_encoding': enc.enc_name,
                'opcode': inst.opcode,
                'implied_literal_encoding': inst.is_implied_literal_enc,
                'available_encodings': sorted(inst.available_encodings or []),
                'model_only': inst.model_only,
                'required_feature_mask': inst.required_feature_mask,
                'encoding_feature_masks': dict(sorted(inst.encoding_feature_masks.items())),
                'source_addition': inst.source_addition.identifier if inst.source_addition else None,
                'semantics': None if s is None else {
                    'semantic_class': s.semantic_class,
                    'operation': s.operation,
                    'data_type': s.data_type,
                },
                'operands': [{
                    'name': op.name,
                    'dir': 'inout' if op.is_input and op.is_output else
                           'in' if op.is_input else 'out' if op.is_output else 'none',
                    'type': op.operand_type,
                    'size': op.size,
                    'format': op.data_format_name,
                    'implicit': op.is_implicit,
                    'fieldless': op.fieldless,
                    'wave_mask': op.wave_mask,
                } for op in inst.operands],
            }
    out = {
        'arch': arch,
        'inputs': [{'path': f'{ISA_DIR}/{n}', 'sha256': sha256(path(n))}
                   for n in [base, *additions, *([variants] if variants else [])]],
        'isa_features': list(spec.isa_features),
        'isa_variants': dict(sorted(spec.isa_variants.items())),
        'instructions': insts,
    }
    json.dump(out, sys.stdout, sort_keys=True)


if __name__ == '__main__':
    main()
