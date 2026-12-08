#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Print the compile or link arguments for the O0 probe from the pinned rocjitsu build.

compile: the flags rocjitsu used for isa/rj_decode.cpp (compile_commands.json), minus -Werror,
         the output and the source.
link:    the library objects and archives of the full-backend executable
         fuzz/execution/rj_execution_fuzz (build.ninja), minus its own main (the fuzz core archive carries the VM objects; only referenced
         members are linked).

Usage: build_args.py RJB compile|link
"""
import json
import os
import re
import shlex
import sys


def compile_args(rjb):
    for c in json.load(open(os.path.join(rjb, 'compile_commands.json'))):
        if c['file'].endswith('/rocjitsu/isa/rj_decode.cpp'):
            args = c.get('arguments') or shlex.split(c['command'])
            out, skip = [], False
            for a in args[1:]:
                if skip:
                    skip = False
                    continue
                if a in ('-o', '-c'):
                    skip = True
                    continue
                if a == '-Werror' or a.endswith('rj_decode.cpp'):
                    continue
                out.append(a)
            return out
    raise SystemExit('build_args: rj_decode.cpp not in compile_commands.json')


def link_args(rjb):
    text = open(os.path.join(rjb, 'build.ninja')).read()
    m = re.search(r'^build fuzz/execution/rj_execution_fuzz: \S+ (.*?)\n((?:  .*\n)*)', text, re.M)
    if not m:
        raise SystemExit('build_args: rj_execution_fuzz not in build.ninja')
    explicit = m.group(1).split(' | ')[0].split(' || ')[0].split()
    objs = [os.path.join(rjb, x) for x in explicit if x.startswith('lib/')]
    vars_ = dict(re.findall(r'^  (\w+) = (.*)$', m.group(2), re.M))
    libs = []
    for x in vars_.get('LINK_LIBRARIES', '').split():
        libs.append(x if x.startswith('-') else os.path.join(rjb, x))
    return vars_.get('LINK_FLAGS', '').split() + objs + libs


def main(argv):
    rjb, what = argv[1], argv[2]
    args = compile_args(rjb) if what == 'compile' else link_args(rjb)
    print('\n'.join(args))


if __name__ == '__main__':
    main(sys.argv)
