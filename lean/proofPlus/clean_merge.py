"""Clean replay of the combined base and sharpened prime-gap proof."""

import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
spec = importlib.util.spec_from_file_location('prime_gap_merge', PROJECT / 'proof/clean_merge.py')
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
EXCLUDED = base.EXCLUDED | {'AuditPlus'}
TOP = 'PrimeGapChainsSharp'


def sources():
    roots = {}
    for root in (PROJECT / 'src', PROJECT / 'plus'):
        if not root.is_dir():
            raise ValueError(f'Missing source directory: {root}')
        for src in sorted(root.glob('*.lean')):
            if src.stem in EXCLUDED:
                continue
            if src.stem in roots or src.stem == base.JOINED:
                raise ValueError(f'Duplicate or reserved module: {src}')
            roots[src.stem] = src
    if not roots:
        raise ValueError('No local proof modules')
    return roots


def generate(out, ant):
    roots = sources()
    local = {name: base.read_source(name, src.read_bytes()) for name, src in roots.items()}
    ordered = base.ordered_sources(local, ant)
    external = base.render(local, ordered, out)
    base.write_audit(out, set(local) | EXCLUDED)
    manifest = out / 'manifest.json'
    data = json.loads(manifest.read_text('utf8'))
    for record in data['sources']:
        record['path'] = roots[record['name']].relative_to(PROJECT).as_posix()
    manifest.write_text(json.dumps(data, indent=2), 'utf8')
    print(f'{len(local)} merged modules, {len(external)} ANT modules', flush=True)
    return external, [(s, roots[s.name]) for s in ordered if s.name in local]


def environment(objects, packages, bin_dir):
    paths = [objects, *sorted(packages.glob('*/.lake/build/lib/lean'))]
    if not (packages / 'mathlib/.lake/build/lib/lean/Mathlib').is_dir():
        raise ValueError('Expected a built mathlib under --packages')
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS='1')
    lean = bin_dir / ('lean.exe' if os.name == 'nt' else 'lean')
    version = subprocess.check_output([lean, '--version'], env=env, text=True).strip()
    if not re.search(r'\bversion 4\.36\.0\b', version):
        raise ValueError(version)
    print(version, flush=True)
    return lean, env


def run(out, tool, label, *args, stdin=None):
    lean, env = tool
    print('lean', label, flush=True)
    log = out / (label + '.log')
    with log.open('wb') as stream:
        result = subprocess.run([lean, '-j1', *args], env=env, cwd=out, input=stdin,
                                stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(f'Lean failed ({result.returncode}): {log}')


def compile_ant(out, ant, tool, record):
    name = record['name']
    rel = Path(*name.split('.'))
    src = (ant / rel).with_suffix('.lean')
    if base.digest(src.read_bytes()) != record['sha256']:
        raise ValueError(f'Source changed since planning: {name}')
    obj = (out / 'objects' / rel).with_suffix('.olean')
    obj.parent.mkdir(parents=True, exist_ok=True)
    run(out, tool, name, '-R', ant, '-o', obj, src)
    return obj


def compile_proof(out, tool, modules, export):
    objects = out / 'objects'
    types = (HERE / 'CheckTypes.lean').read_bytes()
    if modules:
        for source, src in modules:
            if base.digest(src.read_bytes()) != source.sha256:
                raise ValueError(f'Source changed since planning: {source.name}')
            run(out, tool, source.name, '-R', src.parent, '-o', objects / (source.name + '.olean'), src)
        root = PROJECT / 'plus'
        run(out, tool, 'AuditPlus', '-R', root, root / 'AuditPlus.lean')
        sys.stdout.buffer.write((out / 'AuditPlus.log').read_bytes())
        sys.stdout.buffer.flush()
        run(out, tool, 'CheckTypes', '--stdin',
            stdin=types.replace(b'import JoinedProof', f'import {TOP}'.encode(), 1))
        return
    run(out, tool, base.JOINED, '-o', objects / (base.JOINED + '.olean'), base.JOINED + '.lean')
    run(out, tool, 'CheckJoined', 'CheckJoined.lean')
    sys.stdout.buffer.write((out / 'CheckJoined.log').read_bytes())
    sys.stdout.buffer.flush()
    run(out, tool, 'CheckTypes', '--stdin', stdin=types)
    if export:
        lean, env = tool
        subprocess.run([sys.executable, '-I', '-B', HERE / 'replay.py', out / 'export.jsonl',
                        '--bin', lean.parent, '--export'], env=env, cwd=out, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path, help='a new output directory')
    parser.add_argument('--ant', type=Path, default=PROJECT / 'vendor')
    parser.add_argument('--packages', type=Path, help='locked .lake/packages directory')
    parser.add_argument('--bin', type=Path, help='Lean 4.36.0 bin directory')
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--compile', action='store_true', help='rebuild ANT, joined proof and audit')
    modes.add_argument('--modules', action='store_true', help='rebuild ANT and individual modules, then audit')
    parser.add_argument('--export', action='store_true', help='export and replay after --compile')
    args = parser.parse_args()
    if args.export and not args.compile:
        parser.error('--export requires --compile')
    if (args.compile or args.modules) and (not args.packages or not args.bin):
        parser.error('specify both --packages and --bin to compile')
    out = args.out.resolve()
    out.mkdir(parents=True)
    print(out, flush=True)
    ant = args.ant.resolve()
    external, modules = generate(out, ant)
    if args.compile or args.modules:
        objects = out / 'objects'
        objects.mkdir()
        tool = environment(objects, args.packages.resolve(), args.bin.resolve())
        for record in external:
            compile_ant(out, ant, tool, record)
        compile_proof(out, tool, modules if args.modules else [], args.export)


if __name__ == '__main__':
    main()
