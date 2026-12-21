#!/usr/bin/env python3
"""Compare the source of a recorded calculation with its published receipts.

Regenerate the Lean sources and prescribed joins without executing them.
Run the proof driver separately for independent checking.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DRIVER = HERE.parent
sys.path.insert(0, str(DRIVER))
import million
from engine import IMPORT, need, sha
from render import HEADER


def origin(side, k):
    module = 'SJSUProof' if k < 14 else 'SJSUAdaptive'
    key = f'{side}{k:03d}'
    return f'{module}.Block{key}', f'{module}.block{key}'


def decision(side, k):
    module, decl = origin(side, k)
    return f'_private.{module}.0.{decl}._native.native_decide.ax_1_1'


def leaf(side, k):
    tag = f'{side}{k:03d}'
    rev = str(side == 'B').lower()
    value = side.lower()
    start = 'public import SJSUProof.Seeds\npublic meta import SJSUProof.Seeds\n'
    if k < 14:
        return HEADER+start+f"""
/-! Native check of 10,000 steps. The compiler and its runtime are trusted. -/

public section
namespace SJSUProof
open SJSUTaylor

theorem block{tag} : checkBlock {rev} {k} {value} = true := by native_decide
#print axioms block{tag}

end SJSUProof
"""
    mode, lib = (('SJSUFlex.Adaptive', 'SJSUFlex.Adaptive') if k < 16
                 else ('SJSUColumns.Block', 'SJSUColumns'))
    return HEADER+f'public import {mode}\npublic meta import {mode}\n'+start+f"""
/-! Each native check of 10,000 steps adds one compiler axiom. -/

public section
namespace SJSUAdaptive
open SJSUProof

theorem block{tag} : {lib}.checkBlock {rev} {k} {value} = true := by
  native_decide
#print axioms block{tag}

end SJSUAdaptive
"""


def agreement():
    return HEADER+"""public import SJSUFull.Schedule.Input
public import SJSUProof.Seeds

/-! Equality of the old decoded inputs and the two public literal tables. -/
public section
namespace SJSUNative.Recorded
open SJSUSchedule SJSUSchedule.Million

theorem forward : checkpoint (input false) = SJSUProof.f := rfl
theorem backward : checkpoint (input true) = SJSUProof.b := rfl

#print axioms forward
#print axioms backward

end SJSUNative.Recorded
"""


def first_stage(side, a, b):
    name = million.name(side, a, b)
    rev = str(side == 'B').lower()
    direction = 'backward' if rev == 'true' else 'forward'
    imports = ''.join(f'import {origin(side, k)[0]}\n' for k in range(a, b))
    src = HEADER+'public import SJSUFull.Schedule.Range\npublic import SJSUNative.Agreement\n'+imports+f"""
/-! Transfer the existing checks without repeating any numerical calculation. -/
public section
namespace {name}
open SJSUSchedule SJSUSchedule.Million

"""
    for k in range(a, b):
        src += f"""private theorem row{k} : Range measured {rev} (input {rev}) {k} {k+1} := by
  apply SJSUSchedule.isolated
  unfold single
  rw [SJSUNative.Recorded.{direction}]
  exact {origin(side,k)[1]}

"""
    def expr(a, b):
        if b == a+1:
            return f'row{a}'
        k = (a+b)//2
        return '(Range.append\n      '+expr(a, k)+'\n      '+expr(k, b)+')'

    src += f"""theorem valid : Range measured {rev} (input {rev}) {a} {b} :=
  {expr(a,b)}

#print axioms valid

end {name}
"""
    return name, src


def lean(module):
    return module.replace('.', '/')+'.lean'


def sources(app, n):
    """Emit the original block inputs plus the later assembly using the public Schedule."""
    need(1 <= n <= 400, 'invalid block count')
    tree = app/'SJSUFull'
    files = {}
    for family in ('Columns', 'Flex'):
        for old in (tree/family).glob('*.lean'):
            text = old.read_text(encoding="utf-8")
            for key in ('Columns', 'Flex'):
                text = text.replace('import SJSUFull.'+key+'.', 'import SJSU'+key+'.')
            files['SJSU'+family+'/'+old.name] = text
    for stem in ('Columns.Block', 'Flex.Adaptive', 'Columns.Acceptance'):
        files[lean('SJSUFull.'+stem)] = (HEADER+'public import SJSU'+stem+'\n\n'
                                        '/-! Historical module spelling. -/\npublic section\n')
    for key in ('Run', 'Range', 'Bridge', 'Input', 'Confinement'):
        path = lean('SJSUFull.Schedule.'+key)
        files[path] = (app/path).read_text(encoding='utf-8')
    for key in ('forward', 'backward'):
        candidates = sorted((tree/'Schedule').glob(key+'-*.hex'))
        need(len(candidates) == 1, 'ambiguous initial table')
        f = candidates[0]
        data = f.read_bytes().decode('ascii')
        files['SJSUFull/Schedule/'+f.name] = data
        files['inputs/'+key+'.hex'] = data
    for stem in ('Decode', 'Seeds'):
        name = stem+'.lean'
        files['SJSUProof/'+name] = (HERE/'original'/(name+'.in')).read_text(encoding='utf-8')
    files['SJSUNative/Agreement.lean'] = agreement()
    fan = 16
    for side in 'FB':
        for k in range(n):
            files[lean(origin(side,k)[0])] = leaf(side,k)
        width = fan
        for a in range(0, n, width):
            tag, src = first_stage(side, a, min(n, a+width))
            files[lean(tag)] = src
        while width < n:
            for a in range(0, n, width*fan):
                b = min(n, a+width*fan)
                if b-a <= width:
                    continue
                tag, src = million.join(side, list(range(a, b, width))+[b])
                files[lean(tag)] = src
            width *= fan
    tag, src, _ = million.conclusions(n)
    files[lean(tag)] = src
    return files


def fingerprints(files):
    return {f: hashlib.sha256(text.encode("utf-8")).hexdigest() for f, text in sorted(files.items())}


def dependencies(app, files):
    """Hash the remaining project source dependencies, without duplicating them in scratch."""
    inputs = {}
    kam = app.parents[2]
    for f in ('lean-toolchain', 'lakefile.lean', 'lake-manifest.json'):
        inputs[str((app/f).relative_to(kam))] = sha(app/f)

    def visit(name):
        path = lean(name)
        if path in files:
            return
        if not name.startswith(('KAM.', 'SJSUFull.')):
            need(name.split('.')[0] in ('Mathlib', 'Std'), 'unknown dependency '+name)
            return
        src = (kam if name.startswith('KAM.') else app)/path
        key = str(src.relative_to(kam))
        if key in inputs:
            return
        inputs[key] = sha(src)
        for dep in IMPORT.findall(src.read_text(encoding="utf-8")):
            visit(dep)

    for path, code in files.items():
        if path.endswith('.lean'):
            for name in IMPORT.findall(code):
                visit(name)
    return inputs


def verify(entry, files):
    count = entry['blocks_each_way']
    need(entry['lean'] == '4.35.0', 'different toolchain')
    need(entry['years_each_way'] == count*2500, 'wrong year count')
    need(entry['source'] == fingerprints(files), 'a source file differs')
    tag, code, claims = million.conclusions(count)
    need(entry['claims'] == [tag+'.'+q for q in claims] and entry['root'] == lean(tag),
         'different conclusions')
    need(files[entry['root']] == code and (HERE/'Through.lean.in').read_bytes() == code.encode(),
         'different final proof')
    expected = [decision(side, k) for side in 'FB' for k in range(count)]
    need(len(expected) == len(set(expected)) == 2*count, 'non-distinct decisions')
    digest = hashlib.sha256(('\n'.join(sorted(expected))+'\n').encode()).hexdigest()
    need(entry['decisions_per_claim'] == len(expected) and entry['decisions_sha256'] == digest,
         'wrong compiled assumptions')
    report = axiom_report(entry['claims'], expected)
    need(entry['print_axioms_sha256'] == hashlib.sha256(report.encode()).hexdigest(),
         'Lean report differs from the recorded digest')
    need(entry['standard_axioms'] == ['Classical.choice', 'Quot.sound', 'propext'],
         'unexpected standard axioms')
    return expected


def axiom_report(claims, decisions):
    ordered = ['propext', 'Classical.choice', 'Quot.sound']+sorted(decisions)
    row = ',\n '.join(ordered)
    return ''.join(f"'{name}' depends on axioms: [{row}]\n" for name in claims)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, help='optional new source directory outside KAM-dev')
    parser.add_argument('--list', action='store_true', help='print each expected compiler assumption')
    parser.add_argument('--report', action='store_true', help='print just the reconstructed axiom report')
    opt = parser.parse_args()
    receipt = json.loads((HERE/'receipt.json').read_text(encoding="utf-8"))
    app = DRIVER.parent/'validated'
    files = sources(app, receipt['blocks_each_way'])
    need(dependencies(app, files) == receipt['dependencies'], 'a project dependency differs')
    decisions = verify(receipt, files)
    if opt.out:
        out = opt.out.resolve()
        need(not out.exists() and not out.is_relative_to(DRIVER.parents[2]), 'choose new scratch')
        out.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
            root = Path(tmp)/'sources'
            for rel, code in files.items():
                target = root/rel
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(code.encode("utf-8"))
            root.rename(out)
    if opt.report:
        sys.stdout.write(axiom_report(receipt['claims'], decisions))
        return
    if opt.list:
        for name in sorted(decisions):
            print(name)
    print(f"Matched {len(files)} source and input digests and {len(decisions)} expected decisions.")
    print(f"Matched {len(receipt['dependencies'])} project source and configuration digests.")
    print("No Lean proof was executed. Use the proof driver to repeat the calculation.")


if __name__ == '__main__':
    main()
