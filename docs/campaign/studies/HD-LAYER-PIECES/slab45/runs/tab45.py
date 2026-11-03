"""HD-SLAB45: tabulate the float-mirror eta of cells 42-48 and of their planet-b-halved sub-cells."""
import json, os, re, sys

O = os.path.expanduser('~/kam-data/hd11964/hd-layer')
BUD = (2.7e-6, 2.4e-6)          # T = 1e2 yr: rung budget, and after the F - G width (kamx-hd11964)


def load(path):
    if not os.path.exists(path):
        return None
    d = json.load(open(path))
    t = d['terms']
    return {'eta_c': t['c']['eta'], 'eta_b': t['b']['eta'],
            'a4_b': t['b']['a4'], 'a5_b': t['b']['a5'], 'a4_c': t['c']['a4'], 'a5_c': t['c']['a5'],
            'flagged': d.get('chi1_flagged'), 'program_s': d.get('program_s')}


def wall(log):
    if not os.path.exists(log):
        return None
    m = re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (\S+)', open(log).read())
    if not m:
        return None
    p = [float(x) for x in m.group(1).split(':')]
    return sum(v * 60 ** i for i, v in enumerate(reversed(p)))


def cpu(log):
    if not os.path.exists(log):
        return None
    s = open(log).read()
    u = re.search(r'User time \(seconds\): (\S+)', s)
    k = re.search(r'System time \(seconds\): (\S+)', s)
    return float(u.group(1)) + float(k.group(1)) if u and k else None


def row(tag, r):
    e = max(r['eta_c'], r['eta_b'])
    out = {'tag': tag, **r, 'eta': e, 'margin': [b / e for b in BUD]}
    sr = load(f'{O}/slab45/var/sr-{tag}.json')       # --scalar-reduce (the reduce error as a scalar radius)
    if sr:
        e2 = max(sr['eta_c'], sr['eta_b'])
        out['sr'] = {'eta_c': sr['eta_c'], 'eta_b': sr['eta_b'], 'eta': e2, 'margin': [b_ / e2 for b_ in BUD]}
    return out


cells = {}
for c in range(42, 49):
    p = f'{O}/order2ff-c{c}.json' if c in (42, 46) else f'{O}/slab45/ff-c{c}.json'
    r = load(p)
    if r:
        cells[c] = row(f'c{c}', r)
subs = {}
for k in range(28):
    r = load(f'{O}/slab45/ff-s{k}.json')
    if r:
        rr = row(f's{k}', r)
        rr['parent'] = 42 + k // 4
        rr['sub'] = [[-1, -1], [-1, 1], [1, -1], [1, 1]][k % 4]
        rr['gen_cpu_s'] = cpu(f'{O}/slab45/gen-s{k}.log')
        rr['gen_wall_s'] = wall(f'{O}/slab45/gen-s{k}.log')
        subs[k] = rr

out = {'budgets': BUD, 'cells': cells, 'subcells': subs, 'per_parent': {}}
print(f"{'cell':>5} {'eta_c':>9} {'eta_b':>9} {'m(2.7e-6)':>9} {'m(2.4e-6)':>9} | "
      f"{'worst sub':>9} {'eta':>9} {'m(2.7e-6)':>9} {'m(2.4e-6)':>9} {'gain':>5}")
for c in range(42, 49):
    r = cells.get(c)
    ss = [subs[k] for k in range(4 * (c - 42), 4 * (c - 42) + 4) if k in subs]
    w = max(ss, key=lambda x: x['eta']) if ss else None
    out['per_parent'][c] = {'cell': r, 'worst_sub': w['tag'] if w else None, 'n_sub': len(ss),
                            'gain': (r['eta'] / w['eta']) if (r and w) else None}
    a = (f"{r['eta_c']:9.2e} {r['eta_b']:9.2e} {r['margin'][0]:9.2f} {r['margin'][1]:9.2f}"
         if r else ' ' * 39)
    b = (f"{w['tag']:>6}({len(ss)}) {w['eta']:9.2e} {w['margin'][0]:9.2f} {w['margin'][1]:9.2f} "
         f"{(r['eta'] / w['eta']) if r else float('nan'):5.2f}" if w else '')
    print(f"{c:>5} {a} | {b}")
    if r and 'sr' in r:
        q = r['sr']
        ws = max((x for x in ss if 'sr' in x), key=lambda x: x['sr']['eta'], default=None)
        print(f"{'  sr':>5} {q['eta_c']:9.2e} {q['eta_b']:9.2e} {q['margin'][0]:9.2f} {q['margin'][1]:9.2f} | "
              + (f"{ws['tag']:>9} {ws['sr']['eta']:9.2e} {ws['sr']['margin'][0]:9.2f} {ws['sr']['margin'][1]:9.2f}"
                 if ws else ''))
if len(sys.argv) > 1:
    json.dump(out, open(sys.argv[1], 'w'), indent=1)
    print('wrote', sys.argv[1])
