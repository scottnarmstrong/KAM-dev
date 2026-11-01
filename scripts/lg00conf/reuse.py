"""LG00-CONF final assembly: which LG00-T2 modules to reuse from lg00-app's build, which to compile.

Walks the import closure of the roots through lg00-app's sources (read only). A module already in the
packed environment is a leaf. Any other module is REUSED (its artifacts hardlinked into the overlay,
as Lake would replay it) only if lg00-app built it and every import is either reused or present in the
environment with the same olean hashes as in lg00-app (Lake's own staleness test); otherwise it is
COMPILED (its source copied into $CF/src). Usage: reuse.py [--apply] ROOT...
"""
import os, re, sys

CF = os.environ.get('CF', '/home/scott/KAM-dev-worktrees/lg00-conf/.lake/conf-final')
INT = '/home/scott/KAM-dev-worktrees/v2-packed-gen-int'
APP = '/home/scott/KAM-dev-worktrees/lg00-app'
ENV = [p for p in [os.environ.get('LG00B_BUILD', '')] if p] + [
    INT + '/.lake/lg00p/.lake/build/lib/lean',
    '/home/scott/KAM-dev-worktrees/v2-packed-gen/.lake/lg00-packed/.lake/build/lib/lean',
    INT + '/.lake/build/lib/lean'] + [
    INT + '/.lake/packages/' + d + '/.lake/build/lib/lean' for d in sorted(os.listdir(INT + '/.lake/packages'))]
APPB = [APP + '/applications/lg00/.lake/build/lib/lean', APP + '/.lake/build/lib/lean'] + [
    APP + '/.lake/packages/' + d + '/.lake/build/lib/lean' for d in sorted(os.listdir(APP + '/.lake/packages'))]
SRC = APP + '/applications/lg00'
PARTS = ['.olean', '.olean.server', '.olean.private', '.ilean']
IMP = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', re.M)

def find(roots, m):
    rel = m.replace('.', '/') + '.olean'
    for r in roots:
        if os.path.exists(os.path.join(r, rel)):
            return os.path.join(r, m.replace('.', '/'))
    return None

def hashes(base):
    out = []
    for p in PARTS[:3]:
        h = base + p + '.hash'
        out.append(open(h).read().strip() if os.path.exists(h) else None)
    return out

def imports(m):
    return IMP.findall(open(os.path.join(SRC, m.replace('.', '/') + '.lean')).read())

def main():
    args = sys.argv[1:]
    apply = '--apply' in args
    roots = [a for a in args if not a.startswith('--')]
    cand, leaves, order, seen = {}, set(), [], set()
    def walk(m):
        if m in seen:
            return
        seen.add(m)
        if find(ENV, m):
            leaves.add(m)
            return
        if not os.path.exists(os.path.join(SRC, m.replace('.', '/') + '.lean')):
            sys.exit('MISSING ' + m)
        imps = imports(m)
        for x in imps:
            walk(x)
        cand[m] = imps
        order.append(m)
    for r in roots:
        walk(r)
    status, why = {}, {}
    for m in order:
        if not find(APPB[:1], m):
            status[m], why[m] = 'compile', 'not built in lg00-app'
            continue
        bad = []
        for x in cand[m]:
            if x in cand:
                if status[x] != 'reuse':
                    bad.append(x + ' (compiled)')
            else:
                e, a = find(ENV, x), find(APPB, x)
                if a is None or hashes(e)[0] is None or hashes(e) != hashes(a):
                    bad.append(x + ' (hash)')
        status[m] = 'reuse' if not bad else 'compile'
        why[m] = ', '.join(bad[:3])
    nre = sum(1 for m in order if status[m] == 'reuse')
    print(f'closure: {len(order)} modules outside the environment; reuse {nre}, compile {len(order) - nre}')
    for m in order:
        if status[m] == 'compile':
            print('  COMPILE', m, '--', why[m])
    if apply:
        for m in order:
            rel = m.replace('.', '/')
            if status[m] == 'reuse':
                base = find(APPB[:1], m)
                for p in PARTS:
                    dst = os.path.join(CF, 'olean', rel + p)
                    os.makedirs(os.path.dirname(dst), exist_ok=True)
                    if os.path.exists(base + p) and not os.path.exists(dst):
                        os.link(base + p, dst)
            else:
                dst = os.path.join(CF, 'src', rel + '.lean')
                os.makedirs(os.path.dirname(dst), exist_ok=True)
                open(dst, 'w').write(open(os.path.join(SRC, rel + '.lean')).read())
        with open(os.path.join(CF, 'compile_order.txt'), 'w') as f:
            f.write('\n'.join(m for m in order if status[m] == 'compile') + '\n')
        print('applied; compile order in', os.path.join(CF, 'compile_order.txt'))

main()
