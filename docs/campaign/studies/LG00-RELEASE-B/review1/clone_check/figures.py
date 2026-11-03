"""Figures of the second fresh-clone build: per library and per target, peaks in GiB."""
import sys, collections
L, rel_list = sys.argv[1], sys.argv[2]
best = {}
for line in open(L):
    f = line.rstrip('\n').split('\t')
    if len(f) >= 7 and f[6] == '0':
        best[f[0]] = f
cpu = lambda f: float(f[1]) + float(f[2])
pk = lambda f: int(f[5]) if f[5].isdigit() else 0
G = 2 ** 30
rel = set(open(rel_list).read().split())
d = [f for m, f in best.items() if m.startswith('KAM') or m in rel]
a = [f for m, f in best.items() if not (m.startswith('KAM') or m in rel)]
k = [f for f in d if f[0].startswith('KAM')]
print('modules: %d (default %d = %d KAM-dev + %d package; LG00Audit %d)' % (len(best), len(d), len(k), len(d) - len(k), len(a)))
print('CPU: default %.0f s (%.2f h), LG00Audit %.0f s (%.2f h), total %.2f h' % (
    sum(map(cpu, d)), sum(map(cpu, d)) / 3600, sum(map(cpu, a)), sum(map(cpu, a)) / 3600, sum(map(cpu, best.values())) / 3600))
top = sorted(best.values(), key=pk, reverse=True)
print('peaks (GiB): ' + ', '.join('%s %.2f' % (f[0], pk(f) / G) for f in top[:4]))
print('second largest: %.2f GiB; >2 GiB: %d (chains %d); LG00Audit max %.2f GiB' % (
    pk(top[1]) / G, sum(pk(f) > 2 * G for f in best.values()),
    sum(pk(f) > 2 * G for f in best.values() if f[0].startswith('LG00Chains')), max(map(pk, a)) / G))
