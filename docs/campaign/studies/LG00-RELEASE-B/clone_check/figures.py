import sys, collections
L = sys.argv[1]
best = {}
for line in open(L):
    f = line.rstrip('\n').split('\t')
    if len(f) < 7 or f[6] != '0':
        continue
    best[f[0]] = f                                   # the last passing row of each module
def cpu(f): return float(f[1]) + float(f[2])
def wall(f):
    p = f[3].split(':'); return sum(float(x) * 60 ** i for i, x in enumerate(reversed(p)))
def peak(f): return int(f[5]) if f[5].isdigit() else 0
groups = collections.defaultdict(list)
for m, f in best.items():
    g = 'KAM-dev' if m.startswith('KAM') else 'LG00Audit' if m.startswith('LG00Audit') else \
        'LG00Chains' if m.startswith('LG00Chains') else 'LG00'
    groups[g].append(f)
tot = [0, 0, 0]
for g in ('KAM-dev', 'LG00', 'LG00Chains', 'LG00Audit'):
    fs = groups[g]
    if not fs: continue
    c, w = sum(map(cpu, fs)), sum(map(wall, fs)); top = max(fs, key=peak)
    tot[0] += len(fs); tot[1] += c; tot[2] += w
    print('%-11s %5d modules  CPU %8.0f s (%5.2f h)  serial wall %8.0f s  max peak %.2f GB (%s)  >2GB: %d  >4GB: %d' % (
        g, len(fs), c, c / 3600, w, peak(top) / 2**30, top[0], sum(peak(f) > 2 * 2**30 for f in fs),
        sum(peak(f) > 4 * 2**30 for f in fs)))
print('total       %5d modules  CPU %8.0f s (%5.2f h)  serial wall %8.0f s (%.2f h)' % (tot[0], tot[1], tot[1]/3600, tot[2], tot[2]/3600))
allf = sorted(best.values(), key=peak, reverse=True)[:6]
print('largest peaks:', ', '.join('%s %.2f GB' % (f[0], peak(f) / 2**30) for f in allf))
slow = sorted(best.values(), key=cpu, reverse=True)[:5]
print('slowest:', ', '.join('%s %.0f s' % (f[0], cpu(f)) for f in slow))
