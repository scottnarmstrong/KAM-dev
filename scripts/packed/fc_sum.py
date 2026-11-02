#!/usr/bin/env python3
"""V2-PACKED-FIXEDCOST (untrusted tooling): summarize the fixed-cost probes of `fc_meas.sh`.

Usage: fc_sum.py LOGDIR OUT.json

Reads LOGDIR/<name>.cost (wall, user, sys, max RSS, sampled cgroup peak, OOM kills, exit) and, for direct `lean`
runs with `-Dprofiler=true`, the `import took` / `type checking took` lines of LOGDIR/<name>.out. CPU is user + sys.
Rounds once, at the end.
"""
import json
import re
import statistics as st
import sys


def cost(logdir, name):
    kv = {}
    for line in open('%s/%s.cost' % (logdir, name)):
        parts = line.split(None, 1)
        if len(parts) == 2 and parts[0] in ('wall_s', 'user_s', 'sys_s', 'maxrss_kb', 'exit',
                                            'cgroup_sampled_peak_bytes', 'oom_kill'):
            kv[parts[0]] = float(parts[1])
    out = open('%s/%s.out' % (logdir, name), errors='replace').read()

    def secs(m):
        v, u = float(m.group(1)), m.group(2)
        return v / 1000 if u == 'ms' else v
    imp = [secs(m) for m in re.finditer(r'import took ([0-9.]+)(ms|s)\b', out)]
    tc = [secs(m) for m in re.finditer(r'type checking took ([0-9.]+)(ms|s)\b', out)]
    return {
        'cpu': kv['user_s'] + kv['sys_s'], 'wall': kv['wall_s'], 'user': kv['user_s'], 'sys': kv['sys_s'],
        'peak': kv.get('cgroup_sampled_peak_bytes', 0), 'oom': kv.get('oom_kill', 0),
        'exit': kv.get('exit', -1), 'killed': 'terminated by signal' in out,
        'import': sum(imp) if imp else None, 'kernel': sum(tc) if tc else None, 'kernel_each': tc,
    }


def med(names, logdir, key='cpu'):
    return st.median(cost(logdir, n)[key] for n in names)


def main():
    logdir, outp = sys.argv[1], sys.argv[2]
    r = {}
    # The cost of one block module: lake, import, kernel (T'' Full B100 and the cheapest kind, texp B49).
    r['lake_noop'] = {k: med(['e8_noop_%s_%d' % (k, i) for i in (1, 2, 3)], logdir)
                      for k in ('node', 'check', 'S49')}
    r['import_only'] = {}
    for k in ('I_init', 'I_node', 'I_stage', 'I_check', 'I_all'):
        names = ['e8_%s_%d' % (k, i) for i in (1, 2, 3)]
        r['import_only'][k] = {'cpu': med(names, logdir), 'import': med(names, logdir, 'import'),
                               'peak': max(cost(logdir, n)['peak'] for n in names)}
    # The merge A/B: 8 blocks (B100..B107) and 22 blocks (B108..B129), singles and merged, all by `lake build`.
    # Round 0 is the first pass (e5_/e7_ names); rounds 1.. are fc_repeat.sh's interleaved passes (r<k>_ names).
    ab = {}
    for tag, rng, rounds in (('M8s', range(100, 108), 3), ('M22s', range(108, 130), 2)):
        pre0 = 'e5_lake_S' if tag == 'M8s' else 'e7_lake_S'
        runs = [([cost(logdir, '%s%d' % (pre0, i)) for i in rng], cost(logdir, 'e7_lake_%s' % tag))]
        for k in range(1, rounds + 1):
            runs.append(([cost(logdir, 'r%d_lake_S%d' % (k, i)) for i in rng], cost(logdir, 'r%d_lake_%s' % (k, tag))))
        rr = []
        for singles, merged in runs:
            rr.append({
                'singles_cpu': sum(x['cpu'] for x in singles),
                'singles_peak_max': max(x['peak'] for x in singles),
                'singles_all_pass': all(x['exit'] == 0 and x['oom'] == 0 for x in singles),
                'merged_cpu': merged['cpu'], 'merged_peak': merged['peak'],
                'merged_pass': merged['exit'] == 0 and merged['oom'] == 0,
                'saving_cpu': sum(x['cpu'] for x in singles) - merged['cpu'],
            })
        n = len(rng)
        ab[tag] = {'blocks': n, 'rounds': rr,
                   'median_singles_cpu': st.median(x['singles_cpu'] for x in rr),
                   'median_merged_cpu': st.median(x['merged_cpu'] for x in rr),
                   'median_saving_cpu': st.median(x['saving_cpu'] for x in rr),
                   'median_saving_per_module_removed': st.median(x['saving_cpu'] for x in rr) / (n - 1),
                   'merged_peak_max': max(x['merged_peak'] for x in rr),
                   'singles_peak_max': max(x['singles_peak_max'] for x in rr),
                   'all_pass': all(x['singles_all_pass'] and x['merged_pass'] for x in rr)}
    # The kernel inside: direct `lean` with the profiler, singles B100..B107 against M8s's direct run.
    s8 = [cost(logdir, 'e5_lean_S%d' % i) for i in range(100, 108)]
    m8 = cost(logdir, 'e5_lean_M8_sync')
    ab['M8s']['direct_singles_cpu'] = sum(s['cpu'] for s in s8)
    ab['M8s']['direct_singles_kernel'] = sum(s['kernel'] for s in s8)
    ab['M8s']['direct_merged_cpu'] = m8['cpu']
    ab['M8s']['direct_merged_kernel'] = m8['kernel']
    m22 = cost(logdir, 'e7_lean_M22s')
    ab['M22s']['direct_merged_cpu'] = m22['cpu']
    ab['M22s']['direct_merged_kernel'] = m22['kernel']
    # The async control: M8 with Lean's default (asynchronous) elaboration, killed at the 4G cap.
    a = cost(logdir, 'e5_lake_M8')
    ab['M8_async'] = {'cpu': a['cpu'], 'peak': a['peak'], 'oom': a['oom'], 'exit': a['exit']}
    # Lake's no-op cost by the width of the closure: the jet stack; + the jet literal and the certificate copy;
    # + the Full chain's data (Data and its 18 ledger parts, 219 MB of source).
    r['lake_noop_closure'] = {k: med(['e9_noop_%s_%d' % (k, i) for i in (1, 2, 3)], logdir)
                              for k in ('I_check', 'I_cert', 'I_all')}
    # T'' Low: the four blocks with the largest charges, alone and in one module.
    sl = [cost(logdir, 'e10_lake_SL%d' % i) for i in (71, 64, 70, 57)]
    l4 = cost(logdir, 'e10_lake_L4s')
    ab['L4s'] = {'blocks': 4, 'singles_cpu': sum(x['cpu'] for x in sl), 'merged_cpu': l4['cpu'],
                 'saving_cpu': sum(x['cpu'] for x in sl) - l4['cpu'],
                 'saving_per_module_removed': (sum(x['cpu'] for x in sl) - l4['cpu']) / 3,
                 'singles_peak_max': max(x['peak'] for x in sl), 'merged_peak': l4['peak'],
                 'all_pass': all(x['exit'] == 0 and x['oom'] == 0 for x in sl + [l4])}
    r['merge_ab'] = ab

    def rnd(x):
        if isinstance(x, float):
            return round(x, 2)
        if isinstance(x, dict):
            return {k: rnd(v) for k, v in x.items()}
        if isinstance(x, list):
            return [rnd(v) for v in x]
        return x
    json.dump(rnd(r), open(outp, 'w'), indent=1)
    print(json.dumps(rnd(r), indent=1))


if __name__ == '__main__':
    main()
