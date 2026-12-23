#!/usr/bin/env python3
"""Print the tables of docs/explorations/sjsu-full-basis-and-curvature.md from the result files.

Usage: python3 tables.py [--results results]
"""
import argparse
import glob
import json
import os

NAME = {1: 'forward', -1: 'backward'}


def sci(x, digits=2):
    m, e = ('%.*e' % (digits, x)).split('e')
    return '$%s\\cdot10^{%d}$' % (m, int(e))


def flow(ch):
    return '%s, %s year' % ('ABA(8,6,4)' if ch['scheme'] == 864 else 'SABA%d' % ch['scheme'],
                            {1.0: 'one', 0.5: 'half a', 0.25: 'quarter of a'}[ch['h']])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--results', default=os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results'))
    ap.add_argument('--flows-from', type=int, default=8, help='smallest log10 of the horizon in the second table')
    args = ap.parse_args()
    load = lambda pat: sorted((json.load(open(f)) for f in glob.glob(os.path.join(args.results, pat))),
                              key=lambda d: (d.get('log10_years', 0), -d.get('direction', 1)))
    bases = load('basis_*.json')
    print('Bases: the fit on samples, then the rounded frame at every step of the same flow\n')
    print('| Years | Direction | Sampled $B$ | Sampled $BC/T$ | $B$ every step | $C/T$ every step | $BC/T$ every step | Defect of $F^{-1}F-I$ |')
    print('|---|---|---:|---:|---:|---:|---:|---:|')
    for d in bases:
        s = d['fit']['sampled']
        done = bool(d['checks'])
        ch = d['checks'][0] if done else d['checks_unfinished'][0]       # an interrupted check covers part of the run
        print('| $10^{%d}$ | %s | %.3f | %.2f | %.3f | %.3f | **%.2f**%s | %s |' % (
            d['log10_years'], NAME[d['direction']], s['B'], s['BC_over_T'], ch['B'], ch['C'] / d['years'],
            ch['BC_over_T'], '' if done else ' (first %.0f million years)' % (ch['years_covered'] / 1e6), sci(ch['defect'], 1)))
    print('\nThe same frames on other flows\n')
    print('| Years | Direction | Flow | Dates tested | $B$ | $C/T$ | $BC/T$ |')
    print('|---|---|---|---|---:|---:|---:|')
    cross = {(c['basis']): c for c in load('crosscheck_*.json')}
    for d in bases:
        if d['log10_years'] < args.flows_from:
            continue
        tag = '| $10^{%d}$ | %s ' % (d['log10_years'], NAME[d['direction']])
        for ch in d['checks']:
            print(tag + '| %s | every step | %.4f | %.4f | %.2f |' % (
                flow(ch), ch['B'], ch['C'] / d['years'], ch['BC_over_T']))
        finished = {(c['scheme'], c['h']) for c in d['checks']}
        for ch in [c for c in d.get('checks_unfinished', []) if (c['scheme'], c['h']) not in finished]:
            print(tag + '| %s | every step of the first %.0f million years | %.4f | %.4f | %.2f |' % (
                flow(ch), ch['years_covered'] / 1e6, ch['B'], ch['C'] / d['years'], ch['BC_over_T']))
        s = d['fit']['sampled']
        print(tag + '| ABA(8,6,4), half a year | %d samples | %.4f | %.4f | %.2f |' % (
            d['fit']['samples'], s['B'], s['C'] / d['years'], s['BC_over_T']))
        for name, c in cross.items():
            if c['years'] == d['years'] and name.endswith('%s_1e%d.json' % ('fwd' if d['direction'] == 1 else 'bwd', d['log10_years'])):
                print(tag + '| Taylor pilot | %d samples | %.4f | %.4f | %.2f |' % (
                    c['samples'], c['B'], c['C'] / d['years'], c['BC_over_T']))
                if c.get('B_every_quarter_year_tick'):
                    print(tag + '| Taylor pilot | every quarter-year tick | %.4f | | |' % c['B_every_quarter_year_tick'])
    taylor = sorted(load('taylor_*.json'), key=lambda d: (-d['direction'], 'adjusted' in d['axes'], d.get('mode', 'direct')))
    direct = [d for d in taylor if d.get('mode', 'direct') == 'direct']
    if direct:
        print('\nThe billion-year bases on the Taylor pilot, direct inverse at every quarter-year vertex (taylorcheck.py)\n')
        print('| Direction | Basis | Blocks of 50,000 years | $B$ | at year | $C/T$ | at year | $BC/T$ | Symplectic flow, same blocks: $B$ | $C/T$ | its largest $C/T$ in the other blocks |')
        print('|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
        for d in direct:
            T, o = d['years'], d.get('symplectic_flow')
            print('| %s | %s | %d of %d | %.4f | %.2f | %.4f | %.2f | **%.2f** | %s |' % (
                NAME[d['direction']], 'adjusted' if 'adjusted' in d['axes'] else 'as fitted', d['blocks_checked'],
                d['blocks_in_run'], d['B'], d['B_year'], d['C'] / T, d['C_year'], d['BC_over_T'],
                '%.4f | %.4f | %s' % (o['B_same_blocks'], o['C_same_blocks'] / T,
                                      '%.4f' % (o['C_other_blocks'] / T) if o['C_other_blocks'] else '') if o else ' | | '))
        print('\nRatio of the block maxima, Taylor pilot over symplectic flow: smallest, median, largest\n')
        print('| Direction | Basis | Tenth of the run | Blocks | $B$ | $C$ |')
        print('|---|---|---:|---:|---|---|')
        for d in direct:
            for t in d.get('symplectic_flow', {}).get('ratio_of_block_maxima_by_tenth_of_run', []):
                if t['blocks'] >= 20:
                    print('| %s | %s | %d | %d | %s | %s |' % (
                        NAME[d['direction']], 'adjusted' if 'adjusted' in d['axes'] else 'as fitted', t['tenth'], t['blocks'],
                        ' '.join('%.4f' % x for x in t['B_ratio']), ' '.join('%.4f' % x for x in t['C_ratio'])))
    both = [d for d in taylor if d.get('mode') == 'both']
    if both:
        print('\nThe two inverses of the gap monitor on the frame of the Taylor pilot (taylorcheck.py --mode both)\n')
        print('| Direction | Block from year | $C/T$, direct inverse | $C/T$, inverse from the symplectic form | Largest relative difference of the two norms | Largest norm of the difference of the two inverses, over $C$ | Relative defect of $F^{\\mathsf T}\\Omega F$ |')
        print('|---|---:|---:|---:|---:|---:|---:|')
        for d in both:
            T = d['years']
            top = max(d['blocks'], key=lambda r: r['C'])['start']
            for r in d['blocks']:
                if r['start'] % (T // 5) == 0 or r['start'] in (top, T // 10, T - d['span']):
                    print('| %s | %d | %.4f | %.4f | %s | %s | %s |' % (
                        NAME[d['direction']], r['start'], r['C'] / T, r['G'] / T, sci(r['norm_gap'], 1), sci(r['inverse_gap'], 1),
                        sci(r['skew_gap'], 1)))
    adjusted = load('adjusted_*.json')
    if adjusted:
        print('\nColumn lengths adjusted on the every-step row maxima of the inverse (adjust.py)\n')
        print('| Years | Direction | Column factors | Before: $B$ | $C/T$ | $BC/T$ | After: $B$ | $C/T$ | $BC/T$ | After, quarter-year step |')
        print('|---|---|---|---:|---:|---:|---:|---:|---:|---:|')
        for d in adjusted:
            a, T = d['adjusted'], d['years']
            half = [c for c in d['checks'] if c['h'] == 0.5]
            quarter = [c for c in d['checks'] if c['h'] == 0.25]
            after = ('%.4f | %.4f | **%.2f**' % (half[0]['B'], half[0]['C'] / T, half[0]['BC_over_T']) if half
                     else 'not finished | %.4f expected | ' % (a['C_expected'] / T))
            print('| $10^{%d}$ | %s | %.3f to %.3f | %.4f | %.4f | %.2f | %s | %s |' % (
                d['log10_years'], NAME[d['direction']], min(a['factors']), max(a['factors']), a['B_before'],
                a['C_before'] / T, a['BC_over_T_before'], after, '%.2f' % quarter[0]['BC_over_T'] if quarter else ''))
    print('\nQuadratic chart: one fitted initial tensor per horizon, norms at every step of the last pass\n')
    print('| Years | Direction | $B$ | $C/T$ | $H$ every step | $H/B^2$ | Sampled $H$ the fit predicted | $H$ by tenths of the run |')
    print('|---|---|---:|---:|---:|---:|---:|---|')
    every_step = {(b['log10_years'], b['direction']): b['checks'][0]['C'] for b in bases if b['checks']}
    adj = lambda d: d['basis'].startswith('adjusted')                       # chart of an adjusted basis
    name = lambda d: NAME[d['direction']] + (', adjusted' if adj(d) else '')
    charts = sorted(load('curvature_*.json'), key=lambda d: (d['log10_years'], -d['direction'], adj(d)))
    for d in charts:
        r = d['rounds'][-1]
        # C at every step of the same flow
        C = d['C'] if adj(d) else every_step.get((d['log10_years'], d['direction']), d['C'])
        fits = [x['fit_sampled_H'] for x in d['rounds'] if 'fit_sampled_H' in x]
        if not fits and 'fit_sampled_H' in d.get('records', {}):
            fits = [d['records']['fit_sampled_H']]
        print('| $10^{%d}$ | %s | %.3f | %.3f | **%.3f** | %.4f | %s | %s |' % (
            d['log10_years'], name(d), r['B'], C / d['years'], r['H'], r['H'] / r['B'] ** 2,
            '%.3f' % fits[-1] if fits else '', ' '.join('%.2f' % x for x in r['H_by_tenth_of_run'])))
    print()
    for d in charts:
        if 'records' in d:
            how = ' (in pieces from the first pass of %s, tensor refitted in the new frame)' % d['records']['basis']
        else:
            how = ' (first pass from the tensor of %s)' % d['init'] if d.get('init') else ' (first pass from zero)'
        print('  $10^{%d}$ %s, $H$ of each pass: ' % (d['log10_years'], name(d))
              + ', '.join('%.4g' % x['H'] for x in d['rounds']) + how)


if __name__ == '__main__':
    main()
