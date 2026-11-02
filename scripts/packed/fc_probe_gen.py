#!/usr/bin/env python3
"""V2-PACKED-FIXEDCOST (untrusted tooling): write the fixed-cost probe modules into the scratch package.

Usage: fc_probe_gen.py PKGDIR [--check]

Every probe is a copy of built T'' block theorems (`LG00P/TPP/Jet/{Full,Low}/B<i>.lean`, read only) under a new
module name in `LG00P/FC/` of the scratch package, so that building it touches no existing module:
- `S<i>` (Full block i alone, i = 49, 100..129) and `SL<i>` (Low block i alone, i = 71, 64, 70, 57);
- `M8` (Full blocks 100..107 in one module, Lean's default asynchronous elaboration: the control that is killed at
  4G), `M8s` (the same, `set_option Elab.async false`), `M22s` (Full blocks 108..129, likewise) and `L4s` (Low
  blocks 71, 64, 70, 57, likewise);
- `Imp/I_<w>`: an empty module (`example : True`) whose imports are closures of increasing width.
With --check, compares against the files on disk instead of writing (exit 1 on a difference).
"""
import os
import sys

HEAD = '''/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module
'''
OPEN = 'open KAM KAM.Certificate KAM.CertificateSharp.Packed\n\n'


def thm(pkg, chain, i):
    s = open('%s/LG00P/TPP/Jet/%s/B%d.lean' % (pkg, chain, i)).read()
    a, b = s.index('theorem blk%s_' % chain), s.index('end LG00P.TPP')
    return s[a:b].rstrip() + '\n'


def imports(pkg, chain, i):
    s = open('%s/LG00P/TPP/Jet/%s/B%d.lean' % (pkg, chain, i)).read()
    return s[s.index('module\n') + len('module\n'):s.index('/-!')]


def merged(pkg, chain, blocks, doc, sync):
    # The first probe (M8, the async control) separated its theorems by two blank lines; the later ones by one.
    sep = '\n' if sync else '\n\n'
    opt = 'set_option Elab.async false\n\n' if sync else ''
    return (HEAD + imports(pkg, chain, blocks[0]) + '/-!\n# Fixed-cost probe (scratch, V2-PACKED-FIXEDCOST)\n\n' +
            doc + '\n-/\n\n' + opt + '@[expose] public noncomputable section\n\nnamespace LG00P.TPP\n\n' + OPEN +
            sep.join(thm(pkg, chain, i) for i in blocks) + '\nend LG00P.TPP\n')


def single(pkg, chain, i):
    s = open('%s/LG00P/TPP/Jet/%s/B%d.lean' % (pkg, chain, i)).read()
    a, b = s.index('/-!'), s.index('@[expose]')
    name = 'Block' if chain == 'Full' else 'Low block'
    doc = '%s %d alone (a copy of `LG00P.TPP.Jet.%s.B%d`).' % (name, i, chain, i)
    return s[:a] + '/-!\n# Fixed-cost probe (scratch, V2-PACKED-FIXEDCOST)\n\n' + doc + '\n-/\n\n' + s[b:]


IMPS = {
    'I_init': [],
    'I_node': ['KAM.CertificateSharp.Packed.JetNode'],
    'I_stage': ['KAM.CertificateSharp.Packed.JetStage'],
    'I_check': ['KAM.CertificateSharp.Packed.JetCheck'],
    'I_cert': ['KAM.CertificateSharp.Packed.JetCheck', 'LG00P.Jet', 'LG00P.TPP.Data.Cert'],
    'I_all': ['LG00P.TPP.Jet.Full.Data', 'LG00P.TPP.Data.Cert', 'LG00P.Jet'],
}


def imp(mods):
    return (HEAD + '\n' + ''.join('public import %s\n' % m for m in mods) +
            '\n/-! # Fixed-cost probe (scratch) -/\n\n@[expose] public section\n\nexample : True := trivial\n')


def files(pkg):
    out = {}
    for i in [49] + list(range(100, 130)):
        out['S%d' % i] = single(pkg, 'Full', i)
    for i in (71, 64, 70, 57):
        out['SL%d' % i] = single(pkg, 'Low', i)
    out['M8'] = merged(pkg, 'Full', list(range(100, 108)), 'Blocks 100 to 107 of T″ Full in one module.', False)
    out['M8s'] = merged(pkg, 'Full', list(range(100, 108)),
                        'Blocks 100 to 107 of T″ Full in one module, elaborated one after another.', True)
    out['M22s'] = merged(pkg, 'Full', list(range(108, 130)),
                         'Blocks 108 to 129 of T″ Full in one module, elaborated one after another.', True)
    out['L4s'] = merged(pkg, 'Low', [71, 64, 70, 57],
                        'The four T″ Low blocks with the largest charges (71, 64, 70, 57) in one module, elaborated '
                        'one after another.', True)
    for k, v in IMPS.items():
        out['Imp/' + k] = imp(v)
    return out


def main():
    pkg = sys.argv[1]
    check = '--check' in sys.argv[2:]
    bad = 0
    for name, text in files(pkg).items():
        p = '%s/LG00P/FC/%s.lean' % (pkg, name)
        if check:
            if not os.path.exists(p) or open(p).read() != text:
                print('DIFFERS', name)
                bad += 1
        else:
            os.makedirs(os.path.dirname(p), exist_ok=True)
            open(p, 'w').write(text)
    print('%d probe modules %s' % (len(files(pkg)), 'checked, %d differ' % bad if check else 'written'))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
