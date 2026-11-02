#!/usr/bin/env python3
"""V2-PACKED-GROUP (untrusted tooling): the Lake configuration of a generated packed package.

Usage: python3 -I scripts/packed/prod_pkg_gen.py PKGDIR [--chain-lib=LG00PG] [--check]

Writes PKGDIR/lakefile.lean (only when its text changes):
  - the package `kam-lg00p`, on top of the core `kam` (a path dependency: the core's builds and its Mathlib are
    reused);
  - the library `LG00P` (the certificate copy, the jet literal, the jet bridge and the ungrouped chains), with the
    core's Lean options. Its text is that of the PROD package's hand-written lakefile, so that its modules keep their
    builds;
  - with `--chain-lib=<R>`, the chain library `<R>` (the modules of `jet_prod_gen.py --modroot=<R>`): the same
    options and `Elab.async false`.
`Elab.async false` makes Lean check a module's theorems one after another. With the default (asynchronous)
elaboration, a module of several `decide +kernel` block theorems runs two kernel checks at once and exceeds the 4G
cap (V2-PACKED-FIXEDCOST). Owner ruling (orchestrator, 2 Nov): this is a per-library option of the generated
packages' chain library, never a `set_option` line in a module, and never in KAM-dev's core library.
With --check, compares instead of writing (exit 1 on a difference).
"""
import os
import sys

BASE = '''import Lake

open Lake DSL

/-- V2-PACKED-PROD (scratch, opt-in): the packed route's LG00 modules, on top of the core `kam`
(path dependency; the core's builds and its Mathlib are reused, as LG00's application package). -/
package «kam-lg00p» where

require kam from "../../.."

/-- The core's Lean options (`lakefile.lean` of `kam`). -/
def lg00pLeanOptions : Array LeanOption := #[
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩
]

/-- The packed route's modules (`LG00P.*`). -/
lean_lib «LG00P» where
  leanOptions := lg00pLeanOptions
'''

CHAIN = '''
/-- The grouped chains (`%s.*`, `jet_prod_gen.py --modroot=%s --group=N`): several block theorems per module,
checked one after another. `Elab.async false` is this library's option (owner ruling, 2 Nov: per library, never a
`set_option` line in a module, never in the core library). -/
lean_lib «%s» where
  leanOptions := lg00pLeanOptions.push ⟨`Elab.async, false⟩
'''


def text(chain):
    return BASE + (CHAIN % (chain, chain, chain) if chain else "")


def main():
    pkg = sys.argv[1]
    chain = next((a.split("=", 1)[1] for a in sys.argv if a.startswith("--chain-lib=")), "")
    t = text(chain)
    p = os.path.join(pkg, "lakefile.lean")
    cur = open(p).read() if os.path.exists(p) else None
    if "--check" in sys.argv:
        print("SAME" if cur == t else "DIFFERS")
        sys.exit(0 if cur == t else 1)
    if cur != t:
        open(p, "w").write(t)
        print("written", p)
    else:
        print("unchanged", p)


if __name__ == "__main__":
    main()
