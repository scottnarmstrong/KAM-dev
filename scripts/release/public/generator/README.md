# Regenerating the generated modules

Most Lean modules of this repository are generated. Nothing in this directory is trusted: whatever it writes, Lean's
kernel checks when the package is built. The scripts here, and the scripts of
[KAM-dev](https://github.com/scottnarmstrong/KAM-dev) at the commit pinned in `lakefile.lean` (`617c5ddb0b3a…`),
regenerate the modules below from the inputs in `inputs/`.

| modules | written by | from |
|---|---|---|
| `LG00Chains/<T>/Jet/<S>/` (the jet chains, `T ∈ {TP, TPP}`, `S ∈ {Low, Full}`) | `jet_prod_gen.py` | `inputs/chains/<T>_<S>.json` and its mirror (KAM-dev's `scripts/packed/jet_low_gen.py --mirror-only`) |
| `LG00/<T>/PK/`, `LG00/PKFormat.lean` (the packed proof of each torus) | `gen_packed.py` | the certificate tree `LG00/<T>/`, the torsion slot models `inputs/torsion/` and the mirrors of both chains |
| `LG00/<T>/Data/Cert.lean`, `LG00/{TP,TPP,Box}/Balls/T38{,a,b}.lean`, `LG00/<T>/{Main,Packed}.lean`, `LG00Audit/` (except `CertAudited.lean`, an input), `LG00Audit.lean`, `LG00.lean` | `assemble.py` | the complete certificates `LG00Audit/<T>/CertAudited.lean` and `inputs/originals/` |

The remaining generated modules (`LG00/TP/`, `LG00/TPP/`, `LG00/Box/` apart from the files above: certificate data,
ball and disc passes, final facts) are the output of the certificate generator of this project, which is not included
here; it also produced the chain inputs `inputs/chains/`. These modules are shipped as generated and are checked by
the kernel like every other module.

## Requirements

Python 3 with numpy, and a checkout of KAM-dev at the pinned commit. After `lake exe
cache get` or `lake build`, Lake has one in `.lake/packages/kam`, which the scripts use by default; set `KAM_DEV` to
use another.

## Regenerate and compare

```
python3 -I generator/check.py ../lg00-gen --jobs 2
```

This computes the four chain mirrors (about 20 to 45 minutes and 3 GB of memory each, two at a time), emits the chains,
the packed modules and the assembled modules into `../lg00-gen/out`, and compares every regenerated module with the
repository's: the Lean code outside comments must be identical token by token, and the whole text, comments
included, word by word (the shipped comments are wrapped at 100 columns, so only line breaks may differ).

The steps by hand, for one torus `T` and chain `S`:

```
python3 -I $KAM_DEV/scripts/packed/jet_low_gen.py generator/inputs/chains/T_S.json --stage=S --mirror-only \
  --cache=mirror_T_S.pkl
python3 -I generator/jet_prod_gen.py generator/inputs/chains/T_S.json mirror_T_S.pkl OUT --stage=S --tree=T \
  --prefix=LG00 --modroot=LG00Chains --seg-io=40 --led-nodes=40 --group=8 --group-alone=64,71   # S = Low
#                                     ... --seg-io=13 --led-nodes=40 --group=8                    # S = Full
python3 -I generator/gen_packed.py --tree T --prefix LG00 --cert CERT_TREE --pkg OUT --stages jet --ham-ported \
  --asm-suffix '' --pk-root 'LG00.{T}.PK' --pk-format LG00.PKFormat --jet-low mirror_T_Low.pkl \
  --jet-full mirror_T_Full.pkl --jet-modroot LG00Chains
python3 -I generator/assemble.py OUT
```

where `CERT_TREE` is `LG00/T/` with `Main.lean` replaced by `inputs/originals/T_Main.lean.in`, `Data/Cert.lean`
by the complete certificate (`LG00Audit/T/CertAudited.lean` in namespace `LG00.T`), and `Torsion/D0.lean`,
`Torsion/V0.lean` from `inputs/torsion/T_D0.lean.in`, `T_V0.lean.in` (the certificate's torsion slot models), as
`check.py` does.
