#!/bin/bash
# V2-PACKED-P64 (untrusted tooling): T''s Low chain at the packed scale 2^64 (the rounding leaf `jLeafR`, the forked
# stack `Packed.R`), emitted as the chain `Low64` beside the measured `Low` (P = 128) and built like it: up to J = 3
# Lean processes, each under 4G, started only while the user's anon memory is below 18 GB, none after DEADLINE
# (04:30 UTC 2 Nov by default; DEADLINE= disables). Resumable (receipts with exit 0 are skipped).
# Prep: jet_low_gen.py .lake/v2-packed-prod/tpp/low.json --stage=Low --p=64 --mirror-only
#       --cache=.lake/v2-packed-prod/tpp/low64_mirror.pkl   (under py_capped.sh)
cd /home/scott/KAM-dev-worktrees/v2-packed
T=.lake/v2-packed-prod/tpp; PK=.lake/v2-packed-prod/pkg; L=.lake/v2-packed-prod/logs
export DEADLINE=${DEADLINE-1793593800}
J=${J:-3}
[ -s $T/low64_mirror.pkl ] || { echo "STOP: no mirror"; exit 1; }
if [ ! -s $PK/modules_TPP_Low64.txt ]; then
  ( time bash scripts/packed/py_capped.sh scripts/packed/jet_prod_gen.py $T/low.json $T/low64_mirror.pkl $PK \
      --stage=Low --tree=TPP --p=64 --tag=64 --seg-io=40 --led-nodes=40 ) > $T/low64_emit.log 2>&1
  [ -s $PK/modules_TPP_Low64.txt ] || { echo "STOP: emit"; exit 1; }
fi
bash scripts/packed/run_par.sh 4G $PK $PK/modules_TPP_Low64.txt $L/p64_low $J || exit 1
bash scripts/packed/run_gated.sh 4G $PK LG00P.TPP.Jet.Low64.ChainCert $L/p64_low || { echo "STOP: cert"; exit 1; }
echo "P64 DONE $(date -u +%H:%M:%S)"
