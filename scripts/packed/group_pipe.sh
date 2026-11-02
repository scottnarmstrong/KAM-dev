#!/bin/bash
# V2-PACKED-GROUP (untrusted tooling): T''s Full chain with grouped block modules (`jet_prod_gen.py --group=8`), the
# A/B check of the grouping against PROD-TPP's ungrouped Full chain (2,149.4 CPU-s). The chain is emitted under the
# package's chain library `LG00PG` (option `Elab.async false`, prod_pkg_gen.py) with the tag `G`, so it shares no
# module or name with the built `LG00P.TPP.Jet.Full`. Built like PROD-TPP: up to J = 3 Lean processes, each under 4G,
# started only while the user's anon memory is below 18 GB, none after DEADLINE (04:30 UTC 2 Nov by default;
# DEADLINE= disables). Resumable (receipts with exit 0 are skipped; the chain is emitted only when its list is missing).
cd /home/scott/KAM-dev-worktrees/v2-packed
T=.lake/v2-packed-prod/tpp; PK=.lake/v2-packed-prod/pkg; L=.lake/v2-packed-prod/logs
export DEADLINE=${DEADLINE-1793593800}
J=${J:-3}
python3 -I scripts/packed/prod_pkg_gen.py $PK --chain-lib=LG00PG --check || { echo "STOP: lakefile"; exit 1; }
if [ ! -s $PK/modules_TPP_FullG.txt ]; then
  ( time bash scripts/packed/py_capped.sh scripts/packed/jet_prod_gen.py $T/full.json $T/full_mirror.pkl $PK \
      --stage=Full --tree=TPP --seg-io=13 --led-nodes=40 --modroot=LG00PG --tag=G --group=8 ) > $T/fullG_emit.log 2>&1
  [ -s $PK/modules_TPP_FullG.txt ] || { echo "STOP: emit"; exit 1; }
fi
bash scripts/packed/run_par.sh 4G $PK $PK/modules_TPP_FullG.txt $L/group_full $J || exit 1
bash scripts/packed/run_gated.sh 4G $PK LG00PG.TPP.Jet.FullG.ChainCert $L/group_full || { echo "STOP: cert"; exit 1; }
echo "GROUP DONE $(date -u +%H:%M:%S)"
