#!/bin/bash
# V2-PACKED-GROUP (untrusted tooling): one of T''s chains with grouped block modules (`jet_prod_gen.py --group=8`),
# the A/B check of the grouping against PROD-TPP's ungrouped chain (Full 2,149.4 CPU-s, Low 1,789.3).
# Usage: group_pipe.sh [Full|Low]      (default Full; Low keeps blocks 64 and 71 alone: --group-alone=64,71)
# The chain is emitted under the package's chain library `LG00PG` (option `Elab.async false`, prod_pkg_gen.py) with
# the tag `G`, so it shares no module or name with the built `LG00P.TPP.Jet.<stage>`. Built like PROD-TPP: up to
# J = 3 Lean processes, each under 4G, started only while the user's anon memory is below 18 GB, none after DEADLINE
# (04:30 UTC 2 Nov by default; DEADLINE= disables). Resumable (receipts with exit 0 are skipped; the chain is emitted
# only when its module list is missing).
cd /home/scott/KAM-dev-worktrees/v2-packed
T=.lake/v2-packed-prod/tpp; PK=.lake/v2-packed-prod/pkg; L=.lake/v2-packed-prod/logs
export DEADLINE=${DEADLINE-1793593800}
J=${J:-3}
S=${1:-Full}
case $S in
  Full) lc=full; args="--seg-io=13 --led-nodes=40 --group=8" ;;
  Low) lc=low; args="--seg-io=40 --led-nodes=40 --group=8 --group-alone=64,71" ;;
  *) echo "usage: group_pipe.sh [Full|Low]"; exit 2 ;;
esac
python3 -I scripts/packed/prod_pkg_gen.py $PK --chain-lib=LG00PG --check || { echo "STOP: lakefile"; exit 1; }
if [ ! -s $PK/modules_TPP_${S}G.txt ]; then
  ( time bash scripts/packed/py_capped.sh scripts/packed/jet_prod_gen.py $T/$lc.json $T/${lc}_mirror.pkl $PK \
      --stage=$S --tree=TPP $args --modroot=LG00PG --tag=G ) > $T/${lc}G_emit.log 2>&1
  [ -s $PK/modules_TPP_${S}G.txt ] || { echo "STOP: emit"; exit 1; }
fi
bash scripts/packed/run_par.sh 4G $PK $PK/modules_TPP_${S}G.txt $L/group_$lc $J || exit 1
bash scripts/packed/run_gated.sh 4G $PK LG00PG.TPP.Jet.${S}G.ChainCert $L/group_$lc || { echo "STOP: cert"; exit 1; }
echo "GROUP DONE $S $(date -u +%H:%M:%S)"
