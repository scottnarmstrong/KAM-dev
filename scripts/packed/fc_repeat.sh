#!/bin/bash
# V2-PACKED-FIXEDCOST (untrusted tooling): the merged-block A/B repeated and interleaved (the machine is shared, so
# single timings drift): each round builds the merged module and its singles by `lake build`, alternating which goes
# first. The scratch probe modules' build outputs are removed before each build so that Lake rebuilds them; nothing
# else is touched. One Lean process at a time under 4G (fc_meas.sh).
cd /home/scott/KAM-dev-worktrees/v2-packed
PK=.lake/v2-packed-prod/pkg; L=.lake/v2-packed-prod/logs/fc
M=scripts/packed/fc_meas.sh
fresh() { rm -f $PK/.lake/build/lib/lean/LG00P/FC/$1.* $PK/.lake/build/ir/LG00P/FC/$1.*; }
one() { fresh $1; bash $M 4G $PK $L r$2_lake_$1 lake build LG00P.FC.$1; }
singles() { for i in $(seq $1 $2); do one S$i $3; done; }
for r in 1 2 3; do
  if [ $((r % 2)) -eq 1 ]; then one M8s $r; singles 100 107 $r; else singles 100 107 $r; one M8s $r; fi
done
for r in 1 2; do
  if [ $((r % 2)) -eq 1 ]; then singles 108 129 $r; one M22s $r; else one M22s $r; singles 108 129 $r; fi
done
echo "FC-REPEAT DONE $(date -u +%T)"
