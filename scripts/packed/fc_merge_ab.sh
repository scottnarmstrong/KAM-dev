#!/bin/bash
# V2-PACKED-FIXEDCOST (untrusted tooling): the merged-block A/B on T''s Full blocks, one Lean process at a time under
# 4G (fc_meas.sh). The probe modules LG00P/FC/{S<i>,M8s,M22s}.lean are scratch copies of LG00P.TPP.Jet.Full.B<i>.
cd /home/scott/KAM-dev-worktrees/v2-packed
PK=.lake/v2-packed-prod/pkg; L=.lake/v2-packed-prod/logs/fc
LP=$(cd $PK && lake env printenv LEAN_PATH); LEAN=$(cd $PK && lake env which lean)
M=scripts/packed/fc_meas.sh
bash $M 4G $PK $L e7_lake_M8s lake build LG00P.FC.M8s
bash $M 4G $PK $L e7_lake_M22s lake build LG00P.FC.M22s
bash $M 4G $PK $L e7_lean_M22s env LEAN_PATH=$LP $LEAN -Dprofiler=true LG00P/FC/M22s.lean
for i in $(seq 108 129); do bash $M 4G $PK $L e7_lake_S$i lake build LG00P.FC.S$i; done
echo "FC-AB DONE $(date -u +%T)"
