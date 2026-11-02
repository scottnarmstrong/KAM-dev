#!/bin/bash
# V2-PACKED-FIXEDCOST (untrusted tooling): the import-only probes (a module with only `example : True`) for import
# closures of different widths, by direct `lean` (3 repeats each), and Lake's no-op cost for closures of different
# widths (3 repeats each). One Lean process at a time under 4G (fc_meas.sh).
cd /home/scott/KAM-dev-worktrees/v2-packed
PK=.lake/v2-packed-prod/pkg; L=.lake/v2-packed-prod/logs/fc
LP=$(cd $PK && lake env printenv LEAN_PATH); LEAN=$(cd $PK && lake env which lean)
M=scripts/packed/fc_meas.sh
for r in 1 2 3; do for n in I_init I_node I_stage I_check I_all; do
  bash $M 4G $PK $L e8_${n}_$r env LEAN_PATH=$LP $LEAN -Dprofiler=true LG00P/FC/Imp/$n.lean; done; done
for r in 1 2 3; do
  bash $M 4G $PK $L e8_noop_node_$r lake build KAM.CertificateSharp.Packed.JetNode
  bash $M 4G $PK $L e8_noop_check_$r lake build KAM.CertificateSharp.Packed.JetCheck
  bash $M 4G $PK $L e8_noop_S49_$r lake build LG00P.FC.S49; done
echo "FC-IMP DONE $(date -u +%T)"
