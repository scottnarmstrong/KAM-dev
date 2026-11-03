#!/bin/bash
# HD-SLAB45: the exact-vs-float gap on a small box (#42's cell and generators, chart box Kc 40, Kb 10; S = 26 x 6):
# tf_order2m.py at P = 64 and P = 128, and tf_order2float.py, serially; systemd-run 8 GB, OMP 1.
export XDG_RUNTIME_DIR=/run/user/1004 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1004/bus OMP_NUM_THREADS=1
S=/tmp/claude-1004/-home-scott-KAM-dev-worktrees-hd-layer/a2882637-8baa-49c7-9042-7dab247af6f5/scratchpad
PL=$S/p2/applications/hd11964/validation/cover2-plan-k0.2-d2e-3.json
O=$HOME/kam-data/hd11964/hd-layer; V=$O/slab45/var; G=$O/gen-c42.json.gz; C=$V/chart-c42k.json
cd /home/scott/KAM-dev-worktrees/hd-layer
RUN="systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 nice -n 10"
A="applications/hd11964/scripts"
[ -f $C ] || $RUN python3 -I $A/tf_cell.py $C --plan=$PL --cell=42 --R0=64/49 --Kc=40 --Kb=10 --Nc=128 --Nb=32 \
    > $V/chart-c42k.log 2>&1; echo "chart exit $? $(date -u +%H:%M)"
scripts/packed_tf/anon_gate.sh
/usr/bin/time -v $RUN python3 -I $A/tf_order2float.py $C $G $V/k-float.json --fwd-slow --Kc=26 --Kb=6 > $V/k-float.log 2>&1
echo "float exit $? $(date -u +%H:%M)"
scripts/packed_tf/anon_gate.sh
/usr/bin/time -v $RUN python3 -I $A/tf_order2m.py $C $G $V/k-exact64.json --fwd-slow --Kc=26 --Kb=6 > $V/k-exact64.log 2>&1
echo "exact64 exit $? $(date -u +%H:%M)"
scripts/packed_tf/anon_gate.sh
/usr/bin/time -v $RUN python3 -I $A/tf_order2m.py $C $G $V/k-exact128.json --fwd-slow --Kc=26 --Kb=6 --P=128 --width=288 \
    > $V/k-exact128.log 2>&1
echo "exact128 exit $? $(date -u +%H:%M)"
echo SMALL-DONE
