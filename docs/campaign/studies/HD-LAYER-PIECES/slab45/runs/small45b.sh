#!/bin/bash
export XDG_RUNTIME_DIR=/run/user/1004 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1004/bus OMP_NUM_THREADS=1
O=$HOME/kam-data/hd11964/hd-layer; V=$O/slab45/var; G=$O/gen-c42.json.gz; C=$V/chart-c42k.json
cd /home/scott/KAM-dev-worktrees/hd-layer
RUN="systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 nice -n 10"
A="applications/hd11964/scripts"
$RUN python3 -I $A/tf_order2float.py $C $G $V/k-floatfm.json --fwd-slow --Kc=26 --Kb=6 --f-mass=3.58e-5 > $V/k-floatfm.log 2>&1
echo "floatfm exit $? $(date -u +%H:%M)"
scripts/packed_tf/anon_gate.sh
/usr/bin/time -v $RUN python3 -I $A/tf_order2m.py $C $G $V/k-exact128.json --fwd-slow --Kc=26 --Kb=6 --P=128 --lb=134 \
    --width=288 > $V/k-exact128.log 2>&1
echo "exact128 exit $? $(date -u +%H:%M)"
echo SMALLB-DONE
