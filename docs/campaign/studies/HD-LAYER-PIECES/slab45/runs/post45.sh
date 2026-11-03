#!/bin/bash
# HD-SLAB45, after the chain (PID $1): the float mirror's two diagnostics, serially, systemd-run 8 GB, OMP 1.
# (1) --scalar-reduce on #49 and #42, to compare with tf_order2m.py (order2mf-c49/c42.json);
# (2) --weighted-rem on #42 and #46;  (3) --scalar-reduce on every slab-4/5 cell and sub-cell.
tail --pid=$1 -f /dev/null
export XDG_RUNTIME_DIR=/run/user/1004 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1004/bus OMP_NUM_THREADS=1
O=$HOME/kam-data/hd11964/hd-layer; V=$O/slab45/var; mkdir -p $V
cd /home/scott/KAM-dev-worktrees/hd-layer
RUN="systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 nice -n 10"
gen() { case $1 in c46) echo $HOME/kam-data/hd11964/prod2/generators-fit-c46-rot.json.gz;; c4[2-9]) echo $O/gen-$1.json.gz;;
        s*) echo $O/slab45/gen-$1.json.gz;; esac; }
chart() { case $1 in c42|c46|c49) echo $O/chart-$1.json;; *) echo $O/slab45/chart-$1.json;; esac; }
ff() {  # tag variant flags...
  t=$1; v=$2; shift 2
  scripts/packed_tf/anon_gate.sh
  $RUN python3 -I applications/hd11964/scripts/tf_order2float.py $(chart $t) $(gen $t) $V/$v-$t.json --fwd-slow "$@" \
      > $V/$v-$t.log 2>&1
  echo "$v $t exit $? $(date -u +%H:%M)"
}
ff c49 sr --scalar-reduce
ff c42 sr --scalar-reduce
ff c42 wr --weighted-rem
ff c46 wr --weighted-rem
for t in c43 c44 c45 c46 c47 c48; do ff $t sr --scalar-reduce; done
for k in $(seq 0 27); do ff s$k sr --scalar-reduce; done
echo POST-DONE
