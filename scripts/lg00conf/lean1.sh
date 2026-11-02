#!/bin/bash
# Usage: lean1.sh MODULE... : compile each module from $CF/src to $CF/olean, one at a time,
# under a 4 GB cap, after the user-anon gate (<= 20 GB). Stops at the first failure.
. "$(dirname "$0")/env.sh"
anon() { awk '/^anon /{print int($2/1e9)}' /sys/fs/cgroup/user.slice/user-1004.slice/memory.stat; }
for m in "$@"; do
  rel=${m//.//}
  while [ "$(anon)" -gt 20 ]; do echo "gate: anon $(anon) GB, waiting"; sleep 30; done
  mkdir -p "$CF/olean/$(dirname "$rel")" "$CF/logs"
  log=$CF/logs/$m.log
  rm -f "$log"   # a scope that fails to start must not leave an old "exit 0" behind
  systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 bash -c "
    cg=/sys/fs/cgroup\$(cut -d: -f3 /proc/self/cgroup)
    LEAN_NUM_THREADS=1 /usr/bin/time -f 'time %e s, user %U s, maxrss %M KB' nice -n 5 \
      $LEAN -R $CF/src -o $CF/olean/$rel.olean -i $CF/olean/$rel.ilean $CF/src/$rel.lean > $log 2>&1
    rc=\$?
    echo \"exit \$rc cgroup_peak \$(cat \$cg/memory.peak 2>/dev/null)\" >> $log"
  echo "== $m: $(grep -E '^time|^exit' $log | tr '\n' ' ')"
  grep -q '^exit 0' $log || { grep -E 'error' -A6 $log | head -30; exit 1; }
  grep -E 'warning' $log | head -3
done
