#!/bin/bash
# HD-LAYER-PIECES: build a production module tree written by production.py (OUT/src, OUT/modules.txt), one module
# per process in the listed order (data, probes, assembly), each under a memory-capped scope (as run_probe.sh), with
# LEAN_PATH = the library's (lake env) plus OUT/build. Records OUT/log/<module>.cost and .out; skips modules whose
# olean exists. Waits while the user's anonymous memory exceeds 20 GB. Usage: build_prod.sh OUT [CAP]
out=$(cd "$1" && pwd); cap=${2:-4G}
cd "$(dirname "$0")/../.." || exit 2
export XDG_RUNTIME_DIR=/run/user/1004 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1004/bus
LP=$(lake env printenv LEAN_PATH)
LEAN=$(lake env which lean)
mkdir -p "$out/build" "$out/log"
while read -r mod; do
  [ -z "$mod" ] && continue
  rel=${mod//.//}
  [ -f "$out/build/$rel.olean" ] && continue
  mkdir -p "$(dirname "$out/build/$rel")"
  while true; do
    a=$(grep '^anon ' /sys/fs/cgroup/user.slice/user-1004.slice/memory.stat | awk '{print $2}')
    [ "$a" -lt 21474836480 ] && break
    sleep 30
  done
  systemd-run --user --scope -q -p MemoryMax="$cap" -p MemorySwapMax=0 bash -c '
    cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
    pkf="$4.peak"
    ( pk=0; while true; do c=$(cat $cg/memory.current 2>/dev/null || echo 0); [ "$c" -gt "$pk" ] && pk=$c;
        echo $pk > "$pkf"; sleep 0.2; done ) &
    smp=$!
    LEAN_PATH="$1" LEAN_NUM_THREADS=1 /usr/bin/time -f "wall_s %e\nuser_s %U\nsys_s %S\nmaxrss_kb %M\nexit %x" \
      nice -n 5 "$2" -R "$3/src" -o "$3/build/$5.olean" -i "$3/build/$5.ilean" "$3/src/$5.lean" \
      > "$4.out" 2> "$4.cost"
    kill $smp 2>/dev/null
    echo "cgroup_sampled_peak_bytes $(cat "$pkf")" >> "$4.cost"; rm -f "$pkf"
    echo "oom_kill $(grep oom_kill $cg/memory.events | awk "{print \$2}")" >> "$4.cost"
  ' _ "$LP:$out/build" "$LEAN" "$out" "$out/log/$mod" "$rel"
  echo "$mod: $(tr '\n' ' ' < "$out/log/$mod.cost") | errors $(grep -c 'error' "$out/log/$mod.out")"
  if [ ! -f "$out/build/$rel.olean" ]; then echo "FAILED $mod"; head -30 "$out/log/$mod.out"; exit 1; fi
done < "$out/modules.txt"
