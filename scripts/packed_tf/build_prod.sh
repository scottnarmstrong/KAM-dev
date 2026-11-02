#!/bin/bash
# HD-LAYER-PIECES: build a production module tree written by production.py (OUT/src, OUT/modules.txt), one module
# per process in the listed order (data, probes, assembly), each under a memory cap (capped.sh: systemd-run, or the
# anonymous-RSS watchdog without a user manager), with
# LEAN_PATH = the library's (lake env) plus OUT/build. Records OUT/log/<module>.cost and .out; skips modules whose
# olean exists. Waits while the user's anonymous memory exceeds 20 GB (anon_gate.sh). Usage: build_prod.sh OUT [CAP]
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
  scripts/packed_tf/anon_gate.sh
  log="$out/log/$mod"
  LEAN_PATH="$LP:$out/build" LEAN_NUM_THREADS=1 scripts/packed_tf/capped.sh "$cap" "$log.info" \
    /usr/bin/time -f "wall_s %e\nuser_s %U\nsys_s %S\nmaxrss_kb %M\nexit %x" \
    nice -n 5 "$LEAN" -R "$out/src" -o "$out/build/$rel.olean" -i "$out/build/$rel.ilean" "$out/src/$rel.lean" \
    > "$log.out" 2> "$log.cost"
  cat "$log.info" >> "$log.cost"
  echo "$mod: $(tr '\n' ' ' < "$out/log/$mod.cost") | errors $(grep -c 'error' "$out/log/$mod.out")"
  if [ ! -f "$out/build/$rel.olean" ]; then echo "FAILED $mod"; head -30 "$out/log/$mod.out"; exit 1; fi
done < "$out/modules.txt"
