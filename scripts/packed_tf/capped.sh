#!/bin/bash
# HD-LAYER-PIECES: run one command under a memory cap. With a systemd user manager (the rule): systemd-run --user
# --scope -p MemoryMax=CAP -p MemorySwapMax=0. Without one (the user manager exited with the last login session; then
# `systemd-run --user` fails with "Failed to connect to bus"): a watchdog on the anonymous RSS of the command's process
# tree, sampled every 0.2 s, which kills the tree (SIGKILL to its process group) above CAP. Either way INFO receives
# `mode`, `peak_anon_bytes` (the tree's sampled anonymous RSS) and `watchdog_kill`.
# Usage: capped.sh CAP INFO cmd args...      (CAP e.g. 4G)
cap=$1; info=$2; shift 2
capb=$(numfmt --from=iec "$cap")
export XDG_RUNTIME_DIR=${XDG_RUNTIME_DIR:-/run/user/$(id -u)}
export DBUS_SESSION_BUS_ADDRESS=${DBUS_SESSION_BUS_ADDRESS:-unix:path=$XDG_RUNTIME_DIR/bus}
if systemd-run --user --scope -q -p MemoryMax="$cap" -p MemorySwapMax=0 true 2>/dev/null; then
  mode=systemd
  setsid systemd-run --user --scope -q -p MemoryMax="$cap" -p MemorySwapMax=0 "$@" &
else
  mode=watchdog
  setsid "$@" &
fi
pid=$!
tree() {   # the pids of the tree rooted at $1
  local p=$1
  echo "$p"
  for c in $(cat /proc/"$p"/task/*/children 2>/dev/null); do tree "$c"; done
}
peak=0; killed=0
while kill -0 "$pid" 2>/dev/null; do
  tot=0
  for p in $(tree "$pid"); do
    a=$(awk '/^RssAnon/{print $2}' /proc/"$p"/status 2>/dev/null)
    tot=$((tot + ${a:-0} * 1024))
  done
  [ "$tot" -gt "$peak" ] && peak=$tot
  if [ "$mode" = watchdog ] && [ "$tot" -gt "$capb" ]; then
    kill -9 -- -"$pid" 2>/dev/null; killed=1
  fi
  sleep 0.2
done
wait "$pid"; rc=$?
printf 'mode %s\npeak_anon_bytes %s\nwatchdog_kill %s\n' "$mode" "$peak" "$killed" > "$info"
exit $rc
