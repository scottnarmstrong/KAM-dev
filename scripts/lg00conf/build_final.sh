#!/bin/bash
# LG00-CONF final assembly: build `LG00.Confinement.lg00_confinement` once the packed T″ bridge exists.
# Usage: scripts/lg00conf/build_final.sh [--prep]   (--prep: everything except Theorem1)
# Plain `lean`, one process at a time, 4 GB cap, anon gate 20 GB; writes only under $CF.
set -u
cd "$(dirname "$0")/../.." || exit 2
. scripts/lg00conf/env.sh
APPSRC=$APP/applications/lg00
ROOTS="LG00.TP.Final.Conf LG00.Box.Data LG00.Box.Balls.All LG00.TPP.Data.Cert LG00.TPP.Final.Static
  LG00.TPP.Final.Conf"
# 1. the environment: LG00-T2's built modules (hash-checked reuse) and the packed LG00 tree
python3 -I scripts/lg00conf/reuse.py --apply $ROOTS || exit 1
scripts/lg00conf/overlay.sh || exit 1
# 2. one copy of every shared module: each overlay file (reused from lg00-app) that lg00-packed also
#    has must be byte-identical to it (the bridge was compiled against lg00-packed's)
bad=0; n=0
while IFS= read -r -d '' a; do
  b=$LG00_PKG/.lake/build/lib/lean/LG00/${a#$CF/olean/LG00/}
  [ -e "$b" ] || continue
  n=$((n+1))
  [ "$a" -ef "$b" ] && continue
  cmp -s "$a" "$b" || { echo "MISMATCH ${a#$CF/olean/}"; bad=1; }
done < <(find "$CF/olean/LG00" -type f \( -name '*.olean' -o -name '*.olean.server' \
  -o -name '*.olean.private' \) -print0)
[ $bad = 0 ] || exit 1
echo "shared files checked: $n (identical)"
# 3. my modules: copy from the repo, compile in order
MODS="LG00.Confinement.Final.BoxCheck LG00.Confinement.Final.Common LG00.Confinement.Final.Assembly"
[ "${1:-}" = --prep ] || MODS="$MODS LG00.Confinement.Theorem1"
for m in $MODS; do
  rel=${m//.//}; mkdir -p "$CF/src/$(dirname "$rel")"; cp "applications/lg00/$rel.lean" "$CF/src/$rel.lean"
done
if [ "${1:-}" != --prep ]; then
  for f in olean olean.server olean.private; do
    [ -e "$LG00B_BUILD/LG00B/TPP/Main.$f" ] || { echo "NOT READY: $LG00B_BUILD/LG00B/TPP/Main.$f"; exit 3; }
  done
fi
scripts/lg00conf/lean1.sh $(grep -v '^$' "$CF/compile_order.txt") $MODS || exit 1
# 4. axioms
[ "${1:-}" = --prep ] && { echo "PREP OK"; exit 0; }
mkdir -p "$CF/src/LG00Ax"
cat > "$CF/src/LG00Ax/Final.lean" <<'AX'
import LG00.Confinement.Theorem1
#print axioms LG00.Confinement.lg00_confinement
#print axioms LG00.TP.lg00_kamTorusStatement_packed
#print axioms LG00.TPP.lg00_kamTorusStatement_packed
#print axioms LG00.TPP.lg00_hamBounds_packed
AX
scripts/lg00conf/lean1.sh LG00Ax.Final || exit 1
cat "$CF/logs/LG00Ax.Final.log"
grep -q "lg00_confinement' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
  "$CF/logs/LG00Ax.Final.log" && echo "FINAL OK" || { echo "AXIOMS NOT STANDARD"; exit 1; }
