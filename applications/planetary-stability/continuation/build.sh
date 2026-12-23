#!/usr/bin/env bash
# Build the external numerical solvers in this application only.
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
if [[ -e build/dual || -e run-main || -e build/prune/run ]]; then
    echo "Use a fresh application directory. Solver hashes are part of each run." >&2
    exit 1
fi
flags=(-fwrapv -DSTATE_DEG=66 -DFRAME_DEG=36 -DKEEP_ANNUAL)
bash validate/build.sh "${flags[@]}" validate/driver.cpp -o run-main
python3 -B experiments/compact.py --prune
(cd build/prune && test -s sources.sha256)
sha256sum --quiet -c build/prune/sources.sha256
for f in driver.cpp fixed.hpp jac.hpp nominal.hpp tails.hpp transport.hpp; do
    python3 -B - "$f" <<'PY'
from pathlib import Path
import sys
name = sys.argv[1]
a = (Path('validate/adaptive')/name).read_bytes()
b = (Path('build/prune')/name).read_bytes()
if b != a and not (name=='fixed.hpp' and b==a+b'\n'):
    raise ValueError('adaptive source mismatch '+name)
PY
done
bash validate/build.sh "${flags[@]}" build/prune/driver.cpp -o build/prune/run
python3 -B continuation/dual/build.py
sha256sum --quiet -c build/dual/manifest.sha256
