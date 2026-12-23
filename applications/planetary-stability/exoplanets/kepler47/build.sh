#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
umask 027
ulimit -c 0
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
python3 -B configure.py
mkdir -p build
chrt -i 0 nice -n 19 g++ -O3 -march=native -std=c++20 -Wall -Wextra -fno-math-errno \
    -mprefer-vector-width=512 -fwrapv -DSTATE_DEG=66 -DFRAME_DEG=36 -DKEEP_ANNUAL \
    "$@" generated/driver.cpp -o build/run-k47
