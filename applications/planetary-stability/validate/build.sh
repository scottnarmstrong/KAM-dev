#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
ulimit -c 0
exec nice -n 19 g++ -O3 -march=native -std=c++20 -Wall -Wextra -fno-math-errno -mprefer-vector-width=512 -fwrapv "$@"
