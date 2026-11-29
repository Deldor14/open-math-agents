#!/bin/sh
set -eu
py=${PYTHON:-python3}
cp slope-intervals.tsv expected.tsv
"$py" affine_barrier.py
cmp expected.tsv slope-intervals.tsv
c++ -O3 -std=c++17 verify_barrier.cpp -o verify_barrier
./verify_barrier slope-intervals.tsv
