#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/verify"; rmdir "$tmp"' EXIT
c++ -O3 -std=c++17 relaxed.cpp -o "$tmp/verify"
"$tmp/verify" witness.txt
python3 independent.py witness.txt
python3 codes.py
