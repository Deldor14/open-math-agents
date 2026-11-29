#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/verify"; rmdir "$tmp"' EXIT
c++ -std=c++17 -O3 variable.cpp -o "$tmp/verify"
"$tmp/verify" 16 26
"$tmp/verify" 24 38
"$tmp/verify" 30 47
python3 check.py
