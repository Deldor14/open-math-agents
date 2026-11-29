#!/bin/sh
# Start in the root of the extracted archive.
set -eu
py=${PYTHON:-python3}
"$py" fine-seed/seed.py four-clip/lower.tsv 1024 64 fine-seed/inner-combined.tsv fine-seed/seed-combined.bin
cd continuous-score
shasum -a 256 -c SHA256.txt
"$py" marginal.py
c++ -O3 -std=c++17 histogram.cpp -o histogram
./histogram guarded.tsv marginal.txt 6144 4096 4096 -64 30 192 128 1 guarded-mask.tsv > rebuilt-hist.txt
"$py" independent.py guarded.tsv marginal.txt rebuilt-hist.txt 6144 4096 4096 -64 30 1 guarded-mask.tsv
"$py" certificate.py rebuilt-hist.txt 9 10972 > reproduced-9.txt
"$py" certificate.py rebuilt-hist.txt 10 12318 > reproduced-10.txt
cmp final-9.txt reproduced-9.txt
cmp final-10.txt reproduced-10.txt
"$py" decimal_check.py rebuilt-hist.txt 9 10972
"$py" decimal_check.py rebuilt-hist.txt 10 12318
"$py" geometry_checks.py
"$py" spline.py
