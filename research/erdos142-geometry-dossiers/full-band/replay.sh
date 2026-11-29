#!/bin/sh
# Run from the root of the expanded archive; select Python with PYTHON, if needed.
set -eu
py=${PYTHON:-python3}
"$py" four-clip/seed.py four-clip/lower.tsv four-clip/seed.bin
"$py" fine-seed/seed.py four-clip/lower.tsv 1024 64 fine-seed/inner-combined.tsv fine-seed/seed-combined.bin
cd full-band
c++ -O3 -std=c++17 -pthread -DGRID_M=128 -DGRID_N=256 -DOUTER_BANDS=24 terminal.cpp -o old-terminal
./old-terminal ../four-clip/seed.bin ../four-clip/translations.tsv old-cuts.txt old-free.bits old-upper.bits > old-check.txt
c++ -O3 -std=c++17 -pthread terminal.cpp -o refined-terminal
./refined-terminal ../fine-seed/seed-combined.bin ../fine-seed/outer-combined.tsv ../fine-seed/cuts-combined.txt refined-free.bits refined-upper.bits > refined-check.txt
{
    "$py" witness.py old 20 19 36 0 0 0
    "$py" witness.py refined 20 19 36 0 0 0
    "$py" witness.py --graded refined 49 206 127 0 0 0
} > witnessed.txt
cmp witnessed.txt certificate.txt
"$py" marked_plane.py > reproduced-planes.txt
cmp reproduced-planes.txt marked.txt
"$py" all_markers.py > reproduced-full.txt
cmp reproduced-full.txt all-exact.txt
