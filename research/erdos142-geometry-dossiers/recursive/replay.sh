#!/bin/sh
set -eu
py=${PYTHON:-python3}
(cd . && shasum -a 256 -c SHA256.txt)
"$py" perron.py 393216 1000000 > reproduced.txt
cmp reproduced.txt perron.txt
c++ -O3 -std=c++17 verify_multiplier.cpp -o verify_multiplier
./verify_multiplier
"$py" logcheck.py
"$py" grid_triples.py > tested-grid.txt
cmp tested-grid.txt grid.txt
"$py" chain.py 6144 1024 5/8 > small-chain.txt
cmp small-chain.txt affine-cert.txt
