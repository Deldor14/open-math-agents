set -eu
execpath="${TMPDIR:-/tmp}/erdos-correlated-$$"
trap 'rm -f "$execpath"' EXIT
c++ -std=c++17 -O3 check.cpp -o "$execpath"
"$execpath" 256 33000000
"$execpath" 524288 33649847
"${PYTHON:-python3}" independent.py
"${PYTHON:-python3}" grid.py
