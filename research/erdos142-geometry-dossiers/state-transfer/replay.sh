set -eu
execpath="${TMPDIR:-/tmp}/erdos-state-$$"
trap 'rm -f "$execpath"' EXIT
c++ -std=c++17 -O3 check.cpp -o "$execpath"
"$execpath"
"${PYTHON:-python3}" verify.py
"${PYTHON:-python3}" grid.py
