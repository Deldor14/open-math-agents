"""Regenerate the two upstream PNT+ dependencies in this directory.

Usage: python3 prepare_pnt.py /path/to/PrimeNumberTheoremAnd
The original Lean proofs are by the PNT+ contributors, under Apache-2.0.
The Mertens adaptation removes the blueprint documentation and its Architect
import. The EulerMaclaurin module is byte-identical to the pinned source.
"""
import hashlib
from pathlib import Path
import re
import subprocess
import sys
def strip_blueprint(s):
    # Only the project documentation attributes and prose commands use Architect.
    def comment(i):
        depth=1;i+=2
        while depth:
            if s.startswith('/-',i):depth+=1;i+=2
            elif s.startswith('-/',i):depth-=1;i+=2
            else:i+=1
            if i>len(s):raise ValueError('unclosed comment')
        return i
    out=[];pos=0
    for hit in re.finditer(r'(?m)^(@\[blueprint\b|blueprint_comment\s+/--)',s):
        if hit.start()<pos:continue
        out.append(s[pos:hit.start()]);i=hit.end()
        if hit.group().startswith('blueprint_comment'):
            pos=comment(s.index('/--',hit.start()));continue
        depth=1
        while depth:
            if s.startswith('/-',i):i=comment(i)
            elif s[i]=='"':
                i+=1
                while s[i]!='"':i+=2 if s[i]=='\\' else 1
                i+=1
            else:
                depth+=int(s[i]=='[')-int(s[i]==']');i+=1
        pos=i
    return ''.join(out)+s[pos:]

root = Path(__file__).resolve().parent
repo = Path(sys.argv[1])
commit = '55270df807213fc3584523d09e0311d7dc073ff5'
files = {
    'PrimeNumberTheoremAnd/EulerMaclaurin.lean': 'a1def4a9f8f0b36864c5d480db137c1d86be3db1a47b67ae151e587a99167146',
    'PrimeNumberTheoremAnd/IEANTN/Mertens.lean': '968a14fac4ad93ae994e7560d4678487658fa1918932bff8001893a314d4bb87',
}
for name, expected in files.items():
    source = subprocess.check_output(['git', '-C', repo, 'show', commit + ':' + name], text=True)
    data = strip_blueprint(source).replace('import Architect\n', 'import Mathlib\n').encode()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError('Source hash mismatch for ' + name)
    dest = root / name
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(data)
    print(expected, name)
