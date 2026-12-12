from pathlib import Path
from math import gcd
import json
w=Path(__file__).parent
rows=['import Scan718','namespace Mixed718','set_option maxHeartbeats 6000000','set_option maxRecDepth 10000']
for data in json.loads((w/'finite.json').read_text()):
    p,B,k,nodes=[data[key] for key in ('p','bound','k','nodes')]
    scale=p**k;q=scale*p
    label=f'nodes{p}'
    rows.append(f'def {label} : List ℕ := {nodes}')
    d,u,E=1,0,0
    prev=f'(rfl : block {p} {scale} {label} 1 initial 0 = initial)'
    for lo in range(0,B,512):
        hi=min(lo+512,B)
        for j in range(lo+1,hi+1):
            g=gcd(j,scale); unit=j//g
            d,u,E=unit*d%q,(unit*u+d*(scale//g)*E)%q,(2*E+2)%q
            assert d%p and ((u==0)==(j in nodes))
        name=f'scan_{p}_{hi}'
        rows.append(f'private theorem {name} : block {p} {scale} {label} 1 initial {hi} = ⟨{d}, {u}, {E}, true⟩ :=\n  extendBlock {hi-lo} {prev} (by decide +kernel)')
        prev=name
    rows.append(f'theorem good{p} : good {p} ({p}^{k}) {B} {label} := by\n  unfold good\n  rw [show {p}^{k} = {scale} by decide,{prev}]')
rows.append('end Mixed718');(w/'Nodes718.lean').write_text('\n\n'.join(rows)+'\n')
