"""Cross-check every modular state against exact rational values at short indices."""
from fractions import Fraction
from math import gcd
from pathlib import Path
import json
w=Path(__file__).parent
for case in json.loads((w/'finite.json').read_text()):
    p=case['p']; B=case['bound']; nodes=case['nodes']; maximum=500
    value=Fraction(0)
    for n in range(1,maximum+1):
        value+=Fraction(2**n-2,n)
        assert (value.numerator%p==0)==(n in nodes)
    assert not [n for n in nodes if n>=case['t']]
    assert all(n//p==0 or n//p in nodes for n in nodes)
    print(p, 'exact rationals 1..500;',len(nodes),'positive indices;',B,'entries in the finite band certificate')
s=sum((Fraction(2**n-2,n) for n in range(1,322)),Fraction(0))
print('At 321, 107 divides denominator:',s.denominator%107==0,'and numerator mod 107 =',s.numerator%107)
assert s.denominator%107==0 and s.numerator%107
