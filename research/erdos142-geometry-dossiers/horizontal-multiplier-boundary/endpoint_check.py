"""One rational certificate for the equal-boundary pair."""
from pathlib import Path
from fractions import Fraction as Q
from variance import verify

table=Path(__file__).with_name('variance-weights.tsv').read_text().splitlines()
weight=[(Q(u)+Q(v))/2 for u,v in zip(table[0].split(),table[1].split())]
b=Q(94751,95876)
q=Q(580401475,10**9)
bound=verify(weight,b,b,ceiling=q)
assert bound<=q
print('boundary one-step comparison passed')
