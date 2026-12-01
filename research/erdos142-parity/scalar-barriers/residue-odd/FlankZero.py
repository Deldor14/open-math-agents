"""Finite check before separation; exact stability follows for all q>738."""
from Flanks import build,attach,count,C,D
seed=build(0)
rows=[]
for q in range(max(C+D)+1,741):
    P,U=attach(*seed,q)
    rows.append((q,count(P),count(U)))
stable=rows[-1][1:]
assert rows[-2][1:]==stable
diff=stable[0]-stable[1]
print("stable",stable,"difference",diff)
for name,pred in (("equal mod five",lambda w,v:(w-v)%5==0),
                  ("exact difference stabilized",lambda w,v:w-v==diff),
                  ("both counts stabilized",lambda w,v:(w,v)==stable)):
    last_bad=max(q for q,w,v in rows if not pred(w,v))
    print(name,"first permanent q",last_bad+1,"diameter",369+2*(last_bad+1))
