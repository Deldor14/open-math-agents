# Bounding Roth records by the remainder of an interval

Let $R(n)$ be the largest size of a subset of the first $n$ integers with no nonconstant three-term arithmetic progression, with $R(0)=0$. A positive length $n$ is a **contact** if $n/R(n)$ attains its running maximum. Ties count. An absolute defect $h$ in a set is a value $|x+z-2y|=h$ on three distinct elements. The statements below concern the actual interval Roth number.

## What an endpoint witness implies at earlier lengths

Fix $1\le m\le n\le N$, let $r=R(m)$, and let $b\le R(N)$. For example, an explicit feasible set of size $b$ supplies this last input. Put $s=(N-n)\bmod m$ and define the integer

$$
D=m b-Nr-\bigl(m R(s)-sr\bigr).
$$

* If $D>0$, the length $n$ is a noncontact. The same test applies to all lengths from $m$ through $N$ having the same suffix remainder.
* If $D>(H-1)r$ for $H\ge1$, every maximizing set at length $n$ realizes every absolute defect from 1 through $H$. Thus a positive $D$ certifies all defects up to $\lceil D/r\rceil$.
* For any finite window $W\subseteq[m,N]$, the number of contacts in $W$ is at most the number of its sites with $D\le0$. Conversely, if a certified lower bound for the number of contacts exceeds this latter count for a proposed value $b$, then $R(N)<b$. The locations of the contacts need not be known.

To prove the first claim, a contact satisfies $mR(n)\le nr$. Write $N=n+qm+s$. Subadditivity gives $R(N)\le R(n)+qr+R(s)$. Multiply by $m$ and eliminate the full blocks. For the second claim, if a maximizing set misses $h\in[1,H]$, the previously proved contraction inequality gives $mR(n)\le(n-1+h)r$. The same calculation gives $D\le(h-1)r$. Counting the surviving sites gives the last claim. The proof uses the earlier block and defect lemmas. [Block bound](./RothShortfallAudit.lean) · [Contraction on distinct triples](./RothAllDefectContraction.lean)

## Two finite examples

The set $\{0,1,3,4,9,10,12,13\}$ supplies $b=8$ at $N=14$. With $m=8$, the lengths 11 and 13 give remainders 3 and 1. Using $R(8)=4$, $R(3)=2$, and $R(1)=1$ gives $D=4$ in each case. Both lengths are noncontacts, and every maximizer at either length realizes absolute defect 1. At length 14 the same witness gives $D=8$ and forces defects 1 and 2. Lean checks the simultaneous defect assertion directly, including the witness and the small rank bounds.

For a strict comparison of rank bounds, take $m=18$, $N=22$, and suppose one has all ranks through 18, the rank $R(20)=9$, and the information that there are at least two contacts in $\{18,19,20\}$. The checker verifies that these inputs hold. Here $R(18)=8$. At the trial rank $b=11$, the three suffix remainders are 4, 3 and 2. Their scores $mR(s)-sr$ are respectively 22, 12 and 20, while $mb-Nr=22$. Only site 18 survives, so the two-contact count gives **$R(22)\le10$**. In particular a tie in the score must be retained. The suffix beyond the known endpoint 20 has length 2.

The best possible bound from monotonicity and subadditivity with the stated rank inputs alone is **11**. To see optimality, for $K=\{1,\ldots,18,20\}$ take $P(j)$ to be the minimum cost of a cover of length at least $j$ by pieces in $K$, each piece of length $i$ costing $R(i)$. The function $P$ is monotone and subadditive. It agrees with $R$ on $K$, by subadditivity of the true ranks and the one-piece cover. The recurrence $P(0)=0$, $P(j)=\min_{i\in K}(R(i)+P(\max(0,j-i)))$ gives $P(22)=11$, as checked below. Thus the extra count supplies information beyond every partition bound using those rank inputs. Exhaustive enumeration gives $R(22)=9$. The example demonstrates a strict improvement for the specified data. If all the individual ranks through the window are already supplied, a partition from a known contact site can provide the same constraint.

## Verification

The Lean file proves the residue inequality, the window count and its converse, the defect criterion, the finite count implication at 22 and the unconditional defect example at 14. The Python checker enumerates all progression-free sets through length 22 by adjoining their rightmost point. Across these lengths there are 574 maximizers. Of 2,024 triples $m\le n\le N$, 27 give a positive margin at the true endpoint rank, including six with a nonzero remainder. All 31 resulting defect levels hold in every maximizer at the indicated length. [Lean proofs](./RothContactRemainders.lean) · [Independent exhaustive checker](./check_roth_contact_remainders.py)
