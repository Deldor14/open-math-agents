# How many exterior points can prevent every local enlargement of a Roth set?

Let $[n]=\{0,\ldots,n-1\}$ and let $R(n)$ be the largest size of a subset containing no three distinct terms in arithmetic progression. The absolute defect of three distinct sites, with $b$ designated as the midpoint, is $|a+c-2b|$. Write $W(n)$ for the largest size of a progression-free set missing defect one. Write $V(n)$ for the largest size subject also to the condition that each site has a neighbor at distance one.

**Theorem.** Let $P=P(n)\ge7$ be integral and $\sqrt P\,R(n)=o(n)$. For each of the three maxima $R,W,V$ there are sets in the corresponding class of size $(1-o(1))$ times that maximum with the following property. Even if edits are allowed simultaneously throughout the two entire integer windows
$$
 [-P,P],\qquad [n-1-P,n-1+P],
$$
no progression-free replacement retaining the set outside the windows and making all its changes in the windows increases its cardinality. There are exactly four original points in each window. Competitors can delete all eight and can use new positions outside $[n]$ within the windows. The sets for the three maxima are selected separately.

A finite construction enforces the obstruction with $O(\sqrt P)$ prescribed sites in intervals of length $O(P)$ near each end. This order is necessary for a stand-alone set enforcing the obstruction with only four occupied sites in a window of length $2P+1$. The theorem applies to near maxima. The status of defect one in every genuine maximum on a long plateau remains open in this work. The preceding [plateau theorem](https://github.com/Deldor14/open-math-agents/blob/e6d90e3af46a0e35a239196043a97e2d0412beea/research/erdos142-hinge/RothPlateauCubes.md) permits at most one missing positive defect up to the plateau length.

## Close triples and distant pairs

Call integer roots $C$ separated if every ordered triple satisfying $|a+c-2b|\le3$ has $a=b=c$. Then $A=C+\{0,1\}$ is free and misses defect one. A triple of sites with defect at most one has root defect at most three, so its three sites lie in a single pair. Conversely a free set in which every site has a neighbor at distance one is a disjoint union of maximal runs of length two. If it also misses defect one, consecutive roots have distance at least four (distance three gives the sites $a,a+1,a+3$). For three different roots the two endpoint bits and the midpoint bit can change the signed defect by each integer from $-2$ to $2$. Any root defect in $[-3,3]$ would give three distinct sites with defect at most one. For a nonconstant triple with a repeated root, the distance between two roots already gives the required bound.

Here is an exact criterion for a prescribed site $x$ to be excluded by two arbitrarily distant sites from an extension of a given finite separated root set $C$. Such an extension exists precisely when some $w\in[x-2,x+1]$ lies outside $C+[-3,3]$ (all intervals here on the integers). To see necessity, take large sites $v=y+i$, $z=z_0+j$, with $i,j\in\{0,1\}$ and $x+z=2v$. Then $2y-z_0=x+j-2i=w$. For any old root $b$, separation applied to $b,z_0,y$ gives $|b-w|>3$ once the selected roots are beyond $C$. Conversely take $y$ arbitrarily large and add $y,2y-w$ as roots. Among triples involving different groups (old roots, $y$, $2y-w$), only $b+(2y-w)-2y=b-w$, and its endpoint reversal, have zero coefficient of $y$. All other mixed defects tend to infinity in absolute value. Choosing $i,j$ with $w=x+j-2i$ gives the claimed progression. This proof also works successively for finitely many targets by keeping all new roots far beyond all target projections.

Use $C=\{0,4\}$ at the left edge. Its occupied sites are $0,1,4,5$. The safe positions from the criterion are exactly $[-1,6]$. Every free subset of those eight positions has size at most four. This follows by checking their 256 subsets, including all endpoint cases, in the Lean kernel. Thus blocking the remaining positions of $[-P,P]$ by two sites each beyond $P$ prevents every local improvement. The formal theorem `boundary_obstruction` proves this for every integer $P\ge7$.

## An order-optimal finite prescription

Put $q=4^t$, with $t$ least such that $4q\ge P+2$. Let $D$ be the integers having $t$ base-four digits from $\{0,1\}$, allowing leading zeroes. Then $|D|=\sqrt q$, $2D+D=[0,q-1]$ by digitwise representation, and $D$ is free by reduction modulo four and induction.

For each of $(s,w_0)=(1,8),(-1,-4)$, in this order, adjoin two packets of roots
$$
 U=Y+4sD,\qquad Z=2Y-w_0-4sD .
$$
At each step put $K=4q+10$, $M=\max(K,\max C)$ and $Y=10(M+1)$. Each packet internally is separated since its signed defects are multiples of four and $D$ is free. Roots in the three groups lie within $M$ of $0,Y,2Y$, respectively. A mixed defect with nonzero coefficient of $Y$ has absolute value at least $Y-4M>3$. The remaining mixed triples have their midpoint in $U$, one endpoint in $Z$ and an old endpoint $b$. Their defects, up to sign, are $b-w$ with $w$ in
$$
 2U-Z=w_0+4s[0,q-1].
$$
Every such $w$ has distance at least four from $0,4$. Roots of the preceding packets, when present, are above $K+3$, while $|w|\le K$. This proves separation after both steps.

For $x\in[-P,P]\setminus[-1,6]$, the four consecutive integers $[x-2,x+1]$ contain a multiple $w$ of four. On the left $-4q\le w\le-4$, and on the right $8\le w\le4q+4$. Thus $w=2y-z_0$ for roots of the appropriate packets. With $w=x+j-2i$, the sites $y+i,z_0+j$ are both beyond $P$ and complete the progression. The constructed set has $2+4\sqrt q$ roots, all nonnegative. Its span is $O(P)$ because the maximum grows by at most a constant factor in each of two steps. Reflecting a copy about $x\mapsto n-1-x$ gives a second boundary pattern. For $n$ larger than a fixed constant times $P$, combining the two preserves root separation: reflection sends roots to $n-2-C$, and a mixed defect has a nonzero coefficient of $n-2$ and an error at most four times the maximum root. The guard sites for both ends are outside both edit windows.

For necessity, suppose a finite free set of $m$ points has four points in the window and admits no one-point addition there. Each of the other $2P-3$ sites must complete a progression with two occupied points. Each unordered pair blocks at most three third sites, giving $2P-3\le3\binom m2$. This proves the claimed order for the cost of a finite prescription.

## Planting the boundary conditions at near-optimal size

The same argument works for three different choices of the basic objects. For $R$, take sites and forbid defect zero on distinct inputs. For $W$, take sites and forbid signed defects $-1,0,1$ on distinct inputs. For $V$, take the separated roots and forbid signed defects in $[-3,3]$ on nonconstant triples, including repeated inputs. Use an extremal set of these objects with size $m=R(n),W(n),V(n)/2$, respectively, in the appropriate interval (roots lie in $[0,n-2]$). Each $m\asymp R(n)$: even dilates of free sets are admissible for $W$, and $4B+\{0,1\}$ is admissible for $V$ whenever $B$ is free and the points fit. Partitioning $[n]$ into a bounded number of shorter intervals gives the comparison.

Write $F$ for the prescribed sites or roots already constructed, $f=|F|=O(\sqrt P)$. The base-three construction with digits $0,1$ gives $R(n)\gg n^{\log_3 2}$, with $\log_3 2>1/2$. Hence $f=o(n/R(n))$ implies $f=o(m)$ and $P=o(n)$. Trim the last $w=\lceil\sqrt{n f m}\rceil$ positions of the extremal input and shift what remains by a uniform $u\in[0,w-1]$. Here $fm=o(w)$ and $w=o(n)$. Trimming costs at most $R(w)=o(m)$. Indeed $R(n)\ge R(w) R(\lfloor n/(2w)\rfloor)$ by the free product $B+2wD'$ of optimal low and high digits, and the second factor tends to infinity.

Delete translated points that collide with $F$, or one translated point from each forbidden mixed triple, then adjoin $F$. For a fixed choice of one prescribed and two translated inputs, or two prescribed and one translated input, and a fixed signed defect, the equation is affine in the shift with nonzero coefficient. The coefficient is the sum of a nonempty proper subset of $1,-2,1$. Each equation holds for at most one shift. This also covers repeated inputs within either group. Thus the expected deletion count, including collisions, is
$$
 O\big((fm^2+f^2m+fm)/w\big)=o(m).
$$
Some shift retains $(1-o(1))m$ original objects. For roots, restore their adjacent pairs at the end. The required four sites in each window remain and every position outside its safe interval is blocked by the prescribed exterior pairs. The eight-site bound prevents any further gain in either window, even when the two replacements are chosen jointly.

## Related constructions and verification

The base-four digit splitting is a classical thin-basis device. Saturation by three-term progressions with square-root-size sets has also been studied in cyclic groups and vector spaces. The requirements here include exterior witnesses in the ordinary integer interval, missing unit defect, paired sites and preservation of near-optimal size under a simultaneous boundary prescription. The translation argument adapts the earlier prescribed-point comparison for $R$. [Nathanson on thin bases](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2010-138.pdf) · [Small complete progression-free sets in cyclic groups and vector spaces](https://arxiv.org/abs/2606.30186) · [Prescribed points for the interval Roth number](./RothExtensions.md).

[RothBoundaryGuards.lean](./RothBoundaryGuards.lean) proves the simultaneous finite obstruction at one end, including the cardinality conclusion. It also proves the separated-packet union lemma, the digit covering and the absence of progressions in the digit set. The two-sided construction, sharp size order and asymptotic planting argument are proved above. [The independent finite checker](./check_roth_boundary_guards.py) verifies both the successive and the digit construction using integer arithmetic.
