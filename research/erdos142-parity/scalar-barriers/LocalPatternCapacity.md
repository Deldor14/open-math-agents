# The capacity information in every short translated pattern

For a finite set H⊂[0,n) of integers let α_k(H) be its largest k-progression-free cardinality and R_k(n)=α_k([0,n)). The L-local data consist of the number of translates in H of **each** nonempty finite pattern of diameter <L. These data cover every number of participating sites. Let U_k(n,L) be the largest ratio α_k(A)/α_k(B) over nonempty hosts with exactly the same such data.

For all n≥1 and 1≤L≤n, write m=⌈n/L⌉ and q=min(m,R_k(n)). Then

    c q/R_k(q) ≤ U_k(n,L) ≤ C q/R_k(q).                                    (1)

The constants can be taken absolute for every k≥3. Thus the change of scale occurs at the mean spacing n/R_k(n). The examples below attain the order of (1) with no two distinct sites in a common L-window. With the **additional** data of all pair distances and all signed near-progression counts through n/f(n), the [balanced counterexample](BalancedDefectCounts.md) still makes the ambiguity unbounded whenever L=o(n). For this stronger data set the order in (1) is an upper bound; sharpness of that order is only proved for the L-local data specified above.

## An observable computed from the local data

Use the sliding average

    W_L(H)=(1/L) Σ_(t∈ℤ) α_k(H∩[t,t+L)).

Only finitely many terms are positive. This average can be recovered without knowing H. On the finite Boolean lattice of subsets S⊂[0,L), use inclusion-exclusion to express the local rank as Σ_(T⊂S)c_T. The empty-set coefficient is zero. On summing over t, each translated pattern T contributes its given count. Alternatively W_L is the average over the L phases of a block partition of the sum of the optimal ranks in its blocks.

In fact, with m as above,

    α_k(H) ≤ W_L(H) ≤ 4m α_k(H)/R_k(m).                                      (2)

The first assertion follows by restricting an optimal subset to the blocks. For the other direction fix any phase, choose local optima in the nonempty blocks and let E⊂[0,m) be a k-free set of size R_k(m). In the block index line keep a uniform translate of 2·E modulo 4m (pointwise doubling). The retained block indices have the same parity. If sites in a k-term progression lie in retained blocks, the integer second differences of their block indices have absolute value at most one, by the floor function, and are even, hence zero. The indices now form an arithmetic progression. Reducing modulo 4m and undoing the common translate and doubling gives a progression in E modulo 2m. Its integer representatives in [0,m) have defects of magnitude <2m, so they form an ordinary k-progression and are constant. All original indices are congruent modulo 4m; the host spans at most m+1 blocks, so they coincide. The local optimum forbids a nonconstant progression within that block. Each block survives with probability R_k(m)/(4m), proving (2). For H={0,L,…,(m−1)L} there is equality at the scale of (2): W_L(H)=m and α_k(H)=R_k(m).

## A cardinality bound and the upper half of (1)

The three kernel-checked statements in [LocalBlockIndices.lean](LocalBlockIndices.lean) prove the floor defect, the parity implication and the projection of an arbitrary finite progression used in (2). The remaining estimates here have written proofs.

Every set of s distinct integers contains a k-free subset of cardinality at least R_k(s)/17. This is a special case of the Komlós–Sulyok–Szemerédi transfer principle. Here is a uniform constant proof for these particular equations. Take independent uniform θ,v on the circle and assign to each site x the point θx+v mod 1. The points of any two different sites are independent uniform (the corresponding integer matrix is an onto torus homomorphism). In cells [i/(4s),i/(4s)+1/(16s)) for i in a k-free subset of [0,s), keep a single representative of each occupied cell. The mean occupancy is 1/16 and its second moment is at most 1/16+(1/16)², so the chance a cell is occupied is at least 1/17. An arithmetic progression would map to a modular progression. All cell positions lie in the first quarter; each second difference is zero over the reals. Their digit errors change the scaled defects by less than 1, giving a true progression on the indices. The indices coincide and only one site was kept. This proves the bound. [O'Bryant, introduction and references](https://math.colgate.edu/~integers/n18/n18.pdf)

The common data give |A|=|B|=s and W_L(A)=W_L(B). Hence their rank ratio is at most 4m/R_k(m) by (2). Independently it is at most 17 min(s,R_k(n))/R_k(s). For x≤y tiling gives R_k(y)≤⌈y/x⌉R_k(x), hence x/R_k(x)≤2y/R_k(y). If s≤R_k(n) apply this with y=R_k(n); otherwise use monotonicity of R_k. The rank ratio is at most 34R_k(n)/R_k(R_k(n)). Taking whichever argument gives q proves the desired upper bound.

## A separated free set of the required size

For n≥4L choose a prime 2n<p≤4n. An extremal set of R_k(n) sites in [0,n) is k-free modulo p since integer second differences have magnitude <2n. A uniformly chosen invertible affine map of the prime field preserves this property. In [0,n) use the blocks [2iL,(2i+1)L) for 0≤i<⌊n/(2L)⌋. In each block the mean number of image sites is λ=L R_k(n)/p. Sampling without replacement gives second moment at most λ+λ². The probability of hitting the block is thus at least λ/(1+λ). There are at least a constant times m blocks, and p≤4n. Some image therefore hits at least c min(m,R_k(n)) blocks. Choosing one site per hit block produces a free A with all separations ≥L, and size s between c q and q. For n<4L one may use a singleton and adjust the absolute constant.

Take B={0,L,…,(s−1)L}. Its rank equals R_k(s). It has the same L-local data as A: both have s singleton occurrences and no occurrences of any larger local pattern. Since R_k(s)≤R_k(q), the ratio is at least c q/R_k(q), proving (1).

For two putative reconstructions another finite bound follows by keeping an optimal set's first L positions and observing that the omitted suffix can contain at most R_k(n−L) of its sites. The retained pattern, if nonempty, occurs in the other host. Hence |α_k(A)−α_k(B)|≤R_k(n−L), with R_k(0)=0. In particular when L=n−o(n) and the larger capacity is at least a fixed fraction of R_k(n), the two capacities agree to relative error o(1). For n−L≥1, the guarded digit inequality R_k((2u−1)v)≥R_k(u)R_k(v) with u=n−L, v=⌊n/(2u)⌋ makes R_k(u)/R_k(n) tend to zero as n/u tends to infinity.
