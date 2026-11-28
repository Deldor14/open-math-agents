# Equal local defect counts and identical autocorrelation at very different capacities

For a finite integer set H let α_k(H) be its maximum k-progression-free cardinality. Write R_k(n)=α_k([0,n)). For h∈ℤ^(k−2) let t_H(h) count **ordered** tuples of k points of H, with repetitions allowed, whose signed vector of second differences equals h. For fixed k≥3, any f(n)→∞ and all large n, there are A,B⊂[0,n) satisfying

    |A|=|B| ≥ R_k(n)/f(n),
    |A∩(A+i)|=|B∩(B+i)| for every integer i,
    t_A(h)=t_B(h) for every ||h||∞≤n/f(n),
    α_k(A)=(1−o(1))|A|,                  α_k(B)=o(|B|).                    (1)

In particular even the exact total number of genuine k-progressions agrees: subtract the |A| constant tuples from t_A(0) and divide by two. The sets in (1) both have progressions. The [free-versus-nonfree result](HomometricCapacity.md) with a completely free first set gives up equality at zero. Here high concentrations of progressions through a small family of sites explain how the counts can agree.

## Exactly where the progressions in the reflected alphabet lie

Use the four-sum weights u_i from [the first construction](HomometricCapacity.md), allowing arbitrary distinct nonnegative integer labels v_i. Set E={Lu_i+v_i}, F={Lu_i}, with L>2 max v_i; put P=E+F and Q=E−F, translating to start at zero when used as digits. The m² sites have unique representations. The proof that P is 3-free applies verbatim: v_i and v_k average to v_b and each belongs to {v_b,v_c}, so they equal v_b. The ordered difference counts of P and Q agree.

For a three-progression of Q whose labels are (i,j),(b,c),(l,h), the large and small parts separately give

    {i,l,c,c} = {j,h,b,b} as multisets,           v_i+v_l=2v_b.

If b≠c, counting the two copies of b forces i=l=b, and then j=h=c. Otherwise cancel two copies of b. The endpoint pairs are both diagonal or are (i,l),(l,i). For every increasing triple of distinct values in V={v_i} both types occur, each with two endpoint orders. Therefore all nonconstant progressions have diagonal midpoint; removing the m diagonal sites leaves a 3-free set. For k≥4 every nonconstant k-progression has at least two adjacent internal sites. Both are diagonal by the three-site classification, hence their difference has absolute value ≤max v_i. Their large parts vanish. By applying the separate large-part midpoint equation at every position, the sequence of large parts is an arithmetic progression with two consecutive zeros. They are all zero, which by injectivity of the weights forces **every** site to be diagonal. Write F_d(V) for the number of increasing nonconstant (d+1)-term progressions in V. It follows that

    t_Q(0)=m²+c_k F_(k−1)(V),         c₃=4,    c_k=2 for k≥4.                (2)

## Two sizes of alphabet with equal normalized counts

Here is the simple choice at k=3. Choose r=2s+1, an integer t≥2, and a small label set [0,r). For the large set of rt labels take [0,2st+1) and t−1 isolated sites with no extra progressions. The counts of increasing three-progressions are s² and (st)². Formula (2) gives precisely the same t_Q(0)/|Q| in the two alphabets. In the small reflected alphabet a fraction 1/r of sites lie on an r-term progression; in the large reflected alphabet deleting a fraction 1/(rt) removes all progressions. These parameters will be used differently in a product.

For general fixed k, put d=k−1 and r≥2k. Take a small label set of m=10kr sites consisting of [0,r) together with isolated sites. It has F_d([0,r)) increasing progressions. For the large set of mt labels prescribe exactly t²F_d([0,r)) such progressions. Let l be the largest integer with F_d([0,l))≤t²F_d([0,r)). For interval size a,

    F_d([0,a)) = Σ_(q≥1) max(0,a−dq),
    F_d([0,a+1))−F_d([0,a)) = floor(a/d).

The remaining deficit is <floor(l/d). Use one interval of size l and a separate interval of size k for each unit of deficit. These use at most l+k l/d sites, fewer than mt: for example F_d([0,a))≥(a−d)²/(4d) for a≥d by summing or integrating, whereas F_d([0,r))≤r²/(2d), so l≤d+2tr. Fill the remaining sites with singletons.

In all these choices, blocks can be placed without any mixed progressions and with polynomial diameter in mt for fixed k. Take distinct base-three numbers with digits 0 and 1 as block labels, including zero, from a list of length at most mt (the needed labels are O((mt)^2)). This set is 3-free by the least differing ternary digit. Multiply the labels by more than twice the largest block size, then add consecutive offsets to form each block. Reducing a midpoint equation modulo that multiplier separates its low and high parts. The projected three-site progression is constant, so every three-progression and hence every k-progression stays within one block. Place the r-term block at label zero in the small set. Formula (2) now gives the same normalized k-tuple count in both reflected alphabets for all fixed k. All corresponding four-sum gadget sizes and spans are polynomial in rt, with constants depending only on k.

## Swapping the two alphabets and filling the interval

Denote the small pair by P₁,Q₁ and the large pair by P₂,Q₂. Form two guarded digit products: the first has j copies each of P₁ and Q₂, the second has Q₁ and P₂ in the corresponding places. Take the same integer base b, larger than twice all digit diameters; the alphabets may be translated separately to zero. Both products have cardinality H=(m²·(mt)²)^j (use m=r for the special three-term choice) and fit in [0,W) for W=b^(2j). They have identical autocorrelation. A k-tuple has zero defect in the product exactly when each digit has zero defect vector, by successive reduction modulo b. Since the P-alphabets are free and the normalized counts t_(Q_i)(0)/|Q_i| agree, the two products have exactly the same t(0).

In the first host, excluding diagonal letters in every Q₂ position leaves a k-free product of relative size at least 1−j/(mt). In the second, the r consecutive distinguished diagonal symbols in Q₁ have proportion r/m². As in the first-coordinate partition, outside a fraction (1−r/m²)^j all words belong to disjoint full r-term progressions. The largest k-free subset has relative size at most (1−r/m²)^j+R_k(r)/r. Choose t=r and j=⌈C_k r log r⌉ with C_k at least (10k)². The first loss vanishes and the second upper bound tends to zero. One has log W=O_k(r(log r)²).

For the placement into [0,n), take L₀=⌊n/(4W)⌋≥1. Put the two products in the high positions with multiplier 4L₀ and add the same k-free alphabet G⊂[0,L₀) of size R_k(L₀). Both resulting sets fit in [0,n), have equal full difference counts and cardinality H R_k(L₀). Free product survivors stay free because every adjacent low-digit defect has size <2L₀. The disjoint-line upper bound in the second host survives at every fixed low digit. For any signed target vector ||h||∞≤2L₀, a nonzero high defect would give an entry with absolute value strictly greater than 2L₀. Therefore the common local histogram is precisely

    t_A(h)=t_B(h)= t_high(0) t_G(h),        ||h||∞≤2L₀.

Choose r=r(n) tending to infinity sufficiently slowly that 16W≤min(f(n),√n), possible by the bound on W. Then 2L₀≥n/f(n) and tiling gives R_k(n)≤⌈n/L₀⌉ R_k(L₀)≤f(n)R_k(L₀). Multiplication by H≥1 completes (1). This is an obstruction to estimating capacity in a host from its pair data and local defect counts, at the actual interval scale R_k(n). The asymptotic size of that interval maximum remains open here.

All translates of **arbitrary finite patterns with diameter at most 2L₀** also have identical counts in A and B: such a pattern fits only inside a single low block, since two different high sites give blocks separated by more than 3L₀. There are equally many high sites and all low blocks are translates of G. The signed defect-vector comparison above also counts near-progressions of much greater diameter.

[Lean classification of the alphabet and its reflection](LabeledHomometricAP.lean) · [Exact balanced counts in three examples](verify_labeled_gadget.py)

## Which full data do recover the set?

For three sites, complete pair counts and the complete histogram of **absolute** defects determine any nonempty finite set of integers up to translation and reflection. Full signed defect counts alone determine it up to translation. The corresponding statements hold for any compactly supported probability law on the real line. The local window in (1) does not enjoy that conclusion.

Indeed let φ be the characteristic function and let G(t)=φ(t)²φ(−2t) be the characteristic function of the signed defect. The pair law supplies |φ|², hence |G|. The absolute defects supply Re G. For two compactly supported laws with the same data, the real-analytic functions Im G₁ and Im G₂ have equal squares everywhere. Their difference or their sum vanishes identically, by the analytic identity theorem applied to the product. Therefore the signed defect laws agree after a possible reflection. From the signed defect law the centered original law is recovered: for each h≥2 the defect cumulant equals (2+(−2)^h)κ_h, with nonzero multiplier. These cumulants determine all centered moments, and compact support gives moment determinacy.

For integer sets there is also a finite reconstruction using only the two outer strips of the signed histogram. Translate the least site to zero, write l for the diameter, P(z)=Σ_(i∈A)z^i and P*(z)=z^l P(1/z). The diameter is half the largest attained signed defect. Shift the signed histogram into the polynomial F(z)=P(z)² P*(z²); its reversed polynomial equals P*(z)² P(z²). The two endpoint coefficients of P equal 1. At index h≥1 the coefficient of F is 2 P_h plus a polynomial in previously determined coefficients of P and P*, as the only unknown squared-argument index could be at most h/2<h. Read the same formula from the other end to get P*_h simultaneously. Running up to floor(l/2) gives all sites. Thus it is the location and extent of signed information that matter. Full multi-parameter triple correlation is a different data set. [Jaming and Kolountzakis](https://nyjm.albany.edu/j/2003/9-12p.pdf)
