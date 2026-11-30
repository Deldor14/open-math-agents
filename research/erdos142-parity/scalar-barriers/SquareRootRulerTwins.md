# Optimal square-root cost for sparse and nearly full binary distance twins

For every sufficiently large integer diameter n, two normalized hosts A,B have identical pair parities at every lag and the same cardinality parity, with

    |A| + |[0,n]∖B| = O(√n).

No such pair can have this sum smaller than √n−1. Moreover A and the holes of B each lie in the union of an absolute constant number of progressions of length O(√n). Writing R=r_k, their capacities therefore satisfy, simultaneously for all k≥3,

    R(n+1)−O(R(ceil(√n))) ≤ α_k(B)−α_k(A) ≤ R(n+1).

Absolute constants suffice. All signed midpoint-bin parities are identical by Frobenius, as are the full histograms modulo two of all [blind tests](BinaryTailCriterion.md). This closes the exponent gap left by the [periodic construction](AlmostFullBinaryTwins.md). The optimality assertion concerns the sum of the two site counts, not a matching lower bound for the capacity error.

**Even diameters n=2q.** Take m=floor(√q), t=floor(q/m). Form a sparse ruler P with marks [0,m−1], m,2m,…,tm, and q (included only once). Use its binary indicator polynomial, with star denoting ordinary coefficient reversal. The two desired polynomials are A=P² and B=PP*. Their ordinary binary norms agree identically, since (P²)(P*²)=(PP*)². The sparse host is simply the ruler dilated by two.

The coefficient of B at q±u for u>0 is the parity of the number of unordered ruler pairs at distance u. Differences between a mark jm and the short initial interval tile [1,tm] exactly once: their respective distances are [(j−1)m+1,jm]. Away from the following exceptional distances the coefficient is thus one:

* the initial distances [1,m−1], which can come from two low marks;
* the multiples m,2m,…,tm, which can come from two high marks;
* q−[0,m−1] and q−{m,2m,…,tm}, if q was added as an extra mark;
* the final interval [tm+1,q], as well as the central coefficient at u=0.

Each listed set is contained in one progression of at most m+2 sites, since q<(m+1)² and t≤m+2. Reflection and translation give a bounded number of such progressions covering every hole of B. The same covering property for A is immediate from the ruler.

**Odd diameters.** Apply the even construction at diameter n−3 and multiply both polynomials by 1+z+z³, of odd weight. Norm equality and both endpoint coefficients are preserved. The new sparse support is contained in three translates of the old one. Except at the first and last three sites, the new dense host can miss a point only if one of those translates has an old hole: three ones give one in the binary field. Thus the covering bounds survive.

Any free subset of one progression of length m+2 has at most R(m+2) sites, so the rank of a union of a bounded number of such sets is O(R(ceil(√n))) by interval partition. Remove the holes from an optimal interval set to obtain the lower bound on α_k(B). The matching site-count obstruction (|A|+|[0,n]∖B|+1)²≥n is proved by cyclic projection in [AlmostFullBinaryTwins](AlmostFullBinaryTwins.md). In particular the strongest possible asymptotic capacity gap, to a factor 1+o(1), is invisible under these data even though the ambiguity is detected by exact cardinality.

The [integer replay](verify_ruler_twins.py) checks full binary polynomial equality at all 492 diameters from 9 through 500, including every intervening odd diameter. It also constructs larger examples directly; at diameter 100000 there are 448 sites in A and 1241 holes in B. The interval asymptotic remains open.
