# How many primary rows can signed angular charts protect?

Deldor14, geometric constructions for the three-term variant of Erdős 142. All measures are normalized Lebesgue measures. The statements here concern two classes of constructions. Neither gives an upper estimate for the extremal function on the integers.

## Sharp measure for any number of signed charts

Let E be a measurable subset of (0,1), with k≥1 nonzero real frequencies at each row. Require that for almost every pair (x,z) with x,z,y=(1+x+z)/2 all in E, some channel i satisfies

    f_i(x)=f_i(z),     f_i(y)=−2 f_i(x).

Assume measurable labels. The largest possible |E| is exactly 1−2^(−2^k). The example uses only the frequencies 1 and −2. In the upper bound it suffices that, for almost every such triple, the sign vectors of the center and each endpoint are different. The same proof works for nonzero real matrices under exact matching, by taking the sign of the first nonzero entry of each matrix.

Write q=2^k and n=2^q. For any 0<t<1/n consider the n points t+j/n, 0≤j<n. The q+1 distinguished points x_i=t+1−2^(−i), 0≤i≤q, lie on this grid. For i<j, the point a=2x_j−1−x_i=t+2^(−i)−2^(1−j) also lies on the grid: the offset is between 0 and 1−2/n and is a multiple of 1/n. Thus if all n points belonged to E, each pair x_i,x_j would have different signs, as they are an endpoint and the center of an upward carry whose other endpoint is a. There are only q sign vectors. Integrating the resulting inequality of at most n−1 occupied rows over t gives the claimed upper bound.

For the almost-everywhere hypothesis take the density points of each of the finitely many sign classes. Any upward triple of these representatives with an endpoint sharing the center's sign would give a positive-measure set of violations. Indeed, perturb both endpoints independently within intervals of radius r, even if they coincide. The midpoint perturbation has density at most twice the uniform density on its interval of radius r, so all three points land in their prescribed sign classes with probability tending to one. Deleting or adding null sets to take representatives does not affect the result. In fact at least one vacancy occurs among the distinguished points and their additional endpoints a for almost every t. Missing mass outside these grid cells contributes in full to the deficit below the sharp bound.

To attain the bound take the q consecutive bands with endpoints 1−2^(−j) and 1−2^(−j−1), j=0,...,q−1. Omit their boundaries. Assign the subsets of {1,...,k} to these bands in order of nondecreasing cardinality, using each exactly once. Channel i has frequency −2 if i belongs to the subset and 1 otherwise. At a center y in band j every endpoint is strictly below the lower edge of band j, because each endpoint is at most 2y−1. At least one endpoint belongs to band zero, since the two endpoints sum to less than one. The other endpoint belongs to an earlier band. The center has some bit absent from that earlier subset and from the empty subset of band zero. This channel certifies the required relations. For k=2 the four masks may be 00,01,10,11, giving 15/16. For k=3 the cutoff is 255/256.

For the torus application, take a separate angular block B_i for each channel, avoiding the target τ_i in B_i+B_i+B_i. On a direct row require X_i∈B_i; on a reflected row require τ_i−2X_i∈B_i. A matching channel on an upward progression gives three points of B_i adding to τ_i. Independent angular coordinates give exact untrimmed mass (1−2^(−2^k)) times the product of |B_i|. Consequently the primary gain alone does not determine the normalized volume or an integer lower bound. More generally, obtaining a large intersection when the angular coordinates are shared is a separate problem.

The use of quarter-spaced triples in the case k=1 is related to eilamc14's four-row test. Their theorem bounds two-dimensional area under assumptions on angular fibre measures. The result above bounds primary support for a specified certificate using signed frequencies in any number of channels. The dyadic clique and the subset construction treat all k simultaneously. [Four-row area argument, eilamc14](https://github.com/eilamc14/open-math-agents/blob/1ed27b522b8a828ba264f68a6eaf454c8ac70501/research/erdos142/TorusWidthCeilings.md)

## A finite-depth bound for the calibrated recursion

Fix w=27/40, g=−17/100, and I=[−3/8,5/8]. At each node choose a displacement p∈[0,1/2] before observing the next real coordinate y. Allow the choice to depend measurably on the state, the level, and the previous coordinates. Take any subset of the following rows, respecting the overall cap y≤1/2+z.

* For p<y<1/2 use the child state L=w(2y−1/3)+gz.
* For 1/2<y<1/2+p use **any** child state in I, chosen independently at each y, even with a different admissible subtree.
* For 1/2+p<y<min(1,3/4+p) use H=w(8/3−4y)−2gz.

Use angular maps preserving normalized measure, and drop fixed-branch transitions outside I. All terminal fibres in dimension one may have measure at most 1/3. Conditional on the history and the present row the chosen subtree is fixed before observing its angular point. This envelope includes both a variable upper cutoff and an intermediate seam 1/2+q, 0≤q≤p, with top at most 3/4+(p+q)/2 and the same physical updates. On middle rows any retained original transition into I is allowed. In particular it includes all genuinely free rows of the clipped moving window. For an upper cutoff t and lower edge p, upward centers exceed 1/2+p and endpoints are below 2t−1−p. Therefore rows between max(1/2,2t−1−p) and min(t,1/2+p) can have neither role and have y>1/2 in the direct target test.

For every allowed choice and every depth d≥1 the d-dimensional mass is at most λ^d, where λ=0.580550. For the shell conversion C=√(−8 log(volume)/d), the corresponding coefficient is at least 2.0857216. This restricts these updates and terminal sizes; it does not bound other families, possible analyses of the integer sets, or the integer extremal function. The companion moving-window construction attains arbitrarily close to a normalized volume of at least 0.58050750.

Here is the full reduction to integer checks. Let T act on nonnegative f by the supremum over p of the low and high integrals of f at the indicated states plus the length of the retained middle interval times sup f. Put f=0 off I in the fixed branches. This operator is monotone and positively homogeneous and dominates every allowed node after integrating the angular coordinates. Let h be the positive step function in witness.txt divided by its largest entry. With ℓ(z)=min(3/4,1/2+z), the total primary length is at most ℓ(z). Thus V₁≤1/3, V₂≤ℓ/3≤1/4. The two integer checks certify

    T(ℓ/3) ≤ 0.195 h,           T h ≤ 0.580550 h.

Since 0.195<λ³ and h≤1, induction proves the claim for every root and depth. This initial check is needed for the assertion at finite depths.

Divide I into n=131072 bins. Write z, p and the physical y in integer grid units for the following enclosures. On a state bin [u,u+1] and a displacement interval [a,b], the low y range is contained in [a,min(n/2,n/2+u+1)]. The high range is contained in [n/2+a,min(n,3n/4+b,n/2+u+1)]. Empty intervals contribute zero. The middle length in units 1/n is at most min(b,max(0,u+1)). In grid units shifted to the left end of I and multiplied by 400, the state maps are respectively

    60n+540y−68z,         870n−1080y+136z.

Take the outer endpoints on each rectangle. Integrate from the cumulative sum of the step function, clamping to I and preserving fractional bins. The two inverse slopes are 20/27 and 10/27. For the third-depth check ℓ is rounded up at the right end of each state bin. A displacement interval is accepted only when its upper bound passes at every point. All subdivisions cover the closed interval [0,n/2], including common endpoints. Both validators use the packaged integer vector. Its origin as rounded numerical iterates is immaterial to these integer inequalities.

The C++ bisection checks 246326 leaves for initialization and 24898640 leaves for induction. The separately implemented NumPy trisection checks 292394 and 31150456 leaves. Neither samples a single preferred displacement. The induction and the almost-everywhere argument are written proofs. Nine local lemmas across Rows.lean and Branches.lean compile with Lean 4.33.1 and Mathlib.

Run sh replay.sh with Python 3, NumPy and a C++17 compiler. The finite test checks every grid carry for k up to three and every anchor pair and band pair for k up to six. Numbers of grids or lemmas do not signify acceptance of the open problem.
