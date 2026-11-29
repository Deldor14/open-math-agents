# A square-root exponent for the number of moments needed to detect a progression

Consider a finite integer host of diameter ℓ, normalized to have minimum zero. Supply all pair-distance counts and one folded histogram through depth Js, in the notation of [IntegerHistogramTails](IntegerHistogramTails.md#reading-just-the-absolute-values). The coefficient list of the zero-sum integer linear form is fixed and nonsymmetric; s is a nonnegative integer. Also supply the q numbers

    Σ_{a∈A} (2a−ℓ)^(2j),    1≤j≤q.

Write d=ℓ−2(s+1). For fixed k≥3 let q_k be the minimum q sufficient on every such host to decide whether there is a nonconstant k-term arithmetic progression. Uniformly as d→∞,

    c_k sqrt(r_k(floor(b_k d))/log d) ≤ q_k ≤ C sqrt(d).

Here r_k(t) is the true k-free capacity of an interval of t integers; constants b_k,c_k are positive. In particular q_k=d^(1/2+o(1)), by the classical Behrend lower bound and r_k≥r₃. The same exponent applies to exact k-free capacity and even recovery up to translation and reflection. The upper bound recovers the host. On the lower-bound side one can give the observer both signed outer strips and all raw moments up to order 2q. These are identifiability statements for arbitrary hosts. They do not estimate r_k on the interval sharply.

### From folded bins to radial counts

For two hosts with the same distances let P,Q be their indicator polynomials and let star mean coefficient reversal in the respective degree. Write P=EF, Q=EF* as in the [factorization proof](IntegerHistogramTails.md#reading-just-the-absolute-values). Then

    D = P+P*−Q−Q* = (E−E*)(F−F*).

If D vanishes, the two unordered pairs of polynomials {P,P*} and {Q,Q*} have the same sum and product, hence are identical. Otherwise put r=ord₀ D. The preceding folded product identity shows that the first folded discrepancy is exactly Jr. Thus, conditional on pair counts, folded data through Js give exactly the same equivalence relation as knowing the counts of sites in each reflected pair of positions through index s.

For indistinguishable hosts D is reciprocal and divisible by z^(s+1), with its nonzero coefficients spanning degree at most d. Their absolute values are at most two, and the first nonzero one has absolute value at least one. Equal even central moments through degree 2q give zero for all centered polynomial moments of D through degree 2q+1: odd ones vanish by reflection, and its total mass is zero. Thus (z−1)^(2q+2) divides D, by expanding falling factorials. Removing its initial power of z preserves this multiplicity. The upper bound of Borwein, Erdélyi and Kós, Theorem 2.1 at L=1/2, bounds the multiplicity by C₀√d. Choosing 2q+2>C₀√d forces D=0. [Primary source, Acta Arithmetica](https://people.tamu.edu/~terdelyi/papers-online/zeros12_rev.pdf)

### A single marked row distinguishes the two capacities

We need finite integer sets E and R, with R=−R, and an offset 1 outside R, such that E+(R∪{1}) contains a k-progression and E+(R∪{−1}) is k-free, all sums unique on both sides. For k≥4 use the alphabet in [ExactFoldedPatterns](ExactFoldedPatterns.md) with e=1 and let R be its noncentral rows before division by two. For k=3 take E={0,4,10} and R={−27,27}. After translation and division by two these are exactly the v=13, s=1 detection hosts in that note; +1 gives the progression and −1 avoids it. In particular E+R and E alone are k-free. Call L an integer greater than 100(1+max|E|+max|R|), where maxima here refer to absolute coordinates.

Put t=floor(d/(1000L)), assumed large. In a k-free subset S of [1,t] of size r_k(t), classify all subsets by their vectors of raw power sums in degrees 0 through h. There are at most

    ∏_{j=0}^h (1+t^(j+1)) ≤ 2^(h+1) t^((h+1)(h+2)/2)

possible vectors. For h=floor(c sqrt(r_k(t)/log t)) with a sufficiently small absolute c this is less than 2^|S| for large t. Choose two different subsets with the same vector, delete their intersection and translate both by minus the least remaining tag. The binomial theorem preserves equal moments. Thus U,V⊆[0,t] are disjoint, U∪V is k-free, their moments agree through h, and by relabeling 0∈U.

Let w=diam E and normalize E to minimum zero (this translates both local hosts). Set B=ℓ−w and a=floor(B/2)+10L(t+1). Construct F⊂[0,B] as follows.

* Include 0,B and the two clusters a+R and B−a−R, which together are reflection invariant.
* For i∈U include a+Li+1. For i∈V include B−(a+Li+1).

Compare A=E+F with A'=E+(B−F). All sums are unique, because within a tag this is the marked-row construction, between tags the spacing exceeds the width, and the two sides and endpoints are separated. The equality of all pair multiplicities follows. For each j≤h the difference of the j-th raw moments of F and its reflection is the sum over U minus the sum over V of the polynomial

    (a+Li+1)^j − (B−a−Li−1)^j.

It vanishes. Convolution with the common E preserves moments through h by binomial expansion. The first possible asymmetric index of F is at least floor(B/2)−12L(t+1)>s for large d, since B=2(s+1)+d−w. The signed products H_E H_F and H_E H_F* agree through Js at both ends by the first-discrepancy identity for F. In particular every supplied folded bin agrees.

Here are the separation details for progression avoidance. For either host use the three groups near 0, B/2 and B. Every point differs from its group center by at most 12L(t+1)+w. Since B≥d−w, four times this error is less than B/2 for large t. Every midpoint equation projects to a midpoint equation of group indices. A k-progression meeting more than one group would therefore meet all three, have k=3, and use one point in each. The midpoint of the two endpoint groups lies within w of B/2, whereas the middle group lies farther than w from B/2. Thus each progression lies in a single group. Each endpoint group is a translate of E.

The middle group splits again near a and B−a. Their separation is at least 20L(t+1)−1; the offsets from those two anchors are at most Lt+w+max|R|+1. The same midpoint estimate forces each progression into one side. On that side project to the tag i by subtracting the anchor and decoding the signed multiple of L. The residual offsets are bounded by w+max|R|+1<L/4, so midpoint equations give exact midpoint equations on tags. The set of tags is contained in U∪V, including the scaffold tag 0; it is k-free. Hence any progression has constant tag. For a nonzero tag there is just a translate of E. At tag zero there are two scaffolds but precisely one has the extra site. Before reflection its offsets are R∪{1}; after reflection the filled scaffold has R∪{−1}, since R=−R. This proves A contains a progression and A' is entirely k-free. Equal cardinality now gives unequal capacities.

Taking h≥2q yields the asserted lower bound after adjustment of absolute constants. The upper bound uses a published multiplicity theorem; the matching exponent on the lower side comes from the tagged construction, even though a single marked row is enough to alter progression avoidance.

The [finite replay](verify_folded_moments.py) uses four ternary digits with binary coefficients and partitions them by parity. It verifies raw moments through degree three, every distance count and progression detection directly for k=3,4,5,6. The square-root exponent is a written proof.

### A capacity gap of order r_k(d) with the same moment data

The preceding construction can mark many tags at once. Choose c in the pigeonhole argument smaller if needed, so the number of distinct moment vectors is ≤2^(|S|/4). One fiber then contains at least 2^(3|S|/4) subsets. A Hamming ball of radius floor(|S|/10) contains at most 2^(H₂(1/10)|S|) subsets, with binary entropy H₂(1/10)<3/4 (equivalently use the binomial theorem with weights 1/9). Take two members outside that distance, delete their intersection, and perform the same translation. Equal zeroth moments give |U|=|V|>|S|/20 up to rounding.

For each i∈U add the symmetric scaffold clusters a+Li+R and B−a−Li−R, keeping the variable singleton sites exactly as before. The fixed scaffolds cancel from every reflected moment difference. Their offsets obey the same separation estimates. All tags on either side are still in U∪V. In the first host each of the |U| positive scaffold tags supplies a separate progression. In the reflected host every filled scaffold has offset −1 and is free. Empty scaffolds and unmarked singleton tags are free as before. Thus the capacities differ by Ω(r_k(t)), which is Ω_k(r_k(d)) by interval subadditivity since t=floor(d/(1000L)) for fixed L. With both signed strips the matching O(r_k(d+O(1))) upper bound is the earlier [signed reconstruction estimate](IntegerHistogramTails.md). For folded bins alone the ambiguity can be much larger even at the very last bin. [Single-bin construction](LastFoldedBin.md)
