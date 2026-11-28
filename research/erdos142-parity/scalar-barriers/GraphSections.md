# Unrestricted graph heights and the inverse interval maximum

Fix k≥3. Write R(t)=r_k(t) and J(u)=min{t:R(t)≥u} for integers u≥1. Coordinates in integer boxes begin at zero. Let G(n,h;b) be the largest size of a k-AP-free subset of the box [0,n)×[0,h) containing at most b points on each vertical line. Here 1≤b≤h. In the plane a progression has a common vector step, and that vector must be nonzero for the progression to be nonconstant.

For all n,h,b≥1 as above,

    (1/6) min(nb,R(nh)) ≤ G(n,h;b) ≤ min(nb,2R(nh)).                 (1)

For b=1, when R(nh)/n→∞ an admissible graph covers 1−o(1) of the n inputs. For each fixed coverage target c in (0,1), the least h covering at least cn inputs is comparable to J(n)/n with constants depending only on c, uniformly in k≥3. The least h covering **all** inputs lies between c₀ J(n)/n and C J(n)J(⌈C log(2n)⌉)/n. Thus a full unrestricted graph is profoundly different in size from a [bit-additive graph](DigitalHeightBarrier.md), whose least integer height has exponential rate φ on j bits.

## Packing a rectangle

The map (x,y)↦(2h−1)x+y embeds the box in an interval of length ≤2nh. In any image progression the adjacent additive defects of y have absolute value ≤2h−2, so all its column defects in x and y are zero. This proves the upper bound by splitting an interval of length 2nh in two.

For the lower bound take V optimal in [0,nh). Embed in a prime field of order 2nh<p≤4nh and apply a uniformly chosen invertible affine map. This image is free in the field: before the map, adjacent second differences have absolute value <p and hence a modular progression gives an integer progression. In each block [hx,hx+h) let X be its count. The images of distinct sites are a uniform pair without replacement. Thus λ=E X=hR(nh)/p and Var(X)≤λ. Keep up to b points per block. Their inverse images under the ordinary encoding (x,y)↦hx+y form a free subset of the box, since any nonconstant box progression would give a nonconstant progression in its injective linear encoding.

For a nonnegative integer X, min(X,b)≥bX/(X+b−1) for X>0 (use zero at X=0). Cauchy–Schwarz therefore gives

    E min(X,b) ≥ b(EX)²/[EX²+(b−1)EX] ≥ bλ/(b+λ).

As λ≥R(nh)/(4n), summing this bound over columns gives at least nbR(nh)/(4nb+R(nh)), proving (1), even with constant 1/5. For b=1 the estimate nλ/(1+λ) also proves the near-full assertion.

## Passing from constant coverage to full coverage

We record an elementary uniform scaling fact. For each fixed K≥1 there is B_K independent of k≥3 such that J(⌈Ku⌉)≤B_K J(u). Choose a fixed 3-free alphabet of size ≥⌈K⌉+1 in an interval [0,a), for example binary digits in base three with enough places. The guarded product with a k-free set on [0,J(u)) gives R((2a−1)J(u))≥R₃(a)u. The same argument rescales a fixed positive fraction of u upwards, rounding u if necessary.

If a graph has ≥cn sites, the upper estimate gives R(2nh)≥cn, so J(n)≤C_c nh. Conversely take h=⌈J(⌈K n⌉)/n⌉ with K≥4c/(1−c). The affine construction gives hit probability at least K/(K+4)≥c for each input, and hence a graph of the asserted size. A larger fixed K may be used to ensure K≥1.

For full coverage use K=8, and t=⌈3 log(2n)⌉ independent affine constructions at these same n,h. A fixed column is missed by all with probability at most (1/3)^t, so some assignment covers them all. Choose one witness and its copy number for each column. Label copies by distinct elements z of a k-free set in [0,J(t)). Replace the vertical coordinate y by y+(2h−1)z. A vertical AP first forces ordinary progressions of labels and original heights by the guard, then all labels are equal. A progression would therefore lie in a single original free graph. This proves the full-coverage upper bound, with the same scaling fact to absorb rounding and constants. This bound compares the full height to a genuine inverse extremal problem and incurs only a factor J(O(log n)).

## Relation with bounded gaps

A full graph of height h gives a free integer set with one site in each column of stride 2h−1 and consecutive gaps ≤3h−2, including comparable endpoint bounds. Conversely a free subset of [0,nh) meeting every interval of h consecutive integers gives a full graph by selecting one point in each aligned h-block. These are finite connections with the bounded-gap and fixed-width selection problems studied by [Graham](https://www.math.ucsd.edu/~fan/ron/papers/06_04_vdw.pdf) and [Nathanson](https://doi.org/10.4153/CMB-1980-074-x). Formula (1) concerns partial sections and caps on each fiber. For simultaneous hits along many different steps with small gaps see [RepeatedRowWindows.md](RepeatedRowWindows.md).
