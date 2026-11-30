# Recovering a finite set modulo three without knowing its size

Let A be a nonempty finite integer set, translated to have endpoints 0 and L, and put m=floor(L/2). Each positive distance is measured by its number of unordered pairs modulo 3. Additionally, at depth j measure the number of ordered triples in A³ with |x+y−2z|=2L−j, modulo 3. Triple entries may repeat.

**Theorem.** All positive distance counts and the depths 1 through m determine A up to reflection. No size measurement is required. The previous [known-size bound](MidpointResiduePrecision.md) uses one fewer depth for L≥2. Dropping that last depth while withholding the size can fail.

**Proof.** Diameters zero and one are immediate. For L≥2 let P and U be two candidate indicator polynomials and Q,V their reversals about degree L. Work in the truncated power series ring over the field of three elements, modulo z^(m+1). The positive distance counts give PQ=UV there because degree j records distance L−j for 0≤j≤m<L. All four series have constant one.

Write Φ(X)=X(z)²/X(z²). This multiplicative map on units is well-defined under truncation. Put T=Φ(P), S=Φ(Q), I=Φ(U), K=Φ(V). Then TS=IK. The folded polynomial for P is (PQ)(z²)(T+S). Its coefficient at j≤m counts the specified depth, since the two opposite signed labels are distinct. Its constant coefficient is always two. The supplied depths and common norm therefore give T+S=I+K. The trace identity yields (T−I)(T−K)=0.

For units X,Y with constant one, if X−Y first differs at degree a≤m, then Φ(X)−Φ(Y) first differs at that same degree. Indeed Φ(X/Y) has first nonconstant coefficient twice that of X/Y, nonzero modulo three. If X=Y in the truncated ring, their images also agree. Products vanish in this ring precisely when the sum of orders exceeds m, counting a zero factor as infinite order. Consequently (P−U)(P−V)=0. Using PQ=UV and cancelling the unit P yields P+Q=U+V through degree m.

Both radial polynomials are reciprocal of degree L, so they agree at every degree modulo three. Their integer coefficients belong to {0,1,2}, hence they agree over the integers. Summing shows |A| is the same for both candidates. The known-size theorem now applies using the given positive distances and the depths through m−1. This proves reconstruction.

**Why the extra measurement matters.** At diameter 15 take
A={0,1,2,5,6,8,11,12,14,15} and B={0,1,2,6,10,11,12,14,15}.
They have different sizes but identical counts modulo three at every positive distance. At depths 0 through 6 both give (2,1,0,2,1,1,0). At depth 7 the residues are 1 and 0 respectively. The [Lean certificate](SizeFreeMidpoint.lean) checks the finite collision and its separation by direct reduction, using only propext. The general upper bound above is a written proof. This sharp example concerns the universal measurement rule, without claiming necessity at each diameter. The reconstruction theorem does not determine the asymptotic growth of r₃.
