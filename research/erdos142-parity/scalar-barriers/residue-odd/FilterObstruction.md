# A first-difference obstruction independent of diameter

Use the notation of OddShell.md for any ambiguous odd pair at M≥5. Put T=(1+z)P−z^(m+1) and E=T−fg. All coefficients of E are multiples of M. By the integer norm identity, z^m E is precisely the difference of the pair norms minus the central size difference. Hence E is reciprocal with middle coefficient zero, and is nonzero (its value at 1 is twice the smaller cardinality). Its first nonzero degree j is at most m.

For any integer polynomial K with K(0)=1, (KE)_j is that same nonzero multiple of M. The central monomial in T cannot yet contribute. For a signed polynomial V put H(V)=max(sum of positive coefficients, sum of absolute values of negative coefficients). Bounding the product with the binary P and the signed ternary f gives

    M ≤ ‖K g‖₁ + H((1+z)K).

In particular M≤‖(1−z)g‖₁+1. The bound also holds with f and g interchanged. A useful refinement exploits the binary complement instead of treating P and f independently. Put U*=P−z^b g and U=P−z^a f. One has, through degree m,

    T−fg = U + zP − (g−z^a)f
         = P + zU − (g−z^(a+1))f.

Taking K=1−z bounds the contribution from the two binary terms by two (each is a first difference of a binary sequence). Therefore

    M ≤ 2 + min(‖(1−z)(g−z^a)‖₁, ‖(1−z)(g−z^(a+1))‖₁).

For the whole family of factors consisting of an initial +1 run, one of the two central monomials, and a terminal −1 run reflected from the first, the residual variation is at most four. Thus no such factor can produce an ambiguous pair modulo 7 or higher, at *any* diameter or run length. This includes the successful g for modulus five. A search at modulus six on these factors must reach the equality case of the estimate. This obstruction does not rule out factors with additional changes of sign.
