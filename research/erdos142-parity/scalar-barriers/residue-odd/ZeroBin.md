# The exact zero-defect gap on the modulus-five family

Let Z(S) count all ordered triples with x+y=2z in the host, including x=y=z. For the larger and smaller hosts P_n,U_n of OddShell.md the exact difference is

    Z(P_n) − Z(U_n) = 229 + 226n − 18(n mod 2).

Thus the hosts agree on the extra zero-defect measurement modulo five exactly for n≡6 or 9 modulo 10, while they still disagree at the last outer folded depth. On these two infinite progressions the actual numbers of increasing nonconstant three-term progressions differ by (Z(P_n)−Z(U_n)−1)/2, growing linearly in the diameter. For instance at diameter 2457 the hosts have sizes 1191 and 1190 and ordered zero counts 348435 and 346850. Both counts are divisible by five.

**Quasipolynomial bound.** Write h=174, y=z^h, L₀=369. Each site's indicator polynomial for this construction, and its reverse, has the form

    A + X(1−yⁿ)/(1−y) + yⁿ B + yⁿ Y(1−yⁿ)/(1−y) + y²ⁿ C.

Here A,B,C partition the seed at the two cut positions 11 and 359, retaining the original exponents. X is the inserted low block beginning at 11, and Y is the mirrored high block beginning at 359 before the shift of the central segment. This follows by following one full loop: the stored history and previous low bit recur, so its high letters and both hosts' letters recur also. The upper insertion is the reverse of the high letters. In particular multiplying by 1−y gives a polynomial in yⁿ of degree at most two with coefficients in ℤ[z] of z-degree at most 369+174=543. Family.py gives the site arrays directly.

For an indicator P and its length-L reverse Q the coefficient in degree 2L of P²Q(z²) is Z(P). Clearing the denominators gives (1−y)²(1−y²). The numerator is a polynomial in yⁿ of degree at most eight, whose individual coefficients have z-degree at most 2172. A monomial z^e y^(jn) in the numerator contributes the coefficient of index

    t=(738−e)/174 + (4−j)n

in 1/((1−y)²(1−y²)). It contributes zero identically if the first term is not integral, and otherwise that term lies in [−8,4]. The inverse denominator coefficient is zero for t<0. At t=2r≥0 it is (r+1)², and at t=2r+1≥0 it is (r+1)(r+2), by summing the coefficients of (1−y)^(-2) in one parity class. For n≥9 the sign regime is fixed on each monomial. Therefore Z is a polynomial of degree at most two on each parity class in n≥9, for each host separately. CentralCounts.py counts the actual triples using reflected bitsets. The six values at n=9,...,14 determine the two polynomials for the difference and give the displayed affine formula on each parity. Direct calculation covers n=0,...,8. The direct quadratic-time counter in Family.py independently agrees through n=10. Substitution modulo five gives exactly the two residue classes claimed. The polynomial argument is a written proof.
