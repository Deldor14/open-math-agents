"""A rational upper bound for inf_mu E[1/|X+Z-2Y|] on [0,1].

Run with Python 3. All interval endpoints and every check are rational.
X,Y,Z are independent with the displayed two-stage Cantor law. With fair
bits, write X_B=(B-1) bit/B + X'_B/B, and X=(A-1) bit/A + X'_B/A.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

B = F(378, 125)
A = F(379, 125)
ORDER = 480
SCALE = 10**36


def moment_bounds(base, n):
    """Bound M_k = E H^(2k), H=(X_B+Z_B-2Y_B)/(B-1), in units 1/SCALE.

    In law B*H = J+H', independently, with J the one-digit defect.
    J has weights (1,2,2,2,1)/8 on (-2,-1,0,1,2), hence is symmetric.
    Four times its 2i-th moment is 2+4^i when i>0. Only even terms
    survive the binomial expansion. All terms in the recurrence are positive.
    """
    lo = [SCALE]
    hi = [SCALE]
    powers = [4**i for i in range(n+1)]
    for k in range(1, n+1):
        factor = base.denominator**(2*k)
        den = 4*(base.numerator**(2*k)-factor)
        low_sum = high_sum = 0
        # Update binom(2k,2j) exactly along the row.
        choose = 1
        for j in range(k):
            weight = choose*(2+powers[k-j])
            low_sum += weight*lo[j]
            high_sum += weight*hi[j]
            choose = choose*(2*k-2*j)*(2*k-2*j-1)//((2*j+1)*(2*j+2))
        lo.append((factor*low_sum)//den)
        hi.append(-((-factor*high_sum)//den))
    return lo, hi


def positive_defect(moments, split, digit):
    """Bounds E[1 / (digit + g H)] for g=(B-1)/(split-1), digit>0.

    Symmetry gives a series in the even powers of g*H/digit. The tail
    after order n is at most its last term times rad^2/(1-rad^2),
    since |H| <= 2/(B-1). Horner evaluation uses exact fractions.
    """
    lo, hi = moments
    rho = ((B-1)/((split-1)*digit))**2
    rad2 = (F(2)/((split-1)*digit))**2
    assert 0 < rad2 < 1
    low, high = F(lo[-1]), F(hi[-1])/(1-rad2)
    for i in range(len(lo)-2, -1, -1):
        low = lo[i]+rho*low
        high = hi[i]+rho*high
    return low/(SCALE*digit), high/(SCALE*digit)


def new_digit(moments, split):
    one = positive_defect(moments, split, 1)
    two = positive_defect(moments, split, 2)
    return [split/(split-1)*(a/2+b/4) for a,b in zip(one,two)]


def four_copies(moments, cantor):
    """Take (c+X_B)/(1+max c) with the following atom probabilities.

    The normalized defect is (c_i+c_k-2c_j+Delta_B)/(1+max c).
    For a nonzero shift t, |t|>2 and symmetry gives the same positive
    series as above, with divisor |t| and scale (B-1)H = Delta_B.
    """
    g, h = F(81,40), F(246,40)
    atoms = [(0,F(15,58)),(g,F(14,58)),(h,F(14,58)),(g+h,F(15,58))]
    assert sum(p for _,p in atoms)==1
    weights = defaultdict(F)
    for ((x,p),(y,q),(z,r)) in product(atoms,repeat=3):
        t = abs(x+z-2*y)
        assert (x==y==z) if t==0 else t>2
        weights[t] += p*q*r
    total = [F(0),F(0)]
    for t, mass in weights.items():
        values = cantor if t==0 else positive_defect(moments,2,t)
        for side in range(2):
            total[side] += (1+g+h)*mass*values[side]
    return total


def decimal_bounds(pair, digits):
    lo, hi = pair
    factor = 10**digits
    def text(x):
        return f"{x//factor}.{x%factor:0{digits}d}"
    return text(int(lo*factor)), text(-((-hi*factor)//1))


def main():
    # On each equal digit, of probability 1/4, the reciprocal is multiplied
    # by B. Summing over the first unequal digit gives the factor 1/(1-B/4).
    assert 3 < B < 4 and A > 3
    moments = moment_bounds(B, ORDER)
    cantor = [v/(1-B/4) for v in new_digit(moments,B)]
    mixture = [A*v/4+w for v,w in zip(cantor,new_digit(moments,A))]
    print("homogeneous law, B =", B, decimal_bounds(cantor,9))
    print("finite mixture, A =", A, decimal_bounds(mixture,9))
    four = four_copies(moments,cantor)
    print("four copies, weights (15,14,14,15)/58", decimal_bounds(four,9))
    assert mixture[1] < F(51297,10000)
    assert F(5120767317,10**9) <= four[0] <= four[1] < F(5120767322,10**9)


if __name__ == "__main__":
    main()
