"""Decode a promised valid binary folded sketch. Polynomials are bitsets over F_2."""
from collections import Counter
from verify_binary_tails import invariant


def multiply(a, b, limit):
    mask = (1 << (1+limit))-1
    value = 0
    while b:
        bit = b & -b
        value ^= a << (bit.bit_length()-1)
        b ^= bit
    return value & mask


def substitute(a, j, limit):
    value = 0
    for i in range(limit//j+1):
        value |= ((a >> i) & 1) << (i*j)
    return value


def divide_unit(a, b, limit):
    if not b & 1:
        raise ValueError("denominator must have constant coefficient one")
    q = 0
    for i in range(limit+1):
        if (a >> i) & 1:
            q |= 1 << i
            a ^= b << i
    return q


def folded_bit(p, q, weights, depth):
    counts = Counter(weights)
    def oriented(left, right):
        h = 1
        for c, multiplicity in counts.items():
            factor = substitute(left if c > 0 else right, abs(c), depth)
            while multiplicity:
                if multiplicity & 1:
                    h = multiply(h, factor, depth)
                factor = substitute(factor, 2, depth)
                multiplicity //= 2
        return h
    return ((oriented(p,q) ^ oriented(q,p)) >> depth) & 1


def linear_root(trace, norm, variable_count, row_count):
    """Solve X² + trace X = norm through row_count coefficients by binary elimination."""
    pivots = {}
    for j in range(row_count):
        row = 0
        for i in range(min(variable_count,j+1)):
            coeff = (2*i == j) ^ ((trace >> (j-i)) & 1)
            row |= coeff << i
        rhs = (norm >> j) & 1
        while row:
            i = row.bit_length()-1
            if i not in pivots:
                pivots[i] = row,rhs
                break
            other, val = pivots[i]
            row ^= other
            rhs ^= val
        else:
            if rhs:
                raise ValueError("inconsistent trace and distances")
    answer = 0
    for i,(row,rhs) in sorted(pivots.items()):
        answer |= (rhs ^ (bin(row & answer).count("1") % 2)) << i
    return answer


def decode(diameter, distances, weights, sampled):
    """distances[i] is pair parity at lag i; distances[0] is cardinality parity.
    sampled gives bits at depths J₂,2J₂,... through the sharp cutoff.
    Return one normalized host up to reflection, on valid inputs.
    """
    ell = diameter
    if ell < 0 or not weights or 0 in weights or sum(weights):
        raise ValueError("invalid diameter or coefficient list")
    j2 = invariant(weights)
    if j2 is None:
        raise ValueError("this coefficient list supplies no additional binary information")
    cutoff = max(0,(ell-2)//2)
    if len(distances) != ell+1 or len(sampled) != cutoff:
        raise ValueError("incorrect sketch length")
    if any(x not in (0,1) for x in (*distances,*sampled)):
        raise ValueError("expected bits")
    norm = sum(distances[abs(i-ell)] << i for i in range(2*ell+1))
    trace = 0
    for r,observed in enumerate(sampled,1):
        trial = linear_root(trace,norm,r,r)
        depth = j2*r
        partner = divide_unit(norm,trial,depth)
        trial_sum = ((trial ^ partner) >> r) & 1
        next_bit = trial_sum ^ observed ^ folded_bit(trial,partner,weights,depth)
        trace |= next_bit << r
    if ell % 2:
        middle = ell//2
        value = distances[0] ^ (bin(trace).count("1")%2)
        trace |= value << middle
    for i in range((ell+1)//2):
        trace |= ((trace >> i) & 1) << (ell-i)
    root = linear_root(trace,norm,ell+1,2*ell+1)
    return tuple(i for i in range(ell+1) if root>>i & 1)
