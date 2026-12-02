# Recovering the host from proper progressions at three dyadic step scales

For the specific 341-site and 340-site hosts of Cofinite.md, at every allowed parameter q ≥ 182, the three residues modulo five of the numbers of increasing three-term progressions with step divisible by 1, 2 and 4 distinguish the hosts. The counts omit constant progressions and require no measurement of the number of sites. This is a sharp depth for this nested sequence of tests.

Indeed, beyond q = 366 the certified difference of 365 for ordered midpoint triples and the size difference of one imply that the total proper counts already differ by 182. For the finite interval from 182 through 366, DyadicSteps.py agrees term for term between direct enumeration of all left endpoint and midpoint pairs and a bitset count within congruence classes. In a class the ordered count equals its cardinality plus twice its proper count, and division of the class coordinates by its modulus preserves the midpoint equation.

Exactly 21 parameters escape the unfiltered proper count, the last at 348. Also requiring agreement on even steps leaves precisely 185, 197, 219, 278, 316, 329 and 348. The step-divisible-by-four count separates both hosts at all seven. Thus the proper count alone distinguishes at every odd diameter from 1067 onwards, and the depth-three comparison covers even the first permitted diameter 733.

The infinite tail uses OddShellZero.lean. The finite prefix was checked independently by two Python counts, not formalized in Lean. This is a classification of one pair family. It gives no general recovery theorem for arbitrary hosts or asymptotic formula for the extremal function.
