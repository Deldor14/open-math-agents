# The least height of a progression-free binary digit graph

Let m≥2 and write 0≤x<m^j in base m. Give each position an arbitrary integer-valued table and put F(x)=Σ_i f_i(d_i(x)). Write H= max F−min F. We ask how small H can be if the integer graph (x,F(x)) has no nonconstant three-term arithmetic progression. A separated encoding x↦(2H+1)x+F(x) gives a progression-free set of m^j integers, with span of order m^j(H+1). Indeed a zero defect in the encoding forces a zero defect in each coordinate.

* For m=2 the minimum height has order φ^j, φ=(1+√5)/2. This includes arbitrary signed and position-dependent bit weights.
* For every fixed radix, even with arbitrary unequal disjoint digit blocks, the minimum block width needed to achieve log(1+H)=O_m(√j) is of order √j, where width means the largest number of consecutive original digits in a block. The implicit constants can depend on the desired coefficient in O(√j).
* With overlapping tables of width w, the same height requires w≥(1/2−o(1))log_m j. The upper construction using disjoint blocks also applies here. The two bounds for overlapping tables leave a gap.

These are statements about a parametrized construction for the three-term case of Erdős 142. The unrestricted interval maximum R₃(N) is still unknown asymptotically.

## Binary carries and the golden ratio

Normalize f_i(0)=0 and let a_i=f_i(1), 0≤i<j. Then H=Σ|a_i|. A triple of bit strings has column defects e_i=d_i(x)+d_i(z)−2d_i(y). The horizontal coordinates form an AP exactly when Σ2^i e_i=0. Each e_i∈{−2,−1,0,1,2} can be realized independently by three bits, and a zero defect in a single binary column forces its three bits equal. The carries c_0=c_j=0 satisfying e_i=2c_(i+1)−c_i are unique. They are obtained from the scaled running sum of the low-order defects, whose absolute value is at most 2(2^i−1)/2^i<2; divisibility follows from the horizontal equation. Thus the internal carries are in {−1,0,1} and consecutive opposite signs are impossible. Conversely each such string gives valid defects and an actual horizontal progression. A nonzero string gives a nonconstant progression.

Put b_i=2a_(i−1)−a_i for 1≤i<j. Summation gives Σa_i e_i=Σb_i c_i. The graph is free precisely when this last sum is nonzero for every nonzero admissible carry string.

Let F_0=0,F_1=1 and F_(i+2)=F_(i+1)+F_i denote the Fibonacci numbers. Consider all binary words z of length j−1 obeying z₁≤z₂≥z₃≤z₄≥⋯. Complementing the even positions identifies them with the words with no consecutive ones. The latter are counted by F_(j+1), by splitting on their last bit. For two such words the differences at neighboring positions cannot have opposite nonzero signs, since the same fixed inequality holds in both words. Thus all the sums Σb_i z_i are distinct for a free graph. They are integers in an interval of length at most Σ|b_i|≤3H. In particular

    F_(j+1) ≤ 3H+1.

For the upper bound choose a_i=F_(i+3), giving b_i=F_i. If c_ℓ is the last nonzero carry, change all signs if necessary so that c_ℓ=1. Its predecessor, if present, is nonnegative. For ℓ≥2 all earlier negative terms combined have absolute contribution at most Σ_(i=1)^(ℓ−2) F_i=F_ℓ−1. For ℓ=1 the sum is one. Hence every admissible nonzero string has nonzero total. The height is F_(j+4)−3. This proves the first claim. The construction and the lower bound have the same exponential rate, including for unrestricted signed a_i.

The general injectivity of ternary subset sums for progression-free Hilbert cubes is discussed by [Korsky](https://arxiv.org/abs/2606.24139). A volume count from that property gives the baseline (3/2)^j in this graph geometry. Here the ordered horizontal weights are 1,2,4,…, and their allowed carries give the stronger rate on both sides.

There is also a direct counting proof of the slightly stronger lower bound F_(j+1)≤2H+1. In the ternary cube {0,1,2}^j, the joint map u↦(Σ2^i u_i,Σa_i u_i) is injective: a collision gives column differences in [−2,2] realized by a nonconstant graph AP as above. A fixed horizontal sum can have F_(j+1) representations. Indeed for 0≤s<2^j its multiplicity is the number of hyperbinary representations of s, or Stern's sequence evaluated at s+1. The maximum for 1≤s+1≤2^j is F_(j+1). Each vertical sum lies in an interval of length 2H. [Hyperbinary representation counts](https://arxiv.org/abs/1506.07824) and [row maxima for Stern's sequence](https://cs.uwaterloo.ca/journals/JIS/VOL17/Lansing/lansing2.html).

The [binary Lean file](BinaryFibonacciCarries.lean) verifies carry transitions, realization by binary columns, the local inequalities for ordered words, telescoping, the explicit Fibonacci weights and last-term dominance. The [standalone finite check](verify_digital_heights.py) also compares the exact sets of carries with those obtained from actual integer APs through eight bits, and tests 618,115 triples across the binary and general-radix constructions.

There is an exact version for finite groups. Among all finite abelian groups G supporting a bit-additive function with a free graph in ℤ×G, the least possible order is F_(j+1). Indeed the same alternating words give F_(j+1) distinct sums Σb_i z_i in G by the carry argument, since it only uses addition and subtraction. Conversely take G cyclic of order F_(j+1) and reduce the Fibonacci weights a_i above. Every nonzero admissible signed sum has absolute value between 1 and Σ_(i=1)^(j−1) F_i=F_(j+1)−1. None vanishes in G. The case j=1 uses the trivial group. [Lean certificate for the modular implication](BinaryFibonacciModulus.lean)

## A bound for arbitrary disjoint blocks

Group the j positions into consecutive disjoint blocks. Treat the resulting digits as having radices m^(w_i), with each w_i≥1. Let t be the number of blocks. Each block has an arbitrary table; the height is the sum of their oscillations. Pick an integer p≥2 dividing m. Pair off neighboring blocks in order from the bottom. Then

    2H+1 ≥ (p/(p−1))^⌊t/2⌋.                                      (1)

Here is the slope argument. In a pair whose lower radix is M, put a=M/p. Evaluate the pair height g(r) at the local integer ra for 0≤r≤p+1. All these integers are available, since the upper radix is at least two. Separability gives g(p+1)−g(p)=g(1)−g(0), a copy of the same lower-digit increment in the next upper digit. The slopes s_r=g(r+1)−g(r), 0≤r<p, thus form a cycle. Every directed slope change s_(r+1 mod p)−s_r is the height defect of a local horizontal AP of positive step a.

Choose one slope in each pair. Its total is an integer in [−H,H]. In any fiber of this sum two distinct words cannot stay or advance by one cyclic step in each coordinate. Such a change would combine the positive-step APs in its advancing pairs, and constant triples in the remaining pairs and leftover digits. Weighting the local ascissas by their positional radices gives a positive global step and the sum of height defects is zero.

For completeness take the matrix I−P of each directed cycle, with a single successor per row in P. It has rank p−1 over the rationals, a nonzero diagonal, and nonzero off-diagonal entries only at successors. On restricting the tensor product to the rows and columns of one fiber the resulting matrix is the identity. Each fiber therefore contains at most (p−1)^⌊t/2⌋ of the p^⌊t/2⌋ choices. This proves (1), including p=2. The [formal rank lemma](DirectedCycleRank.lean) explicitly factors the restricted identity through a space with that dimension.

If every block has width ≤w, then t≥j/w. Inequality (1) yields w=Ω_m(√j) whenever log(1+H)=O(√j). It also forces a power loss in the separated one-dimensional encoding for every fixed width, in contrast to the subpower loss in the [Behrend construction](https://doi.org/10.1073/pnas.32.12.331).

## A construction attaining the width threshold

Choose the common radix M=m^w and d=⌈j/w⌉. Pad the most significant block by zeros. Write x=ΣM^i u_i with 0≤u_i<M. Take q=2 if M≠2, and q=−2 if M=2. With K=2d(M−1)²+1 let

    F(x)=K Σ q^i u_i + Σ u_i² .

The oscillation is at most K(M−1)(2^d−1)+d(M−1)². If a horizontal AP has zero height defect, the quadratic defect has absolute value <K, so both the linear and the quadratic checks vanish separately. Let e_i denote its column defects. The running horizontal sums give integer carries c₀=c_d=0, e_i=M c_(i+1)−c_i, |c_i|≤1, by the same running-sum bound 2(M^i−1)/M^i<2. The linear check gives

    0=Σq^i e_i=(M−q) Σ_(i=1)^(d−1) q^(i−1)c_i .

The largest nonzero signed power of q exceeds the sum of the magnitudes of its predecessors. Thus all carries vanish and the three individual digits in each column form an ordinary AP. The second difference of the squared digits is then half the squared difference of its endpoints. Its sum vanishes only if all endpoints agree. Taking w=⌈√j⌉ proves log(1+H)=O_m(√j) with the stated block width.

## Overlapping consecutive windows

Now permit F to be a sum of tables on arbitrary intervals of at most w consecutive positions, with repeated and overlapping intervals allowed. Use t=⌊j/(2w)⌋ active regions of w+1 digits starting at 0,2w,4w,…; set all other digits to zero. A window touches at most one region since successive regions are separated by w−1 fixed digits. On the restricted product F is a sum of t functions g, one per region, and their oscillations sum to at most H. In one region use the local integers 0,1,…,p+1, p=m^w. Positions 0 and w in that region are too far apart for a single table to see both. Holding interior digits at zero thus gives the rectangle identity g(p+1)−g(p)=g(1)−g(0). Intermediate g-values need no restriction. The same cycle proof as above yields

    2H+1 ≥ (p/(p−1))^t,     p=m^w .

If w≤j/4, taking logarithms and using log(p/(p−1))≥1/p gives log(2H+1)≥j/(4w m^w). Consequently log(1+H)=O_m(√j) implies w m^w≳_m√j and hence the claimed logarithmic lower bound. Larger w already satisfies that lower bound.

## Disjoint blocks for longer progressions

The width obstruction holds for every fixed k≥3. Choose h minimal with p=m^h≥k−1 and group h consecutive blocks of the original partition into a superblock, ignoring leftovers. Pair those superblocks as in (1). The lower radix M of each pair is divisible by p. With a=M/p the same local height g is defined up to index p+k−2, since p+k−2<2p. Its consecutive slopes satisfy s_(p+i)=s_i for 0≤i≤k−3: each increment takes place inside the same copy of the lower digit, because i+1<p. Use at phase r the vector of k−2 consecutive slopes (s_r,…,s_(r+k−3)) read cyclically. Its directed change is the vector of k−2 successive height defects of the k-term local AP starting at ra. Equal total vectors on comparable words would now give a nonconstant global k-term AP. There are at most (2H+1)^(k−2) total vectors. The same rank bound gives

    (2H+1)^(k−2) ≥ (p/(p−1))^⌊t/(2h)⌋

for t original blocks. In particular reaching any target log(1+H)=O(j^α) for 0<α<1 requires maximal disjoint block width Ω_(k,m)(j^(1−α)). At the Behrend scale α=1/2, the three-term-safe construction above gives the matching upper bound for every k. The longer-progression obstruction is a written proof.
