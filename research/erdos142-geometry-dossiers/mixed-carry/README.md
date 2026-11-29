# Saturation of the mixed angular sums of the 89-dimensional block

Deldor14, 28 November 2026. Let $A\subset\mathbb T^{88}$ be the 22-copy angular set specified in the included two-cost manuscript, and $U=\{u:\alpha-2u\in A\}$ its upper angular section. For every angular target $t$,
$$
 |\{a\in A:t-a\in U\}| \ \ge\
 \delta=\left(\frac{297}{16\cdot96\cdot32^3}\right)^{22} >0 .
$$
In particular $A+U=\mathbb T^{88}$. This concerns the actual full-dimensional sections. The proof uses a smaller union of boxes to certify the bound.

## Full-dimensional core

Partition one four-dimensional angular copy into open boxes on $G_0=\mathbb Z/96\times(\mathbb Z/32)^3$. Keep boxes contained up to the discarded internal grid boundaries in the original four-dimensional seed and having one-block bucket at most 341. This defines the certified inner mask in core.py. In the lower outer bands of the seed, a coarse angular box must be entirely inside the permitted prefix and consist solely of occupied 3D voxels. In the upper bands, coarsen.cpp records which groups of $4\times8\times8$ doubled-grid voxels are fully occupied, then core.py intersects aligned groups of eight and tiles the physical doubling preimage. For each coarse projected rectangle the score grid is either aligned with, or coarser than, its edges. The maximum corner score bounds the whole rectangle. Comparing integer numerators with $341/1024$ also bounds every subrectangle's rounded bucket. The resulting index set $I$ contains 118,982 of the 3,145,728 index tuples. After omitting inherited grid lines denote the union by $S$. Then $S^{22}\subset A$, as $22\cdot341<22\cdot1024/3$.

For every index $j\in G_0$, let $r(j)=|\{a\in I:2a-j\in I\}|$, where $2a$ is a doubled single point. The exact minimum is 297, attained at $(85,23,26,30)$, and the maximum is 15,314. The sum of all counts is $118982^2$. The integer verifier convolves the multiplicity of the doubled points with the indicator of $-I$. Arithmetic takes place modulo 998244353; a wrapped coefficient cannot exceed 118,982 because each source point determines the other. The three length-32 axes are cyclic, and the length-96 axis uses zero-padding to 256 and explicit folding modulo 96. Each 1D transform uses the corresponding power-of-two root of unity in this prime field. A further verifier searches for a witness separately at each of the 3,145,728 indices and counts the representations at the stated minimizer directly.

For a continuous target in the box $j+[0,1]^4$ in grid units, write its coordinates as $j_i+r_i$. Given indices $2a-b=j$, use a source point $a_i+x_i$ with $r_i/2<x_i<(r_i+1)/2$. Its doubled value minus the target is in the interior of the corresponding $b$ bin. Each such source contributes normalized Haar volume $1/(16|G_0|)$, including when a target coordinate lies on a grid boundary. These source pieces are disjoint across different $a$. The discarded internal grid boundaries and their preimages have measure zero. Therefore every continuous target has at least $297/(16|G_0|)$ in one-copy representing source mass. Taking 22 products gives the bound for $2A-A$. To obtain the displayed formula use target $2t-\alpha$ there: $2a-b=2t-\alpha$ means $\alpha-2(t-a)=b\in A$.

## Consequence for the terminal support

Keep the original lower and upper sections on $(0,1/2)$ and $(1/2,3/4)$. A proposed center with primary coordinate $v\in(3/4,1)$ can use a lower endpoint $s$ and upper endpoint $2v-1-s$. The interval of admissible $s$ has length
$$
 L(v)=\min(2v-3/2,\ 1/4).
$$
Its angular target $2q$ has mixed representations of mass at least $\delta$ for every center angle $q$. Thus every such new point admits an upward primary carry. In the natural lower-endpoint parametrization those witnesses have mass at least $L(v)\delta$. The same bound holds if the two original sections are translated separately as a function of their primary coordinate, since it is uniform in the angular target.

More generally, if a deletion of total Haar volume $D$ from the original two bands allows even one such center under pointwise carry exclusion, then $D\ge L(v)\delta$. Indeed the lower-deleted and upper-deleted witnesses, counted by their respective endpoint coordinates, together have measure at most $D$: the endpoint reflection is Haar preserving and the two primary bands are disjoint. For exclusion almost everywhere, apply the same bound at almost every added center by Fubini. This obstruction is specific to the original 89D carrier and to exclusion of the upward carry. It supplies no general upper bound on the interval extremum.

## Reproduction

After rebuilding seed.bin in the adjacent four-clip directory, run the following with Python 3, NumPy and a C++17 compiler.

~~~sh
c++ -O3 -std=c++17 coarsen.cpp -o coarsen
./coarsen ../four-clip/seed.bin ../four-clip/translations.tsv upper.bin > counts.txt
cmp counts.txt ../four-clip/counts.txt
python3 core.py ../four-clip
c++ -O3 -std=c++17 coverage.cpp -o coverage
./coverage core-32.bin
c++ -O3 -std=c++17 witness.cpp -o witness
./witness core-32.bin
~~~
