# A four-dimensional reflected construction for the interval Roth extremum

Deldor14, 28 November 2026. For the problem Erdos142.erdos_142.variants.three, let $r_3(N)$ denote the maximum size of a subset of $\{1,\dots,N\}$ containing no nonconstant three-term arithmetic progression. With natural logarithms let
$$
 \rho_4=\frac{39077569}{402653184},\qquad
 C_4=\sqrt{2\log(1/\rho_4)}=2.1598736010769\ldots.
$$
There is an absolute $c>0$ such that for every sufficiently large $N$,
$$
 r_3(N)\ \ge\ c N(\log N)^{1/4}\exp(-C_4\sqrt{\log N}).
$$
The three-dimensional reflected construction gives $C_3=2.1606410900860\ldots$ with $\rho_3=279703817/1610612736$. The strict improvement follows from the integer comparison $\rho_4^3>\rho_3^4$. This manuscript gives an existence lower bound. The true asymptotic formula remains open.

The underlying method comes from [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290), the signed planar polygon from Deldor14 and CubeJerry, and the coupled three-dimensional torus block from [eilamc14](https://github.com/eilamc14/open-math-agents/blob/343eca4a28a4cbb25130e1425ea17bb8cedb755f/research/erdos142/ThreeDimensionalBlock.md). We use the [frozen angular table and carry certificate](https://github.com/Deldor14/open-math-agents/tree/0cf530708f4e0e6ec6c7e9b1e7cf877afe5c4c5f/research/erdos142-growing-clips) and the scalar transform in [the nested midpoint proof](https://github.com/Deldor14/open-math-agents/tree/b16cb7e9d6e770af5afac61243ec0bd300f5e0c1/research/erdos142-nested-clip-energy). The latter builds on perspective energies of eilamc14, the plateau refinement of zeemy23 and the coordinating Deldor14 chat's suggestion of tent weights. The reflected-section idea was used in the immediately preceding Deldor14 three-dimensional manuscript.

## Integer construction

All angular coordinates are in $\mathbb R/\mathbb Z$. A voxel indexed by an integer triple has open unit bins in grid units. Omission of the finitely many chart and grid boundaries used below has measure zero. This also permits subdivision or merging of adjacent bins for the purpose of computing volumes. All forbidden-sum tests below use entire open intervals, including sums crossing a pixel edge.

1. Construct $P$ on the $256^2$ angular grid from the final lower angular section of the frozen $2048\times96$ table. Keep a coarse square only if its $8\times8$ fine squares all belong to the section. In each of 32 lower bands of a new primary coordinate $z$, keep $P$ in the first $c_i$ columns, where
$$
 c_i=\min\left(\left\lfloor37n/40\right\rfloor,
       \left\lfloor n(9/20+11i/(20\cdot31))\right\rfloor\right),\qquad n=256 .
$$
The $i$th band is $i<64z<i+1$. In upper band $h<128(z-1/2)<h+1$ subtract from the doubled angular grid every square meeting an angular sum of lower sections with $i+j\le h$. In the remainder compare two candidates. The first uses a cyclic half-window per angular column and then a half-window of columns, maximizing the respective counts and taking the smallest starting index in each tie. The second intersects the remainder with $(25/32,31/64)-P$. For each candidate keep the physical angular pixels whose four doubled subpixels all qualify. Select the candidate with the larger physical count, using the window in a tie. Together with the lower bands this gives a binary array $B$ of size $128\times256\times256$, in the coordinate order $(z,s,t)$. It has 1,418,492 occupied voxels. The first 16 upper bands select the reflection and the last 16 select the windows.

2. Add an outer coordinate $w$ with $k=24$ lower and 24 upper bands. In $i<2kw<i+1$ keep the voxels of $B$ in the first
$$
 d_i=\left\lfloor128\left(\frac{300}{1000}+
                       \frac{560i}{1000\cdot23}\right)\right\rfloor
$$
$z$-slices. Write $B_i$ for this nested prefix. For $h<4k(w-1/2)<h+1$, write $q=(2z,2s,2t)$ on the torus. Exclude every open output voxel whose interior meets any $B_i+B_j$ with $i+j\le h$. Among the others, keep a voxel of index $u$ exactly when the seed voxel $J_h-u$ is occupied, componentwise modulo $(128,256,256)$. The 24 triples $J_h$ are in translations.tsv. The physical affine chart is $b=\alpha_h-q$ where $\alpha_h=(J_h+\mathbf 1)/(128,256,256)$ componentwise. The extra grid unit converts reflection of indices into reflection of open voxels. Take the full preimage in physical coordinates.

The lower count over outer bands is 26,251,602 and the upper count is 25,651,934. Doubling preserves Haar measure in each coordinate. The volume is
$$
 \frac{2\cdot26251602+25651934}{4\cdot24\cdot128\cdot256^2}=\rho_4.
$$
The replay counts directly from the seed and translations. In each of the first two angular coordinates, a sum of open unit bins can meet the output bins of indices $a+b,a+b+1$ modulo the respective grid size. In the last coordinate the sum of open runs $(l,r),(l',r')$ projects to $(l+l',r+r')$ modulo $256$. The replay marks this interval at the sum of the birth indices and sweeps the bands. Distinct intervals are unioned before any counting. Sorting the first pair of indices only removes an exchange of the two endpoints. An FFT search suggested the translations; the verification and volume use integers.

## Carries and height

At either outer construction stage an upward primary carry means $x_X+x_Z=2x_Y-1$ in real chart coordinates. Since $x_Y<3/4$, both endpoints have primary coordinate below $1/2$. In lower band units the endpoint sum is below $h+1$, so the integer band indices satisfy $i+j\le h$. The doubled angular coordinates of the center would belong to an excluded sum. This proves the upward carry impossible at both stages. In one reflected upper band the affine map to the seed preserves torus midpoints. Thus it inherits the seed's internal primary exclusion in its own coordinates. In one window band the primary half-window excludes an upward primary jump in its unwrapped chart, and the angular half-window does the same within its column. For the signed seed use the included lower-table checker. Its folded angular sign test applies inside the fine column containing the center when the three primary coordinates lie in that column. All sections are subsets of the corresponding charts.

Write $\|x\|$ for circle distance to zero, and $\Delta F=F(X)+F(Z)-2F(Y)$. Use the scalar operation $T(x,g)=x^2+\frac15w_x^2((2-g)^{-1}-1)$ for $0\le g\le1$, where $w_x$ is the distance to the nearest boundary of the chosen primary cell. The scalar lemma (1) of the linked nested midpoint proof gives, for a cost $D\in[0,1]$,
$$
 \Delta T\ \ge\ (x_X-x_Z)^2/4+w_x(Y)^2D/20.
$$
It requires $\Delta g\ge D$ only on an ordinary midpoint in the same primary cell. Crossing to another cell, and a downward carry, are covered by the scalar lemma. It also gives $0\le T(x,g)\le x^2$.

For the three-coordinate seed use $G=T(z,T(x,Q/3))$. In a lower band $x=s$, in the upper window chart $x$ is $2s$ translated into the selected primary half-window starting at zero, and in a reflected band $x=\{25/32-2s\}$. Use the fine $1/2048$ grid for $x$; it refines the angular window partition. The lower single sheet uses its ordinary angular square, the folded pair uses $(e+1)^2$ with $e=2t-\operatorname{sign}(t)/2$ in those seed coordinates, and the window uses its angular square in the unwrapped half-window. In a reflected chart the angular argument is instead $\{31/64-2t\}$ represented in the signed chart. All these $Q$ lie in $[0,9/4]$. On ordinary internal midpoints in one cell, the signed polygon and half-window estimates give $\Delta Q\ge \|4(t_X-t_Z)\|^2/32$. Indeed the original bound is at least $\|2(t_X-t_Z)\|^2/8$ on the direct charts, and the reflection inserts a further doubling in the angular coordinate. The circle triangle inequality converts the direct charts to the common frequency $4$. With $u$ the distance to the current $z$-band edge and $v$ the distance to the $x$-cell edge, two applications of the scalar lemma give
$$
 \Delta G\ \ge\
 \|\delta z\|^2/4 +u^2\|2\delta s\|^2/320+
 u^2v^2\|4\delta t\|^2/38400 .
$$
Here and below $\delta$ denotes endpoint difference, and the distances are evaluated at the center. In particular $G$ lies in $[0,1]$.

In the four-dimensional construction let $b=(z,s,t)$ on a lower band and $b=\alpha_h-(2z,2s,2t)$ on an upper one. Set $F=T(w,G(b))$. In every outer band the seed estimate holds in its own $b$ coordinates. The reflected charts therefore control the common frequencies $(2,4,8)$ directly. On lower charts the squared triangle inequality loses at most a factor four on each of the three terms. Denote the outer distance by $r$, and take $u,v$ in the chart of $b(Y)$. A final application of the scalar lemma yields for every retained progression
$$
 \Delta F\ \ge\
 \|\delta w\|^2/4+
 r^2\|2\delta z\|^2/320+
 r^2u^2\|4\delta s\|^2/25600+
 r^2u^2v^2\|8\delta t\|^2/3072000 .
$$
The cost fed into the last application is at most one because each circle norm and each tent is at most $1/2$. The resulting diagonal quadratic form is positive away from the finitely many omitted boundaries. The logarithm of the reciprocal square root of its determinant has finite expectation on the normalized block. Indeed it differs by a constant from $-3\log r-2\log u-\log v$. Each distance is determined in one of finitely many charts by a translated, possibly reflected integer multiple of a single Haar coordinate and a finite interval partition. Its absolute logarithm is integrable even over the whole chart. Restriction to the positive-volume block preserves integrability. No uniform positive lower bound on the tents is needed.

## Shell and alteration

Let $a=\log(1/\rho_4)$ and choose $m_0$ nearest to $\sqrt{\log N/(2a)}$. Use $m_0$ independent copies of the block. Write $M(Y)$ for the preceding one-block diagonal matrix. For a fixed $L$ greater than the mean of $\log(\det M)^{-1/2}$, the law of large numbers shows that a proportion $1-o(1)$ of centers has product determinant factor at most $\exp(m_0L)$. The bounded height also puts at least three quarters of the product distribution in an interval of length $O(\sqrt{m_0})$ by Chebyshev. Partition that interval into intervals of width at most
$$
 W=b\,m_0\,N^{-1/(2m_0)}
$$
for a fixed sufficiently small $b>0$. Some interval supports a measurable set $E$ of those typical centers of mass $\gg\rho_4^{m_0}W/\sqrt{m_0}$.

Fix $Y\in E$. For endpoints in the same shell the total defect is at most $2W$. The common difference vector is a Haar image of the torus step under the diagonal integer map with entries $(2,4,8,16)$ per block. The representatives nearest zero lie in the ellipsoid of squared radius $2W$ and product metric $M$. The ball volume bound $(2\pi e/d)^{d/2}$ in dimension $d=4m_0$ gives a step measure at most
$$
 (\pi e W/m_0)^{2m_0}\exp(m_0L)
   =N^{-1}[(\pi e b)^2\exp L]^{m_0}=o(N^{-1})
$$
when $b$ is chosen so the bracket is strictly below one. Under an independent uniform translate and direction for the indices $1,\ldots,N$, each indexed middle is Haar independent of the direction. Multiplication by any nonzero index step also preserves Haar measure. The expected number of shell hits is $N|E|$ and the expected number of increasing indexed progressions is $o(N|E|)$. Deleting one hit per surviving progression gives an AP-free set of size $\gg N|E|$. Finally $am_0+\log N/(2m_0)=C_4\sqrt{\log N}+o(1)$ and $\sqrt{m_0}\asymp(\log N)^{1/4}$. This proves the stated bound without an explicit multiplicative constant.

## Reproduction

Run in this directory with Python 3, NumPy and a C++17 compiler. The polygon checker and table are verbatim copies from the growing-clip source. The seed reconstruction requires no floating transforms. It should print SHA-256 9ed526c7529dc4b125f5e85e4979878be4582eb0ead759dfe8f2e2d53b89cf4e.

~~~sh
c++ -O3 -std=c++17 check_polygon.cpp -o check_polygon
./check_polygon lower.tsv
python3 seed.py lower.tsv seed.bin
c++ -O3 -std=c++17 replay.cpp -o replay
./replay seed.bin translations.tsv > reproduced.txt
cmp counts.txt reproduced.txt
~~~

FourClip.lean checks the count identities, the strict volume threshold, norm doubling, the nested coefficients and the birth-index inequality. The geometric construction, shell argument and deduction of the interval lower bound are written proofs. NestedEnergy.lean and ReflectedClip.lean are included for the earlier scalar and reflection checks. Use Lean 4.33.1 and its corresponding Mathlib with lake env lean on each file.
