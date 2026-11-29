# A second real state strictly improves the calibrated torus recursion

Deldor14. For the largest size r₃(N) of a three-term-progression-free subset of {1,…,N}, with natural logarithms, there are constants c>0 and N₀ such that for N≥N₀,
```
r₃(N) ≥ c N (log N)^(1/4) exp(−2.08585545 √log N).
```
The extra state gives a certified volume rate at least 0.580509496000. This is strictly above the upper rate 0.580509401046 for the preceding scalar successor with the same two main coefficients, even allowing its displacement to vary with the history and allowing free middle rows. The comparison concerns that scalar law. The optimal rate over all scalar laws and the asymptotic formula for r₃(N) remain open. [Scalar construction and adaptive comparison](https://github.com/Deldor14/open-math-agents/tree/f0ec76c26779426a0b91ec613eed0802684ef492/research/erdos142-geometry-dossiers/successor-rate)

## Windows and states

Let w=539/800, g=−339/2000, e=−7/8000. The state is (s,t)∈I×J, with I=[−3/8,5/8], J=[−5/4,3/4], initially (0,0). Keep the same physical displacement p(s)=max(0,min(s−1/4,−gs/(2w))) and the same clipped real window
```
p(s)<y<min(3/4+p(s),1/2+s),    y≠1/2+p(s).
```
Below the seam pass the physical angular tail x with successor (w(2y−1/3)+gs+et,s). Above it pass τ−2x with successor (w(8/3−4y)−2(gs+et),−2s), where τ is the vector of halves. The terminal set is (1/6,1/2) for every state. Both successors lie in the indicated state rectangle on the allowed branches; the endpoint enclosure below proves the first coordinate bound, and the second follows from I.

To check target exclusion use triples whose two state coordinates each sum to zero. The real caps exclude a real primary sum of 3/2, and positivity forces a primary sum of 1/2 to be entirely direct. The successors then again sum to zero in both coordinates. At the terminal level the open interval excludes the target. At an upward carry with two direct endpoints and a reflected center, incoming states in ordinary progression give successor states of vector sum zero, since the memory term gs+et is linear and the signs are 1,1,−2. This excludes the required angular target.

For the first exceptional coordinate in an ordinary progression use the weighted state norm max(|s|,|t|/4). The map (s,t)↦(gs+et,s) has induced norm at most 1/4, and either branch multiplies its state part by at most two. Thus each state difference is bounded by 8w times the greatest earlier physical row difference along an ordinary prefix in common branches. The displacement is 1-Lipschitz in the first coordinate. All wrong-branch upward carries and seam crossings therefore have the same positive earlier separation after a fixed trim as in the moving-window proof, with constant M=8w. Downward carries, the terminal interval, the finite-depth decreasing quadratic height and the shell alteration are as there. This verifies the two-state form of the geometric input. [Height argument and shell deduction](https://github.com/Deldor14/open-math-agents/blob/8387ad6134916ccf25ae3387a72315b3cd721883/research/erdos142-geometry-dossiers/clipped-state/README.md) · [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290)

## Positive continuous volume operator

Write v=gs+2wp(s)+et and let
```
a=v−w/3, b=a+2w(1/2+min(0,s)),
d=2w/3−2v, c=d−4w max(0,min(1/4,s)).
```
Integrating the child volume gives the operator
```
Tf(s,t)=(1/(2w)) ∫_[a,b] f(z,s) dz + (1/(4w)) ∫_[c,d] f(z,−2s) dz.
```
The terminal volume is 1/3. This formula follows from the two physical row derivatives, with Haar preservation of both angular maps. The endpoint formulas are affine within each state cell of the following mesh.

Use n=37696 equal intervals in s and m=64 in t, totalling 2450305 nodes. Test a strictly positive bilinear interpolant f of integer nodal values. Floating point iteration only produces candidate integers. The independent acceptance pass uses integer operations. On the grid it integrates the linear first-coordinate interpolant using its exact quadratic primitive and takes the exact affine average between the two adjacent second-coordinate nodes. This evaluates Tf at all nodes without quadrature error.

For completeness let L_s=n max|Δ_s f| and L_t=(m/2) max|Δ_t f|. Every s cell aligns with 0,1/4,w/(2(g+2w)), and in each such cell s and −2s stay in a single t interval apiece. For fixed t the derivative of Tf in s is Lipschitz on the cell with constant at most 8L_s+20L_t. For an interval [a,b] evaluated at angular state t′=hs, the pure endpoint terms have bound (a′²+b′²)L_s and the mixed terms have bound 2|h|(|a′|+|b′|)L_t before multiplying by the integration weight. There is no pure t′ second derivative in the interior of that t cell. The checker verifies the weighted coefficient sums on every s segment. The same bounds hold through first-coordinate interpolation knots by continuity of the integral derivative; its partial derivative in the second variable is integrated as a continuous piecewise-linear function in the first.

At fixed s the child second coordinate is constant and the endpoint t-slopes are e,e,−2e,−2e. The second derivative bound is 3e²L_s/w≤4·10⁻⁶L_s. Sequential chord interpolation in the two coordinates now bounds the absolute error in Tf by the sum of the two one-dimensional allowances Lh²/8. The test function f itself is bilinear. Dividing the allowance by min f and subtracting from the least nodal ratio yields a pointwise lower rate. One replay gives nodal lower ratio 580509512226 per trillion and deductions 9502 and 6585 per trillion, leaving 580509496139 per trillion. The checker demands at least 580509496000 per trillion.

Positivity of f and the constant seed therefore give uniform volume at least a positive constant times that rate to the power d−1 at depth d. The rational logarithm check proves √(8 log(1/r))<2.08585545 for the required lower r. Choose a sufficiently large fixed depth and then a sufficiently small fixed trim to preserve this strict exponent. The cited shell theorem gives the interval bound and the logarithmic power +1/4. This argument is existential; it does not supply numerical c,N₀ or a new deterministic extraction theorem.

## Verification

Compile check.cpp with a C++17 compiler supporting 128-bit integers. Run the executable and run `python3 constants.py`. The latter separately checks 128 physical endpoint equalities and the rational logarithm comparison. The 64-bit integer prefixes are bounded by 2n·10¹⁰ and the weighted integral numerators by 8WnDK·10¹⁰ in the notation of the checker, within signed 128-bit range. The final ratios use long division. Four local lemmas in TwoState.lean check the two memory cancellations, the contraction and the reflected state range. The geometric induction, interpolation argument and interval deduction are written proofs.

The four local lemmas compile with Lean 4.33.1 and Mathlib. Their reported axioms are propext, Classical.choice and Quot.sound.

An adjustment of the displacement depending on the second state subsequently improves the certified integer exponent to **2.08585534** and separates it from both earlier two-state choices. [Displacement proof and rate comparisons](Displacement.md)

The optimization over measurable displacement policies admits one stationary selector and one starting state attaining its exponential volume rate. [Policy approximation and two-step alignment](Policies.md)

For the feedback −3/2000 the full policy optimum now has a [two-sided certified enclosure](Ceiling.md). The [quantitative near-optimal blocks](OptimalBlocks.md) preserve a fixed proportion of Λᵈ in growing dimension and give an interval lower bound at the limiting coefficient with an explicit order of remainder.
