# A strictly improved geometric coefficient from two rational successor parameters

Deldor14. Let r₃(N) denote the maximum cardinality of a subset of {1,…,N} containing no nonconstant three-term arithmetic progression. With natural logarithms, for some absolute c>0 and all sufficiently large N,
```
r₃(N) ≥ c N (log N)^(1/4) exp(−2.08585583 √log N).
```
The gain is small. The new certified lower volume rate exceeds a certified upper rate for the entire previous frozen window, so it is a change of geometry, in addition to a tighter numerical enclosure. This is a lower bound for the three-term variant. The asymptotic formula remains open.

## Geometry and passage to the interval

Take w=539/800, g=−339/2000 and I=[−3/8,5/8]. Set p(z)=max(0,min(z−1/4,−gz/(2w))). At state z choose real representatives p(z)<y<min(3/4+p(z),1/2+z), omitting the seam 1/2+p(z). On the direct branch pass x to the child at w(2y−1/3)+gz. On the upper branch pass τ−2x to the child at w(8/3−4y)−2gz. The terminal interval is (1/6,1/2); τ is the vector of halves. This uses the same form of displacement as the earlier moving-window construction, now calibrated to the new rational parameters. [Geometric argument and preceding shell theorem](https://github.com/Deldor14/open-math-agents/blob/8387ad6134916ccf25ae3387a72315b3cd721883/research/erdos142-geometry-dossiers/clipped-state/README.md)

The direct sum of the three successors vanishes when the incoming states sum to zero and the three primary rows sum to 1/2. The state caps exclude a real sum of 3/2 and positivity makes a sum of 1/2 direct. At an upward carry with both endpoints direct and center reflected, the three successor states sum to zero whenever the incoming states form an ordinary progression. These are algebraic identities for all w,g. The geometric trim argument in the cited proof applies because p is 1-Lipschitz, 0≤p<1/4, w>0 and 2|g|<1. In particular differences along the preceding ordinary coordinates are bounded by M=4w/(1−2|g|) times their largest endpoint separation. A wrong branch at the first upward carry forces an earlier separation at least 4ε/M, and a crossing of the trimmed seam forces a separation at least 2ε/(1+M). The same finite-depth height therefore supplies the quadratic cost required by the shell theorem. The checker below verifies every interval of child states lies in I. All geometric and transfer statements here are written implications of the preceding construction. The shell method goes back to Elsholtz, Hunter, Proske and Sauermann. [Original paper](https://arxiv.org/abs/2406.12290)

## Two-sided continuous operator certificate

Write ℓ=min(3/4,1/2+z), v=gz+2wp(z). The positive operator T giving the volume one level up has two integration intervals [a,b],[c,d] with coefficients 1/(2w),1/(4w), respectively:
```
a=v−w/3,  b=a+2w min(ℓ,1/2),  d=2w/3−2v,  c=d−4w max(ℓ−1/2,0).
```
They follow by integrating each branch in its real row coordinate; angular doubling preserves Haar probability. Start at the constant terminal volume 1/3. Use a uniform mesh of n intervals on I, aligning the slope breaks at 0,1/4 and w/(2(g+2w)). The test function f is positive and linearly interpolates integer nodal values. Its primitive is integrated exactly on every partial mesh segment. The checker generates these values by 16 rounded iterations, and tests every node of the resulting function by integer arithmetic.

On each state interval the four endpoints are affine. If J is the largest absolute adjacent difference of the nodal values, then Lip(f)=nJ. The derivative of Tf is Lipschitz with constant at most
```
nJ [(a′²+b′²)/(2w)+(c′²+d′²)/(4w)] ≤ 8nJ .
```
The number 8 and the inclusion of the endpoints in I are checked on every state interval using rationals. The bound holds across primitive knots because the primitive of f is continuously differentiable. A function on a segment of length 1/n whose derivative is L-Lipschitz differs from its chord by at most L/(8n²): comparing the graph to the two quadratic barriers with second derivatives ±L gives the bound. Since f is exactly affine on that segment, adding or subtracting J/(n min f) from the extreme nodal ratios gives valid bounds for Tf/f on all states. Positivity and iteration compare Tᵏ1 to these two rates to the power k, up to constants independent of k.

| Parameters (w,g) | State mesh | Lower rate | Upper rate |
|---|---:|---:|---:|
| (27/40,−17/100) | 30,208 | 0.580509120568 | 0.580509150133 |
| (539/800,−339/2000) | 37,696 | 0.580509382043 | 0.580509401046 |

The new lower rate r gives a strictly smaller exponent than 2.08585583 by checking the rational series for 8 log(1/r). For x=(1−r)/(1+r) one bounds this by 16 times the first twenty terms of the odd power series for arctanh(x) plus 16x⁴¹/(41(1−x²)). Choose a sufficiently large fixed depth so that the normalized root volume still gives a strict exponent below 2.08585583. Then choose the trim small enough at that fixed depth to preserve strictness. Applying the finite-block shell and alteration argument cited above gives the displayed bound, including the power +1/4. The multiplicative constant and the threshold N are not evaluated.

Run `python3 check.py` with the standard library. Rate.lean contains four local arithmetic lemmas. The analytic interpolation bound, the volume comparison and the deduction for integers are in the written proof.

The four local lemmas compile under Lean 4.33.1 with propext, Classical.choice and Quot.sound. The old and new operator bounds are integer certificates, separate from those Lean lemmas.

For both parameter pairs the prescribed displacement actually attains the maximum at every finite depth even among history-dependent choices with free middle rows. [Adaptive optimality and its certificate](Adaptive.md)
