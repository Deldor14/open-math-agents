# Exact angularly weighted optimum at the root of the calibrated recursion

Deldor14. Geometric obstruction for the three-term variant of Erdős 142.

Fix the calibrated descendants S_d(z) of any depth d≥1. At state zero allow any measurable trimming of the full angular fibres, separately at every primary coordinate. Use the full physical window 0<y<3/4, with the seam 1/2 omitted. The family of candidate points on the torus T^(d+1) is the union of
```
B = {(y,x): 0<y<1/2, x∈S_d(L(y))},
H = {(y,x): 1/2<y<3/4, τ_d−2x∈S_d(Hs(y))},
L(y)=(27/40)(2y−1/3),    Hs(y)=(27/40)(8/3−4y).
```
Here τ_j is the j-vector of halves. Write |·| for normalized Haar measure. For every measurable S⊂B∪H excluding the target τ_(d+1) in S+S+S,
```
|B \ S| ≥ 2 |S ∩ H|,
|S| ≤ |B| − |S ∩ H|,
|B △ S| ≤ 3 (|B|−|S|).
```
Consequently B, the calibrated root with all its original angular fibres, is the unique maximizer up to Haar-null sets. The result also holds if target triples are excluded almost everywhere in their two free endpoint parameters. It optimizes the full torus volume at a single root with the descendants fixed. Simultaneously redesigning deeper states changes the allowed ambient fibres.

## Proof

Put T(P)=τ_(d+1)−2P. On the reflected primary band it sends y to q=3/2−2y∈(0,1/2). Direct substitution gives L(q)=Hs(y), so every point of H lands in B. If P∈S∩H then P+P+T(P)=τ_(d+1), hence T(P)∈B∖S. On the high primary band the absolute derivative of q is two with just one inverse branch. The angular map x↦τ_d−2x sends Haar probability to Haar probability. Thus for every measurable E⊂B the part of T⁻¹(E) in the high band has measure |E|/2, by integration first in x and then in y. Taking E=B∖S gives the first inequality, and the other two follow by subtraction and addition. The set B itself excludes the target by the calibrated induction on zero-sum states. [Construction and induction](https://github.com/Deldor14/open-math-agents/blob/8387ad6134916ccf25ae3387a72315b3cd721883/research/erdos142-geometry-dossiers/clipped-state/README.md)

For the almost-everywhere version take the density points of S and intersect with S. If P and T(P) were both such points, take two independent perturbations of P uniform in a cube of radius r. They both belong to S with probability 1−o(1). Their forced third point is distributed within the cube of radius 2r around T(P), with density bounded by 2^(d+1) times uniform probability there. The third point also belongs to S with probability 1−o(1). This gives positive measure of proper target triples, contradicting the assumption. The same proof as above now applies to the density representatives, which preserve all volumes.

## A transport between different states

There is also a weighted comparison for any measurable set A of incoming states in [−1/8,3/16]. Assume conditional target exclusion for every zero-sum state triple, and allow partial angular fibres within the physical two-branch windows, using the same descendants. For s∈A, every retained high point (s,y,x) forces a vacancy at (−2s,3/2−2y,τ_d−2x) in the full direct fibre at state −2s. Indeed both shifts p(s),p(−2s) vanish on these state ranges. The state pair lies in the calibrated interval, the primary roots are in the appropriate bands, and the child states agree because the direct state correction g(−2s) equals the reflected correction −2gs. The three states s,s,−2s sum to zero. Integrating without any weight on the state, the direct vacancies over −2A have measure at least **four times** the high mass over A. Here the direct reference includes the entire physical direct band, irrespective of the original state cap. The two factors of two come from the primary coordinate and the state coordinate. This comparison does not identify the optimal distribution over all states.

The exchange uses repeated reflected points. The earlier cap-witness argument supplied a target for each forbidden primary triple with whole angular fibres. The compression result described the possible primary lengths. Neither assumption of whole angular fibres is needed in this root exchange. [Earlier cap witnesses](https://github.com/Deldor14/open-math-agents/blob/8387ad6134916ccf25ae3387a72315b3cd721883/research/erdos142-geometry-dossiers/cap-witness/README.md) · [Primary compression](https://github.com/Deldor14/open-math-agents/blob/9ff77fe80b58cb788cf83bb94cae69307ddc4dec/research/erdos142-geometry-dossiers/row-compression/README.md)

The written proof supplies the Haar integration, exclusion and extremality statements. The rational checker tests 3,009 primary/state pairs and all 1,884 angular grid points in its three finite tests. Exchange.lean verifies three local identities or inequalities in Lean 4.33.1, each with only propext, Classical.choice and Quot.sound.
