# Two-dimensional exceptional-state densities with arbitrarily small slopes

Keep the geometry, common maps, prefix assumptions and the meaning of good small and high states from [ConcentratedRows](ConcentratedRows.md). Replace its per-section conditions by these product-measure bounds at every level.

* In any centered rectangle [−u,u]×[−v,v], 0≤u,v≤r=1/512, the fraction of bad small states is at most 1/100.
* In H×[−v,v], H=(51/200,13/50), 0≤v≤r, the fraction of bad high states is at most 1/42.

In each coordinate the measure is uniform probability on its interval, or the unit atom at zero if the radius vanishes. The initial (0,0) is therefore good. These conditions allow whole exceptional horizontal sections away from zero. The primary growth rate is at most **0.580211941**. The four volume comparisons remain the rational certificates of [GenericPrefixes](GenericPrefixes.md).

## Independent choices at successive levels

For a fixed finite prefix length use independent random draws at successive levels. For each small target level take two independent raw values uniform in I=(−r/4,r/4), of length W=r/2, and use their negative sum for the third. For an ordinary level take independent raw endpoints there and their midpoint. At a last transition into H after slope b≥13/20 use endpoints uniform on H/b. On the represented linear law, first-coordinate values are their raw inputs times the chosen slope. The next second coordinate equals the previous first coordinate. Define these prospective states by the linear formula on the whole sample space, marking choices where it fails. Slopes and the linearity sets at earlier levels have already been obtained by induction. They are held fixed when sampling a prefix.

Each free role has density exactly uniform on its interval; the dependent role has density at most twice uniform on its support (the triangular sum or midpoint law). A zero slope gives exactly the atom. At a given state the two coordinates for the same role use independent draws from consecutive levels, including the initially fixed zeros. The three roles therefore incur bad-state probabilities at most κ, κ, 4κ respectively, where κ is the appropriate rectangle fraction. No independence across roles is used. All relevant rectangles are among those assumed above, since the absolute slope is <2.

Define a failure at level j if an incoming state is bad, or, at a good incoming state, a selected raw coordinate fails the direct row or the established linearity set. The raw failure at a good state has unavailable length at most B=δ+2w/262144 as in GenericPrefixes, independently of the past. The three unconditional probabilities for these raw failures sum to at most 4B/W for a small draw. For the last transition to H they sum to at most 4Bb_max/|H|. End the sample with a failure event testing only the goodness of the final small or high states. The three bounds needed for a single failure are at most 923/6400, 340687911/3993756850 and 1/7, all strictly less than 4/27. The corresponding bounds also cover the first levels with deterministic initial coordinates.

## Avoidance at every finite depth

Event j uses only the draws at j−2,j−1,j. Thus it is independent of the joint avoidance of all events through j−3. Let S_j be the probability of avoiding failures through j and put the probabilities before the first event equal to one. For a common failure bound p this gives S_j≥S_{j−1}−pS_{j−3}. Put q=1/3. If the preceding two survival ratios are ≥1−q, then S_{j−3}≤S_{j−1}/(1−q)². Since p≤q(1−q)², the new ratio is also ≥1−q. The same induction works at the start by padding with sure events of avoidance. In particular every required family has positive measure at every finite depth.

To close the induction over the nonlinear maps, use the saved slopes and linear regions through the preceding level to sample the required small and high families. On the simultaneous avoidance event every sampled state and row is genuinely realized, and the triangular affine changes from raw draws to physical parameters have nonzero constant Jacobian conditionally on the past. The positive-measure good families therefore supply the current slope and the ordinary carry tests by GenericPrefixes.md. Induct starting with the good initial state. No stochastic independence of the actual retained trajectories is assumed.

Run `python3 -B rectangle_density.py` for the rational margins. [RectangleAvoidance.lean](RectangleAvoidance.lean) checks the finite-memory arithmetic recurrence with Lean 4.33.1 and the project Mathlib. Its axiom report lists propext, Classical.choice and Quot.sound. The event bounds and the geometric application are written proofs.
