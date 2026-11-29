# The second state also improves the choice of displacement

With w=539/800, g=−339/2000 and the feedback e=−3/2000, set k=2695/9424 and define
```
H(s)=max(0,min(1,16(s−k))),
p(s,t)=max(0,min(s−1/4,−gs/(2w)))−etH(s)/(2w).
```
Use the same two successor functions and terminal interval as the [two-state construction](README.md). The scalar cap is still 1/2+s. For all sufficiently large N this gives, for some c>0,
```
r₃(N) ≥ c N (log N)^(1/4) exp(−2.08585534 √log N).
```
For this feedback the gain from making the displacement depend on t is strict. The new lower rate also exceeds the upper rate of the earlier two-state choice with e=−7/8000. The comparison with a displacement independent of t is for the specific calibrated function in the table.

| Feedback e | Displacement | Certified lower rate | Certified upper rate |
|---|---|---:|---:|
| −7/8000 | p(s) | 0.580509496139 | 0.580509528807 |
| −3/2000 | p(s) | 0.580509426936 | 0.580509482719 |
| −3/2000 | p(s,t) | 0.580509532383 | 0.580509588166 |

On each rectangle cut by the stated s breakpoints the new displacement is bilinear, hence its extrema relative to the affine bounds are controlled by the corners. We have 0≤p≤(s−1/4)₊ and p<1/4. It vanishes for s≤1/4. Thus the two physical branch widths are exactly the same as before, and the endpoint formulas hold with v=gs+et+2wp(s,t). All child states remain inside the same rectangle. The two cancellation identities use only the successors and the state caps. The changed displacement is Lipschitz on the compact rectangle and |g|+4|e|≤1/4. In the norm of the original proof let its Lipschitz constant be B. The difference between endpoint displacements along an ordinary prefix is at most B times the state difference. In the upward-carry test the three states form an arithmetic progression, so |2p_Y−p_X−p_Z|≤B‖state_X−state_Z‖. The same trim argument therefore gives a positive separation with constants depending on B. This verifies the geometric passage to the shell bound for the new displacement.

The two-coordinate certificate now checks both extrema. On any state cell the endpoints are bilinear and their s-slopes are affine in t. For the pure s derivative estimate, the sums of squares and sums of absolute values of those slopes attain their maxima at the extreme t endpoints for each s strip. The endpoint t-slopes have magnitudes at most |e| on the direct branch and 2|e| on the reflected branch. Sequential chord interpolation only uses pure derivative bounds with the other coordinate held fixed. For e=−3/2000 the pure t allowance uses 3e²/w≤11·10⁻⁶. The kink k+1/16 is on the s mesh. These checks and both nodal ratio comparisons are implemented in the same check.cpp. The checker requires the new rate to exceed both comparison upper rates. The rational logarithm test uses the slightly rounded-down lower rate 0.580509532000.

The separation from the two comparison models and the lower bound on r₃ follow from the written argument and the specified finite certificates. A full asymptotic and a numerical multiplicative constant remain open.
