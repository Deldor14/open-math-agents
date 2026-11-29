# Uniform ceiling for the stationary affine recursion

Deldor14. For the one-coordinate chain in the companion manuscript, fix one real slope ω at every level, use a=1/2−ω/3, and clamp the threshold at both ends of J=(0,3/4). The growth rate of its unnormalized volume satisfies
$$
 \limsup_{d\to\infty} |B_d(\omega)|^{1/d}\le 0.58006
 \quad\hbox{for every real }\omega .
$$
At ω=22/35 the companion finite certificate gives a liminf at least 0.58004029. These enclose the supremum of limiting upper growth rates for this one-parameter family within 0.00001971. The statement is independent of the initial bounded primary density for the upper bound. It concerns the stationary affine family; it leaves open nonstationary slopes and other geometries.

Write φ(y)=2y in (0,1/2) and 3−4y in (1/2,3/4). The transfer integrates up to the clipped value of 1/2+ω(φ(y)−1/3). Under unnormalized Lebesgue measure on J, φ has constant density 3/4 on (0,1). A transfer output vanishes where the threshold is nonpositive. On subsequent iterations its supremum grows by a factor at most the measure of the set where the threshold is positive, since the inputs vanish elsewhere. For ω≥5 this measure is 1/2+3/(8ω)≤0.575. For ω≤−2 it is 1/4+3/(8|ω|)≤0.4375.

On [−2,5] the enclosed table gives 384 closed intervals with disjoint interiors. For each interval and primary grid bin, maximize the unclipped threshold over the two closed intervals in y and ω. On each primary branch the threshold is separately affine in the two variables, so one of four corners gives a maximum. The primary grid contains the branch point. The ceiling of n times this maximum, clipped to the permitted grid, defines a prefix-sum matrix dominating every true transfer in the entire slope interval. The verifiers find a positive integer vector v for which every prefix sum divided by n is at most 0.58006 v_i. By positivity and iteration this bounds the limsup of the d-th volume root. The ceiling has no implication for the optimal coefficient in the unconstrained interval problem.

The files affine_barrier.py and verify_barrier.cpp use different implementations of the corner comparisons. The C++ program reconstructs prefix lengths by integer binary search and checks all 24,916,608 final inequalities, using 128-bit intermediate products. To reproduce in the extracted directory run `sh replay.sh`. Python requires NumPy.
