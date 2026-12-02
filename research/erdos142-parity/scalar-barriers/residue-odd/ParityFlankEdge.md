# The first odd flank position and the next long step

The new depth-12 flanks have no odd site below 25. This gives a uniform reason both hosts avoid their twelve longest progression steps. The mechanism has a sharp obstruction. For any homogeneous binary flank pair at even depth a≥2, some odd site must occur by 2a+1. If all smaller odd sites are absent, precisely one flank occupies 2a+1, and the proper progression counts at step (L−2a−1)/2 differ by exactly one. This statement concerns separated attachments where the boundary and center windows used by the count are in their designated blocks. It does not assert that every equality of long-step counts requires parity-separated flanks.

Use modulus M≥3, including M=5 of the example, and the normalized g with g_0=1, g_(2a+1)=−1, complementary binary center g_a,g_(a+1), and g+g*=z^a(1+z). Homogeneous flank bits C,D start at one and satisfy Cg*+Dg=0 modulo M. Since g_0 is a unit, C−D vanishes through degree a−1 modulo M, hence exactly on that interval. Let f=(C−D)/z^a, a signed ternary polynomial; then fg=(1+z)C modulo M and f_0=1. For odd a the conclusion is simpler: C_a−D_a=1, so at least one flank site is odd by a.

Let a=2n and assume C and D both vanish at all odd sites below 2a+1. Then f_i=0 at odd i<a+1, and C has no odd site up to a+1. In (1+z)C the coefficients at 2t and 2t+1 are equal for 0≤t≤n. Write v_t=g_(2t+1)−g_(2t). Subtracting these coefficients in fg yields

    v_t + sum_{j=0}^{t−1} f_(2t−2j) v_j + 1_(t=n) f_(a+1) = 0 modulo M.

Induction gives v_t=0 through t=n−1 and f_(a+1)=g_a−g_(a+1) modulo M. Both sides are signed ternary integers, and the right side is ±1, so this is an integer equality. In particular C_(2a+1)−D_(2a+1)=±1. For k=2a+1 the endpoint formula of EndProfileCover.md has only its terms i=0,k, since every other pair requires a smaller odd site. Its value is D_k g_0+C_k g_k=D_k−C_k, of absolute value one. For the concrete diameter 1133 this next step is 554; its counts are zero and one.

ParityFlankEdge.lean proves the triangular induction over any ring and checks the central sign at modulus five. The passage from finite flank coefficients to that recurrence and the endpoint interpretation are written above. This obstruction exactly locates the first distinguishing long step of the new witness.
