# A single weight across the upper multiplier boundary

In the two-state construction of README.md with direct trim y>1/64, every sequence of multipliers in the closed interval [129/200,1] has upper primary volume growth rate at most 580226241/1000000000. In particular consecutive levels may cross the old boundary 94751/95876 in either direction. The comparison also permits a multiplier selected at each state before choosing an outgoing branch and integration point. This last assertion concerns the volume operator whenever the resulting choices are measurable. A geometric construction with state-dependent choices would separately need the cancellation identities.

Let f and g be the positive piecewise linear weights defined in README.md. Put F=f+g/4. The following pointwise inequality is certified for every admissible state and multiplier:

    T_a F(s,t) ≤ (580226241/1000000000) F(s).

To check it, divide the multiplier interval into 16 equal closed subintervals and each of the 27 original state slabs in half. Use the entire second-coordinate interval on every box. The scaled successor endpoints are trilinear. Apply the signed interpolation error for the primitive of F from README.md individually at each endpoint. Divide the resulting corner upper bounds by aF(s), which is positive and interpolates exactly. The maximum over the eight corners of each box bounds the whole box. On s≤0 the reflected endpoints coincide identically and their contribution vanishes. The 864 boxes cover the closed parameter domain. For a sequence of n operators, positivity and induction bound the mass by (max F/min F) times the displayed coefficient to the nth power.

Run `python3 -B common_weight.py` from this directory. The checker uses only the Python standard library and rounds upward after exact rational comparison. This result bounds growth in a specified construction for Erdős 142. It gives no upper estimate on the unrestricted extremal function.
