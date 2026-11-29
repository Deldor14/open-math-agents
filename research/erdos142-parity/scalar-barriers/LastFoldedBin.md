# A single omitted folded bin can hide a square-root capacity loss

Write m=floor((ℓ−2)/2) for hosts of integer diameter ℓ. Supply every pair distance with multiplicity and every folded outer bin of a nonsymmetric coefficient test at depths strictly less than Jm. For **every sufficiently large ℓ** these data are shared by a 3-free host and a host containing at least r₃(floor(10⁻⁶√ℓ)) vertex-disjoint three-term progressions. At depth Jm reconstruction up to reflection is complete. This is a lower bound on the jump in capacity information at a single bin.

Within homometric pairs produced by reflecting one factor of a direct sum of integer sets with unique representations, the worst possible capacity ambiguity at this last bin has exponent exactly 1/2. The upper bound is √(ℓ+1) sites. The lower bound follows from the construction and Behrend. The earlier signed two-strip estimate deals with a different observation: keeping the signs can reduce the ambiguity to bounded size at this resolution. [Tail identities and signed estimates](IntegerHistogramTails.md)

### Construction

Put t=floor(10⁻⁶√ℓ) and let I⊆[0,t) be a 3-free set of cardinality r₃(t). Write u_i=10t+i. Choose e=1 for even ℓ and e=2 for odd ℓ; put b=10−e. Define z_i=100u_i+e. Take the alphabet E to consist of e and the symmetric pairs

    ±z_i,  ±(2z_i+b),    i∈I.

Write W=max E, L=100(W+1), v_i=Lu_i+1. Take the row set F to consist of 1 and

    ±v_i,  ±(2v_i+9),    i∈I,     and ±V, where V=ℓ−W.

For large ℓ we have W<2220t, max_i(2v_i+9)<5·10⁶t², and V>100 max_i(2v_i+9). E is supported on the parity of e, F on odd integers. Normalize each factor by translating its least site to zero and dividing by two. The resulting factor diameters are W and V. All row gaps exceed 2W, so both sum hosts have unique representations. Comparing E+F and E−F, before normalization, gives normalized hosts of exactly the required diameter with identical pair counts.

**Small defects in one factor.** For clarity call x+z−2y a defect; all choices of repeated entries are allowed here. In the generic template with central site g and symmetric pairs ±p_i, ±(2p_i+h), p_i=Du_i+g, the row labels after division with residual are 0, ±u_i, ±2u_i. Any defect small enough to force an exact midpoint equation on these labels is either zero (all three sites the same) or belongs to

    {−2g, g+h, g−h}.

Indeed write a label as a(10t+i) with a in {−2,−1,0,1,2}; for a=0 use the single center. Exact equality projects to an equality on a because the combined error from i is less than 8t. If the three coarse labels agree, the equality reduces to a progression inside I or the constant center, so all sites coincide. The distinct coarse progressions are (−2,−1,0), (−2,0,2), (−1,0,1), (0,1,2), with endpoint reversals permitted. The matching nonzero indices must have equal i. Substitution gives the displayed three defects. For E the criterion applies whenever the absolute defect is at most 10: the offsets from 100 times the labels have magnitude ≤2e+b≤12, hence the defect less its residual is a multiple of 100 of magnitude <100. For the unpadded F the criterion applies whenever the absolute defect is at most 4W, as 4W+44<L.

Padding F with ±V adds no additional nonzero defect of absolute value ≤4W. A midpoint equation up to this error projects to the three groups near −V,0,V. Constant extreme groups give zero. With all three groups used, the outer sites are exactly −V and V and the defect is −2y. Among middle sites only y=1 can give a defect this small. The projection follows from V>100 max_i(2v_i+9) and W<L≤min_i v_i.

**Avoidance and disjoint witnesses.** In a progression of E+F, the F defect must be small (absolute value ≤4W) and the E defect its negative. The possible nonzero F values are {−2,10,−8}. For E they are {−2,10,−8} if e=1, or {−4,10,−6} if e=2. Neither E list meets the negative F list. Zero on both sides requires constant triples, so E+F is 3-free.

In E−F each i gives the ordered progression

    e−(2v_i+9),    z_i−v_i,    (2z_i+b)−1.

The equality follows from e+b=10. These progressions have no common vertices: their first and middle points use distinct row bands and distinct row labels, and their third points have the fixed row 1 with distinct alphabet entries. This costs at least |I| sites.

**Depth and upper bound.** On normalization the first asymmetric indices are (W−e)/2 and (V−1)/2, summing to m. The folded product identity therefore gives the first discrepancy at Jm, independently of test choice. Conversely, for any noncongruent direct-sum pair reaching this last bin the first asymmetric indices of the factors must each attain floor((degree−1)/2); the parities must permit their sum to be m. This follows from adding the two upper bounds; if both degrees are even their sum falls short and the pair cannot reach the last bin. At the individual maximum only one reflected pair of sites differs, since in even degree the middle site is fixed. Thus replacing F by its reflection changes just one translate of E, costing at most |E| sites in capacity. Reflecting the whole host instead gives the upper bound |F|. Unique representation gives |E||F|≤ℓ+1 and the claimed square-root bound. This argument assumes indicator factors. General homometric hosts can have signed polynomial factors; the same upper bound for them is not established here.

The [integer verifier](verify_last_folded_bin.py) independently checks avoidance, all witnesses and unique representation in two 323-site examples, one of each parity. The asymptotic bounds apply to arbitrary finite hosts and leave the interval problem open.
