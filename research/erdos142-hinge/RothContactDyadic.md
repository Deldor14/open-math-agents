# Counting all Roth records from ranks at two lengths

Let $R(N)$ be the largest cardinality of a subset of the first $N$ integers with no nonconstant three-term arithmetic progression. Write $U(N)=\max_{1\le n\le N}n/R(n)$. A positive length $n$ is a record when $n/R(n)=U(n)$, including ties. Let $C(N)$ count these lengths up to $N$.

For every $N\ge0$ and $m\ge1$,
$$
 C(N) + m\frac{R(N)}{R(m)} \le N + 2m + R(N).                     \tag{1}
$$
The two ranks on the right of the resulting bound for $C(N)$ can be evaluated without enumerating the intervening records. In particular, for $d_j=R(2^j)/2^j$,
$$
 \frac{C(2^{j+h})}{2^{j+h}}
 \le 2^{1-h}+d_{j+h}+1-\frac{d_{j+h}}{d_j}
 \qquad(j,h\ge0).                                                   \tag{2}
$$

Consequently the following two statements are equivalent.
$$
 \lim_{N\to\infty}\frac{C(N)}{N}=0
 \quad\Longleftrightarrow\quad
 \lim_{j\to\infty}\frac{R(2^{j+1})}{2R(2^j)}=1.                   \tag{3}
$$
The right side uses only ranks at powers of two. Whether these equivalent limits hold for the actual Roth numbers remains open in this work.

## Proof of the finite bound

Let $s\le N$ be the last record, taking $s=0$ when there is none. Cover the suffix after $s$ by blocks of at most $m$ sites. Subadditivity gives
$$
 mR(N) + sR(m) \le mR(s) + (N+m)R(m).                              \tag{4}
$$
If $s<m$, then $C(N)\le m$, and (4) with cut zero proves (1).

Now $s\ge m$. Count the first $m-1$ sites and the final record separately. The shifted-window lemma, with endpoints $m-1,s-1$ and rank bound $R(s)$, gives
$$
 C(N)\le m+R(s)\bigl(U(s)-U(m)\bigr)+R(s)-R(m)
 \le m+s-mR(s)/R(m)+R(s)-R(m).
$$
Here $U(s)=s/R(s)$ at the last record and $U(m)\ge m/R(m)$. Substitute (4) and use $R(s)\le R(N)$ to obtain (1). The shifted-window lemma was verified in the previous checkpoint. [Lean source](./RothContactUpper.lean)

## From dyadic windows to all lengths

Divide (1) by $2^{j+h}$ with $m=2^j$ to get (2). If $d_{j+1}/d_j\to1$, the product of the $h$ successive ratios tends to one for every fixed $h$. Roth's theorem gives $d_j\to0$. Thus the upper limit of $C(2^t)/2^t$ is at most $2^{1-h}$ for each $h$, and hence is zero. For $2^t\le N<2^{t+1}$, monotonicity gives $C(N)/N\le 2 C(2^{t+1})/2^{t+1}$. Conversely, the existing theorem on zero record density gives $R(2n)/(2R(n))\to1$ at all lengths, which includes $n=2^j$. [Earlier forward implication](./RothContactCount.lean)

## Verification

The finite theorem (1), the dyadic bound (2), and both directions of (3) concern Mathlib's actual interval Roth number. The proof uses Mathlib's `rothNumberNat_isLittleO_id` for Roth's density theorem. [Finite Lean proof](./RothContactDeficit.lean) · [Dyadic Lean proof](./RothContactDyadic.lean)

A separate integer checker computes record ties directly. It checks (1) on the 696 subadditive unit-increment profiles of length 12 starting at rank one, across 100,224 ordered pairs of lengths. It checks 576 more pairs on the actual interval ranks through 24 using the existing progression-free subset enumerator. [Checker](./check_roth_contact_deficit.py) · [Rank enumerator](./check_roth_interior_pairs.py)
