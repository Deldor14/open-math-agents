import Masks
namespace A337121Sieve
open Finset A337121Upper OMA.S_oeis_a337121

def gapM (z : ℕ × ℕ) := M (z.1-z.2)
def gapK (z : ℕ × ℕ) := (z.1-z.2)/gapM z

structure Parameters (p : ℕ) (z : ℕ × ℕ) : Prop where
  shape : gapM z=1 ∨ (gapM z).Prime
  pos : 0<gapM z
  lower : 2≤gapK z
  gap : gapK z*gapM z=z.1-z.2
  small : 2*z.2+gapK z*gapM z=p+gapM z
  large : 2*z.1=p+(gapK z+1)*gapM z
  smooth : ∀ q : ℕ, q.Prime → q≠2 → q∣gapK z → q≤gapM z

theorem parameters {p : ℕ} {z : ℕ×ℕ} (h : z∈pairs p) : Parameters p z := by
  obtain ⟨k,m,shape,em,lo,_,gap,small,large,smooth⟩ := parameterize h
  have pos : 0 < m := shape.elim (fun h => by omega) Nat.Prime.pos
  have ek : gapK z=k := by
    change (z.1-z.2)/M (z.1-z.2)=k
    rw [←em,←gap,Nat.mul_div_cancel _ pos]
  have en : gapM z=m := em.symm
  constructor <;> simp only [en,ek] <;> assumption

private lemma prime_cast_ne {q W x : ℕ} (pq : q.Prime) (hq : q≤W) (px : x.Prime) (hx : W<x) :
    (x:ZMod q)≠0 := by
  rw [ne_eq,ZMod.natCast_eq_zero_iff,px.dvd_iff_eq pq.ne_one]
  omega

private lemma prime_forms {p W : ℕ} {z : ℕ×ℕ} (hz : z∈pairs p) (hy : W<z.2)
    {q : ℕ} (qp : q.Prime) (qw : q≤W) (qb : 5<q) :
    ((2:ZMod q)*z.1)≠0 ∧ ((2:ZMod q)*z.2)≠0 := by
  letI : Fact q.Prime := ⟨qp⟩
  obtain ⟨_,xp,yp,_,_,lt,_,_⟩ := mem_filter.mp hz
  change z.2<z.1 at lt
  have two : (2:ZMod q)≠0 := by
    change ((2:ℕ):ZMod q)≠0
    exact mt (ZMod.natCast_eq_zero_iff 2 q).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  exact ⟨mul_ne_zero two (prime_cast_ne qp qw xp (hy.trans lt)),mul_ne_zero two (prime_cast_ne qp qw yp hy)⟩

theorem small_avoids {p W : ℕ} {z : ℕ×ℕ} (hz : z∈pairs p) (hy : W<z.2)
    {q : ℕ} (hq : q∈smallPrimes p (gapM z) W) :
    gapK z%q ∉ mask q (smallTest p (gapM z) q) := by
  obtain ⟨pq,big,_,_⟩ := mem_filter.mp hq
  obtain ⟨qw,qp⟩ := Nat.mem_primesLE.mp pq
  letI : Fact q.Prime := ⟨qp⟩
  have ⟨xne,yne⟩ := prime_forms hz hy qp qw big
  have h := parameters hz
  have s := congrArg (fun n : ℕ => (n:ZMod q)) h.small
  have l := congrArg (fun n : ℕ => (n:ZMod q)) h.large
  push_cast at s l
  rw [mem_mask]
  change ¬(_ ∨ _)
  rintro (⟨lt,zero⟩|prod)
  · exact lt.not_ge (h.smooth q qp (by omega) ((ZMod.natCast_eq_zero_iff _ q).mp zero))
  rcases mul_eq_zero.mp prod with L|R
  · exact xne (by linear_combination l + L)
  · exact yne (by linear_combination s + R)

theorem large_avoids {p W : ℕ} {z : ℕ×ℕ} (hz : z∈pairs p) (hy : W<z.2) (hm : W<gapM z)
    (hw : 1≤W) {q : ℕ} (hq : q∈largePrimes p (gapK z) W) :
    gapM z%q ∉ mask q (largeTest p (gapK z) q) := by
  obtain ⟨pq,big,_,_,_,_⟩ := mem_filter.mp hq
  obtain ⟨qw,qp⟩ := Nat.mem_primesLE.mp pq
  letI : Fact q.Prime := ⟨qp⟩
  have ⟨xne,yne⟩ := prime_forms hz hy qp qw big
  have h := parameters hz
  have mp := h.shape.resolve_left (by omega)
  have s := congrArg (fun n : ℕ => (n:ZMod q)) h.small
  have l := congrArg (fun n : ℕ => (n:ZMod q)) h.large
  push_cast at s l
  rw [mem_mask]
  change _ * _ * _ ≠ 0
  apply mul_ne_zero (mul_ne_zero (prime_cast_ne qp qw mp hm) _) _
  · intro e; exact xne (by linear_combination l + e)
  · intro e; exact yne (by linear_combination s + e)

end A337121Sieve
