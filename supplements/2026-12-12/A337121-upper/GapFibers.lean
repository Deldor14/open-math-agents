import Mathlib
import OMAStatements.S_oeis_a337121

namespace A337121Upper
open Finset OMA.S_oeis_a337121

def pairs (p : ℕ) :=
  (((range p) ×ˢ (range p)).filter fun z : ℕ × ℕ =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≠ 2 ∧ z.2 ≠ 2 ∧ z.2 < z.1 ∧
    z.2 < z.1 + M (z.1-z.2) ∧ z.1+z.2 = p+M (z.1-z.2))

theorem original (n : ℕ) : a n = (pairs (pr n)).card := rfl

def smaller (p : ℕ) := (range p).filter fun y => y.Prime ∧ 2*y<p

theorem factor_cases (d : ℕ) : M d=1 ∨ (M d).Prime ∧ M d ≠ 2 ∧ M d ∣ d := by
  let A := d.primeFactors.filter (fun q => q ≠ 2)
  by_cases ne : A.Nonempty
  · obtain ⟨q,hq,eq⟩ := Finset.sup_mem_of_nonempty (f:=id) ne
    have mem := mem_filter.mp hq
    have qp := Nat.prime_of_mem_primeFactors mem.1
    have e : M d=q := by
      change max 1 (A.sup id)=q
      rw [← eq]; exact max_eq_right qp.one_lt.le
    exact Or.inr (e ▸ ⟨qp,mem.2,Nat.dvd_of_mem_primeFactors mem.1⟩)
  left
  change max 1 (A.sup id)=1
  simp [not_nonempty_iff_eq_empty.mp ne]

private theorem incidence {p x y : ℕ} (h : (x,y) ∈ pairs p) :
    y ∈ smaller p ∧ M (x-y) ∈ insert 1 (p-2*y).primeFactors := by
  obtain ⟨mem,hx,hy,hx2,hy2,lt,_,eq⟩ := mem_filter.mp h
  change x+y=p+M (x-y) at eq
  change y<x at lt
  have yp : y<p := mem_range.mp (mem_product.mp mem).2
  have dp : 0 < x-y := by omega
  have dx := hx.odd_of_ne_two hx2
  have dy := hy.odd_of_ne_two hy2
  obtain ⟨i,hi⟩ := dx
  obtain ⟨j,hj⟩ := dy
  rcases factor_cases (x-y) with e|⟨mp,odd,dv⟩
  · rw [e] at eq ⊢
    exact ⟨mem_filter.mpr ⟨mem_range.mpr yp,hy,by omega⟩,mem_insert_self _ _⟩
  have ml := Nat.le_of_dvd dp dv
  have mo := mp.odd_of_ne_two odd
  obtain ⟨v,hv⟩ := mo
  generalize he : M (x-y) = m at ml hv eq dv mp ⊢
  change x=2*i+1 at hi
  change y=2*j+1 at hj
  have d : 2*y < p := by omega
  have dif : p-2*y=(x-y)-m := by omega
  exact ⟨mem_filter.mpr ⟨mem_range.mpr yp,hy,d⟩,mem_insert_of_mem
    (mp.mem_primeFactors (dif ▸ Nat.dvd_sub dv (dvd_refl _)) (by omega))⟩

theorem incidence_sum (p : ℕ) :
    (pairs p).card ≤ ∑ y ∈ smaller p, ((p-2*y).primeFactors.card+1) := by
  let target := (smaller p).sigma fun y => insert 1 (p-2*y).primeFactors
  let f (z : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨z.2,M (z.1-z.2)⟩
  have bound : (pairs p).card ≤ target.card := by
    apply card_le_card_of_injOn f
    · intro z hz
      exact mem_sigma.mpr (incidence hz)
    intro z hz v hv eq
    have ys : z.2=v.2 := congrArg Sigma.fst eq
    have ms : M (z.1-z.2)=M (v.1-v.2) := congrArg (fun u : Σ _ : ℕ, ℕ => u.2) eq
    have e := (mem_filter.mp hz).2.2.2.2.2.2.2
    have e' := (mem_filter.mp hv).2.2.2.2.2.2.2
    exact Prod.ext (by omega) ys
  refine bound.trans ?_
  rw [show target=(smaller p).sigma _ by rfl,card_sigma]
  exact sum_le_sum fun y _ => card_insert_le _ _

theorem exp_omega (n : ℕ) (hn : 0 < n) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn.ne',← prod_const]
  apply Finset.prod_le_prod'
  intro q hq
  have pos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.ne'
    (Nat.dvd_of_mem_primeFactors hq)
  omega

private theorem threshold (r k : ℕ) : 2^r*k ≤ 2^r*r+2^k := by
  by_cases le : k≤r
  · exact (Nat.mul_le_mul_left _ le).trans (Nat.le_add_right _ _)
  have eq : k=r+(k-r) := by omega
  have low : k-r ≤ 2^(k-r) := (Nat.lt_two_pow_self).le
  calc
    2^r*k = 2^r*r+2^r*(k-r) := by conv_lhs => rw [eq,Nat.mul_add]
    _ ≤ 2^r*r+2^r*2^(k-r) := by gcongr
    _ = _ := by rw [←pow_add,←eq]

theorem finite_cap (p r : ℕ) :
    2^r*(pairs p).card ≤ 2^r*(r+1)*p.primeCounting +
      ∑ n ∈ Icc 1 p, n.divisors.card := by
  have b := Nat.mul_le_mul_left (2^r) (incidence_sum p)
  rw [mul_sum] at b
  have v : ∑ y ∈ smaller p, 2^r*((p-2*y).primeFactors.card+1) ≤
      ∑ y ∈ smaller p, (2^r*(r+1)+(p-2*y).divisors.card) := by
    apply sum_le_sum
    intro y hy
    have lt := (mem_filter.mp hy).2.2
    have e := exp_omega (p-2*y) (by omega)
    have t := threshold r (p-2*y).primeFactors.card
    simp only [mul_add,mul_one]
    omega
  have inj : Set.InjOn (fun y => p-2*y) (smaller p : Set ℕ) := by
    intro y hy z hz eq
    have := (mem_filter.mp hy).2.2
    have := (mem_filter.mp hz).2.2
    dsimp at eq
    omega
  have sumle : ∑ y ∈ smaller p, (p-2*y).divisors.card ≤ ∑ n ∈ Icc 1 p, n.divisors.card := by
    rw [← sum_image (f:=fun n : ℕ => n.divisors.card) inj]
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; omega)
    intro n hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
    have := (mem_filter.mp hy).2.2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have sz : (smaller p).card ≤ p.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro y hy
    obtain ⟨l,pr,_⟩ := mem_filter.mp hy
    exact Nat.mem_primesLE.mpr ⟨(mem_range.mp l).le,pr⟩
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at v
  simp only [Nat.cast_id] at v
  rw [mul_comm (smaller p).card] at v
  exact (b.trans v).trans (Nat.add_le_add (Nat.mul_le_mul_left _ sz) sumle)

end A337121Upper
