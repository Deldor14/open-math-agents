import APWindow

namespace UniformWindows
open Finset SafeWindows OMA.S_oeis_a066868

/-- The first open hypothesis of the finite-cover reduction, for arbitrary offsets. -/
def Rough (s : ℕ → ℕ) : Prop :=
  ∀ n b L : ℕ, ∃ k : ℕ, L < k ∧ (n+s k).Coprime b.factorial

/-- A window length independent of n and of all the primes added to a given wheel.
It can also force the index beyond L and the offset beyond an arbitrary R. -/
def Uniform (s : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ b L R : ℕ, ∃ K : ℕ, ∀ (n : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, Nat.Prime p) → P.card ≤ t →
    ∃ k : ℕ, L < k ∧ k ≤ K ∧ R < s k ∧ (n+s k).Coprime b.factorial ∧
      ∀ p ∈ P, ¬p ∣ n+s k

private theorem large {z b : ℕ} (h : 1 < z) (hc : z.Coprime b.factorial) : b < z := by
  by_contra! hle
  have div := Nat.dvd_factorial (show 0<z by omega) hle
  exact Nat.not_coprime_of_dvd_of_dvd h (dvd_refl z) div hc

private theorem base {s : ℕ → ℕ} (hs : ∀ i, 1 ≤ i → 1 < s i)
    (rough : Rough s) : Uniform s 0 := by
  intro b L R
  have row (a : ℕ) : ∃ k, L < k ∧ R < s k ∧ (a+s k).Coprime b.factorial := by
    obtain ⟨k,lk,c⟩ := rough a (max b (a+R)) L
    have h := hs k (by omega)
    have z := large (show 1 < a+s k by omega) c
    exact ⟨k,lk,by omega,c.coprime_dvd_right (Nat.factorial_dvd_factorial (le_max_left _ _))⟩
  choose f wins using row
  refine ⟨(range b.factorial).sup f,?_⟩
  intro n P _ hp
  let a := n % b.factorial
  have mem : a ∈ range b.factorial := mem_range.mpr (Nat.mod_lt _ (Nat.factorial_pos _))
  obtain ⟨lk,rk,c⟩ := wins a
  have e : n ≡ a [MOD b.factorial] := by simp [Nat.ModEq,a]
  have z : (n+s (f a)).Coprime b.factorial := (e.add_right _).gcd_eq.trans c
  have empty : P=∅ := card_eq_zero.mp (by omega)
  exact ⟨f a,lk,le_sup mem,rk,z,by simp [empty]⟩

private def height (s : ℕ → ℕ) (K : ℕ) := (range (K+1)).sup s

private theorem below {s : ℕ → ℕ} {k K : ℕ} (le : k ≤ K) : s k ≤ height s K :=
  le_sup (f:=s) (mem_range.mpr (by omega))

/-- If the extra prime is small we absorb it into the factorial. Otherwise
it cannot divide both candidates, whose difference is smaller than the prime. -/
private theorem step {s : ℕ → ℕ} {t : ℕ} (prev : Uniform s t) : Uniform s (t+1) := by
  intro b L R
  obtain ⟨A,u⟩ := prev b L R
  obtain ⟨B,v⟩ := prev b L (max R (height s A))
  obtain ⟨C,w⟩ := prev (max b (height s B)) L R
  refine ⟨max A (max B C),?_⟩
  intro n P primes size
  by_cases z : P=∅
  · obtain ⟨i,li,ia,ri,c,good⟩ := u n P primes (by simp [z])
    exact ⟨i,li,by omega,ri,c,good⟩
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr z
  have prime := primes p hp
  have smaller : (P.erase p).card ≤ t := by rw [card_erase_of_mem hp]; omega
  have rest : ∀ q ∈ P.erase p, Nat.Prime q := fun q h => primes q (mem_of_mem_erase h)
  have extend (k : ℕ) (good : ∀ q ∈ P.erase p, ¬q ∣ n+s k) (avoid : ¬p ∣ n+s k) :
      ∀ q ∈ P, ¬q ∣ n+s k := by
    intro q hq
    by_cases h : q=p
    · exact h.symm ▸ avoid
    exact good q (mem_erase.mpr ⟨h,hq⟩)
  by_cases small : p ≤ height s B
  · obtain ⟨i,li,ic,ri,c,good⟩ := w n _ rest smaller
    have pd := Nat.dvd_factorial prime.pos (small.trans (le_max_right b (height s B)))
    have avoid : ¬ p ∣ n+s i :=
      fun d => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,prime,d,pd⟩) c
    exact ⟨i,li,by omega,ri,c.coprime_dvd_right (Nat.factorial_dvd_factorial (le_max_left _ _)),
      extend i good avoid⟩
  obtain ⟨i,li,ia,ri,ci,gi⟩ := u n _ rest smaller
  by_cases d : p ∣ n+s i
  · obtain ⟨j,lj,jb,rj,cj,gj⟩ := v n _ rest smaller
    refine ⟨j,lj,by omega,by omega,cj,extend j gj ?_⟩
    intro dj
    have sub : p ∣ s j-s i := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub dj d
    have x : s i ≤ height s A := below ia
    have y : s j ≤ height s B := below jb
    have bnd := Nat.le_of_dvd (show 0 < s j-s i by omega) sub
    omega
  exact ⟨i,li,by omega,ri,ci,extend i gi d⟩

theorem uniform_of_rough {s : ℕ → ℕ} (hs : ∀ i, 1 ≤ i → 1 < s i)
    (rough : Rough s) (t : ℕ) : Uniform s t := by
  induction t with
  | zero => exact base hs rough
  | succ t ih => exact step ih

private theorem positive (i : ℕ) (hi : 1 ≤ i) : 1 < S i := by
  have a : S 1 = 5 := (sum_eq_offset 1 (by decide)).trans (by decide +kernel)
  exact lt_of_lt_of_le (by rw [a]; decide) (monoS hi)

/-- Thus the open local hypothesis is exactly finiteness of every
optimal window, even though its statement gives no uniform bounds. -/
theorem local_iff : Rough S ↔ ∀ t : ℕ, ∃ K : ℕ, Window t K := by
  constructor
  · intro h t
    obtain ⟨K,u⟩ := uniform_of_rough positive h t 210 0 0
    refine ⟨K,?_⟩
    intro n P primes size
    obtain ⟨i,l,r,_,c,avoid⟩ := u n P primes size
    refine ⟨i,l,r,Nat.coprime_mul_iff_right.mpr ⟨c.coprime_dvd_right
      (Nat.dvd_factorial (by decide) le_rfl),Nat.coprime_prod_right_iff.mpr ?_⟩⟩
    exact fun p hp => ((primes p hp).coprime_iff_not_dvd.mpr (avoid p hp)).symm
  · intro all n b L
    let B := max b (n+S L)
    let P := B.factorial.primeFactors
    obtain ⟨K,win⟩ := all P.card
    obtain ⟨i,li,_,c⟩ := win n P (fun _ hp => Nat.prime_of_mem_primeFactors hp) le_rfl
    have prodC := (Nat.coprime_mul_iff_right.mp c).2
    have cp : (n+S i).Coprime B.factorial := by
      by_contra bad
      obtain ⟨p,hp,pd,pf⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      have mem : p ∈ P := hp.mem_primeFactors pf (Nat.factorial_pos _).ne'
      exact hp.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mp prodC p mem).symm pd
    have bound := large (show 1 < n+S i by have := positive i li; omega) cp
    refine ⟨i,?_,cp.coprime_dvd_right (Nat.factorial_dvd_factorial (le_max_left _ _))⟩
    by_contra! le
    have := monoS le
    dsimp only [B] at bound
    omega

theorem local_iff_prime_progressions : Rough S ↔ ∀ t : ℕ, ∃ K : ℕ, HitWindow t K := by
  simp only [← local_to_first, local_iff]

end UniformWindows
#print axioms UniformWindows.uniform_of_rough
#print axioms UniformWindows.local_iff
#print axioms UniformWindows.local_iff_prime_progressions
