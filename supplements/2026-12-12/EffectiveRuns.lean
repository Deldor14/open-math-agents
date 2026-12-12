import DicksonProgressions
import FiniteTest

namespace EffectiveSieve
open Finset SafeWindows FiniteSieve OMA.S_oeis_a066868 UniformWindows

private theorem computable_safe (q : ℕ) :
    IsSafePrime q ↔ q%2=1 ∧ ((q-1)/2).Prime ∧ q.Prime := by
  constructor
  · rintro ⟨hp,r,hr,rfl⟩
    exact ⟨by omega,by rwa [show (2*r+1-1)/2=r by omega],hp⟩
  · rintro ⟨ho,hr,hq⟩
    exact ⟨hq,_,hr,by omega⟩

local instance instSafe : DecidablePred IsSafePrime := fun q =>
  decidable_of_iff _ (computable_safe q).symm

/-- The sum of the safe primes strictly below the integer cutoff x. -/
def prefixAt (x : ℕ) := ∑ i ∈ range x, if IsSafePrime i then i else 0

def data (B K : ℕ) :=
  ((range (B+1)).filter (fun x => 1 ≤ Nat.count IsSafePrime x ∧ Nat.count IsSafePrime x ≤ K)).image prefixAt

def test (t B K : ℕ) := passes 210 (data B K) t

theorem correct (x : ℕ) : prefixAt x = S (Nat.count IsSafePrime x) := by
  induction x with
  | zero => simp [prefixAt,S]
  | succ x ih =>
    unfold prefixAt at ih ⊢
    rw [sum_range_succ,ih,Nat.count_succ]
    by_cases h : IsSafePrime x
    · rw [if_pos h,if_pos h,succS,Nat.nth_count h]
    · rw [if_neg h,if_neg h,add_zero,add_zero]

/-- Every actual offset can be found by a finite search. This remains
true when the nth enumeration reaches its zero tail. -/
private theorem available (i : ℕ) :
    ∃ B : ℕ, Nat.count IsSafePrime B ≤ i ∧ prefixAt B = S i := by
  induction i with
  | zero => exact ⟨0,by simp,by simp [prefixAt,S]⟩
  | succ i ih =>
    by_cases hz : Nat.nth IsSafePrime i = 0
    · obtain ⟨B,hB,e⟩ := ih
      exact ⟨B,by omega,by rw [succS,hz,add_zero,e]⟩
    have count := Nat.count_nth_succ (Nat.lt_card_toFinset_of_nth_ne_zero hz)
    exact ⟨_,count.le,by rw [correct,count]⟩

theorem bounded {B K : ℕ} : data B K ⊆ (Icc 1 K).image S := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨Nat.count IsSafePrime i,mem_Icc.mpr (mem_filter.mp hi).2,(correct i).symm⟩

theorem complete (K : ℕ) : ∃ B : ℕ, data B K = (Icc 1 K).image S := by
  choose f hits using available
  let B := (Icc 1 K).sup f
  refine ⟨B,Finset.Subset.antisymm bounded ?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨size,e⟩ := hits i
  have pos : 1 ≤ Nat.count IsSafePrime (f i) := by
    by_contra! h
    have zero : Nat.count IsSafePrime (f i)=0 := by omega
    rw [correct,zero] at e
    have low := monoS (mem_Icc.mp hi).1
    have first : S 1=5 := (sum_eq_offset 1 (by decide)).trans (by decide +kernel)
    have h0 : S 0=0 := by simp [S]
    omega
  have le : f i ≤ B := le_sup (f:=f) hi
  exact mem_image.mpr ⟨f i,mem_filter.mpr ⟨mem_range.mpr (by omega),pos,
    size.trans (mem_Icc.mp hi).2⟩,e⟩

theorem semidecision (t K : ℕ) : Window t K ↔ ∃ B : ℕ, test t B K = true := by
  constructor
  · intro win
    obtain ⟨B,e⟩ := complete K
    exact ⟨B,by rw [test,e]; exact (window_criterion t K).mp win⟩
  · rintro ⟨B,yes⟩
    have good := (criterion 210 (data B K) t (by decide)).mpr yes
    intro n P pr size
    obtain ⟨x,mem,c⟩ := good n P pr size
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (bounded mem)
    exact ⟨i,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,c⟩

theorem local_computable : Rough S ↔ ∀ t : ℕ, ∃ B K : ℕ, test t B K = true := by
  rw [local_iff]
  constructor
  · intro all t
    obtain ⟨K,h⟩ := all t
    obtain ⟨B,u⟩ := (semidecision t K).mp h
    exact ⟨B,K,u⟩
  · intro all t
    obtain ⟨B,K,h⟩ := all t
    exact ⟨K,(semidecision t K).mpr ⟨B,h⟩⟩

end EffectiveSieve
#print axioms EffectiveSieve.complete
#print axioms EffectiveSieve.semidecision
#print axioms EffectiveSieve.local_computable

namespace SafeRuns
open Finset SafeWindows UniformWindows SafeDichotomy SafeTuple OMA.S_oeis_a066868

/-- Arbitrarily long arithmetic progressions of consecutive safe primes.
There are no prescribed residues, starting values or common differences. -/
def LongRuns : Prop :=
  ∀ N : ℕ, ∃ c a d : ℕ, 0 < d ∧
    ∀ i < N, Nat.nth IsSafePrime (c+i) = a+i*d

theorem of_dickson (h : Dickson) : LongRuns := by
  intro N
  let D := (2*(N+1)).factorial
  obtain ⟨x,_,_,c,all⟩ := blocks h (N+1) D 0 (by omega) (Nat.factorial_pos _) (dvd_refl _)
  refine ⟨c,2*x+1,2*D,Nat.mul_pos (by decide) (Nat.factorial_pos _),?_⟩
  intro i hi
  rw [all i (by omega)]
  ring

theorem reach (m a d r : ℕ) (hm : 0 < m) (cop : d.Coprime m) :
    ∃ i < m, a+i*d ≡ r [MOD m] := by
  let f : Fin m → Fin m := fun i => ⟨(a+i.val*d)%m,Nat.mod_lt _ hm⟩
  have inj : Function.Injective f := by
    intro x y e
    have eq : a+x.val*d ≡ a+y.val*d [MOD m] := congrArg Fin.val e
    exact Fin.ext ((Nat.ModEq.cancel_right_of_coprime cop.symm (eq.add_left_cancel' a)).eq_of_lt_of_lt
      x.isLt y.isLt)
  obtain ⟨i,e⟩ := Finite.surjective_of_injective inj ⟨r%m,Nat.mod_lt _ hm⟩
  exact ⟨i,i.isLt,congrArg Fin.val e⟩

theorem forced_step {b a d : ℕ}
    (pr : ∀ i < b, Nat.Prime (a+i*d)) (large : b < a)
    {p : ℕ} (hp : p.Prime) (le : p ≤ b) : p ∣ d := by
  by_contra miss
  obtain ⟨i,hi,e⟩ := reach p a d 0 hp.pos (hp.coprime_iff_not_dvd.mpr miss).symm
  rcases (Nat.dvd_prime (pr i (hi.trans_le le))).mp (Nat.modEq_zero_iff_dvd.mp e) with h|h
  · exact hp.ne_one h
  omega

/-- A much weaker sufficient condition for the first local hypothesis. -/
theorem rough_of_runs (runs : LongRuns) : Rough S := by
  intro n b L
  let j := b+L+1
  let F := b.factorial
  let N := j+b+F+1
  obtain ⟨c,a,d,pos,raw⟩ := runs N
  let A := a+j*d
  let C := c+j
  have large : b < A := by
    have := Nat.le_mul_of_pos_right j pos
    unfold A
    unfold j at *
    omega
  have run (i : ℕ) (hi : i < b+F+1) : Nat.nth IsSafePrime (C+i)=A+i*d := by
    dsimp only [A,C]
    rw [add_assoc,raw (j+i) (by unfold N; omega),Nat.add_mul,add_assoc]
  have prime (i : ℕ) (hi : i < b+F+1) : (A+i*d).Prime := by
    have e := run i hi
    have ne : Nat.nth IsSafePrime (C+i) ≠ 0 := by omega
    rw [← e]
    exact (Nat.nth_mem_of_ne_zero ne).1
  have pA : A.Prime := by simpa using prime 0 (by omega)
  have cop : A.Coprime F := pA.coprime_iff_not_dvd.mpr
    (fun f => large.not_ge (pA.dvd_factorial.mp f))
  obtain ⟨r,hr,hit⟩ := reach F (n+S C) A 1 (Nat.factorial_pos _) cop
  refine ⟨C+r,by unfold C j; omega,?_⟩
  by_contra bad
  obtain ⟨p,hp,pd,pf⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have pb := hp.dvd_factorial.mp pf
  have step : p ∣ d := forced_step (fun i hi => prime i (by omega)) large hp pb
  have prefix_sum (i : ℕ) (hi : i < F) : S (C+i) ≡ S C+i*A [MOD p] := by
    induction i with
    | zero => simp [Nat.ModEq]
    | succ i ih =>
      have ei : A+i*d ≡ A [MOD p] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right step i)).add_left A
      rw [show C+i.succ=C+i+1 by omega,succS,run i (by omega),Nat.succ_mul,← add_assoc (S C) (i*A) A]
      exact (ih (by omega)).add ei
  have eq := (prefix_sum r hr).add_left n
  rw [← add_assoc] at eq
  have one := eq.trans (hit.of_dvd pf)
  exact hp.ne_one (Nat.eq_one_of_dvd_one ((one.dvd_iff (dvd_refl p)).mp pd))

theorem all_windows (runs : LongRuns) : ∀ t : ℕ, ∃ K : ℕ, HitWindow t K :=
  local_iff_prime_progressions.mp (rough_of_runs runs)

theorem remaining_condition (runs : LongRuns) :
    (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ (n+S k).Prime) ↔ (∀ a, Bad a → Covered a) := by
  rw [SafeDichotomy.equivalent,finite_cover_iff_open]
  exact ⟨And.right,fun h => ⟨all_windows runs,h⟩⟩

end SafeRuns
#print axioms SafeRuns.of_dickson
#print axioms SafeRuns.rough_of_runs
#print axioms SafeRuns.all_windows
#print axioms SafeRuns.remaining_condition
