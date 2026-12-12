import Growth
import OMAReductions.R_oeis_a391205_R1
/- The extraction lemma mem7 is by @ellisjr, upstream A391205.R1. -/
namespace DigitBlock
open Finset

lemma clear_at {v : ℕ} (miss : ∀ i : ℕ, v/10^i%10≠7) (d : ℕ) :
    clear (v/100^d%100) := by
  have B : (100:ℕ)^d=10^(2*d) := by rw [pow_mul]; rfl
  have h := miss (2*d+1)
  rw [pow_succ,←Nat.div_div_eq_div_mul] at h
  have h' := miss (2*d)
  rw [←B] at h h'
  unfold clear; constructor <;> omega

/-- All counterexamples with odd last digit other than five belong to this
finite tree at every resolution. Only the first and eleventh powers are used. -/
theorem covers {m : ℕ} (odd : m%2=1) (unit : m%10≠5)
    (miss : ∀ i : ℕ, m/10^i%10≠7 ∧ m^11/10^i%10≠7) (d : ℕ) :
    m%100^(d+1) ∈ tree d := by
  have A := clear_at (fun i => (miss i).1)
  have B := clear_at (fun i => (miss i).2)
  induction d with
  | zero =>
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),by simp; omega,by simp; omega,?_,?_⟩
    · simpa using A 0
    · have eq := (Nat.mod_modEq m 100).pow 11
      change clear (((m%100)^11)%100)
      rw [show (m%100)^11%100=m^11%100 from eq]; simpa using B 0
  | succ d ih =>
    let T := 100^(d+1)
    let r := m%T
    let t := m/T%100
    have hT : 0<T := pow_pos (by decide) _
    have dT : 100∣T := dvd_pow_self _ (by omega)
    have eq : r+T*(m/T)=m := Nat.mod_add_div _ _
    have e := eleven_digits (r:=r) (t:=m/T) hT dT
    rw [eq] at e
    have ee : (r^11/T%100+(11*r^10%100)*t)%100 =
        (r^11/T%100+(11*r^10%100)*(m/T))%100 :=
      (Nat.ModEq.refl _).add ((Nat.mod_modEq (m/T) 100).mul_left _)
    apply mem_biUnion.mpr
    refine ⟨r,ih,mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),A (d+1),?_⟩,?_⟩⟩
    · rw [ee,←e]; exact B (d+1)
    · change r+T*t=m%100^(d+1+1)
      rw [pow_succ 100 (d+1),Nat.mod_mul]

theorem count_below (d : ℕ) :
    ((range (100^(d+1))).filter fun m => m%2=1 ∧ m%10≠5 ∧
        7 ∉ Nat.digits 10 m ∧ 7 ∉ Nat.digits 10 (m^11)).card ≤ 18*73^d := by
  apply le_trans (card_le_card (t:=tree d) ?_) (count d)
  intro m hm
  obtain ⟨hr,odd,unit,one,eleven⟩ := mem_filter.mp hm
  have excludes {v : ℕ} (avoid : 7 ∉ Nat.digits 10 v) (i : ℕ) : v/10^i%10≠7 := by
    exact fun h => avoid (OMA.R_oeis_a391205_R1.mem7 i v h)
  have hit := covers odd unit (fun i => ⟨excludes one i,excludes eleven i⟩) d
  rwa [Nat.mod_eq_of_lt (mem_range.mp hr)] at hit
end DigitBlock
