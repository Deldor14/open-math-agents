import Network
import Mathlib.NumberTheory.Bertrand
import Guard

/-! The large-prime argument follows @s-sergenton-boop, LTS notes #1619494
and #1635640. The coefficient uses row K−1 via the individual currents.
Independent Lean proof by @Deldor14 for MO 332294. -/
namespace Tiling
open Finset OMA.S_mo_332294

theorem prefixBound : PrefixBound := by
  intro n K P hn cover groups
  obtain ⟨p,hp,lo,up⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have pm : p ∈ P.sup id := by rw [cover]; exact mem_Icc.mpr ⟨hp.pos,by omega⟩
  obtain ⟨S,hS,ps⟩ := Finset.mem_sup.mp pm
  obtain ⟨nonsingle,small,tiles⟩ := groups S hS
  have limits (i : ℕ) (hi : i ∈ S) : 1 ≤ i ∧ i ≤ n := by
    apply mem_Icc.mp
    rw [← cover]
    exact Finset.mem_sup.mpr ⟨S,hS,hi⟩
  have primitive : S.gcd id = 1 := by
    have d : S.gcd id ∣ p := gcd_dvd ps
    rcases (Nat.dvd_prime hp).mp d with a|a
    · exact a
    obtain ⟨j,hj,hne⟩ := Finset.exists_mem_ne nonsingle p
    have dj : p ∣ j := a ▸ (show S.gcd id ∣ j from gcd_dvd hj)
    have b := limits j hj
    obtain ⟨m,rfl⟩ := dj
    rcases m with _|(_|m)
    · simp at b
    · simp at hne
    · have h : p * 2 ≤ n := (Nat.mul_le_mul_left p (show 2 ≤ m+2 by omega)).trans b.2
      omega
  have b := perTile S (fun i hi => (limits i hi).1) tiles p ps
  rw [primitive,one_mul] at b
  have u := (Nat.choose_le_choose ((S.card-1)/2) (Nat.sub_le_sub_right small 1)).trans
    (Nat.choose_le_middle _ _)
  have := b.trans u
  omega
end Tiling

#oma_guard proof Tiling.perTile Tiling.TileBound
#print axioms Tiling.perTile
#oma_guard proof Tiling.prefixBound Tiling.PrefixBound
#print axioms Tiling.prefixBound
