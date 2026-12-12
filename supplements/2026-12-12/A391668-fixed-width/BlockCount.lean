import BlockCRT

namespace FixedPrimeBlocks
open Finset Nat
open scoped BigOperators Classical

/-- Count starting positions below N at which every prime through y hits the block. -/
noncomputable def hits (N y k : ℕ) := ((range N).filter (covered y k)).card

def patterns (y k : ℕ) := ∏ p ∈ primesLE y, min k p

private noncomputable def clipped (y k : ℕ) :
    {n : Fin (primorial y) // covered y k n.val} ≃ ((p : Pr y) → Fin (min k p.val)) where
  toFun n p := ⟨(label y n.val p).val, lt_min (n.prop _ p.prop) (label y n.val p).isLt⟩
  invFun v := by
    let f : (p : Pr y) → Fin p.val := fun p => ⟨(v p).val,(v p).isLt.trans_le (min_le_right ..)⟩
    let n := (residues y).symm f
    refine ⟨n, fun p hp => ?_⟩
    have e := congrArg (fun g : (i : Pr y) → Fin i.val => (g ⟨p,hp⟩).val)
      ((residues y).apply_symm_apply f)
    change p-1-n.val%p=(v ⟨p,hp⟩).val at e
    rw [e]
    exact (v ⟨p,hp⟩).isLt.trans_le (min_le_left ..)
  left_inv n := by
    apply Subtype.ext
    apply (residues y).injective
    simp only [Equiv.apply_symm_apply]
    rfl
  right_inv v := by
    funext p
    apply Fin.ext
    let f : (p : Pr y) → Fin p.val := fun p => ⟨(v p).val,(v p).isLt.trans_le (min_le_right ..)⟩
    exact congrArg (fun g : (i : Pr y) → Fin i.val => (g p).val) ((residues y).apply_symm_apply f)

private noncomputable def finFilter (N y k : ℕ) :
    ↥((range N).filter (covered y k)) ≃ {n : Fin N // covered y k n.val} where
  toFun n := ⟨⟨n.val,mem_range.mp (mem_filter.mp n.prop).1⟩,(mem_filter.mp n.prop).2⟩
  invFun n := ⟨n.val.val,mem_filter.mpr ⟨mem_range.mpr n.val.isLt,n.prop⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem hits_period (y k : ℕ) : hits (primorial y) y k = patterns y k := by
  classical
  have h := Fintype.card_congr ((finFilter (primorial y) y k).trans (clipped y k))
  rw [Fintype.card_coe,Fintype.card_pi] at h
  simp only [Fintype.card_fin] at h
  exact h.trans (Finset.prod_attach (primesLE y) (min k))

theorem covered_mod (y k n : ℕ) :
    covered y k (n % primorial y) ↔ covered y k n := by
  unfold covered
  apply forall_congr' ; intro p
  apply forall_congr' ; intro hp
  have hd := (mem_primesLE.mp hp).2.dvd_primorial_iff.mpr (mem_primesLE.mp hp).1
  rw [Nat.mod_mod_of_dvd _ hd]

theorem hits_le (N y k : ℕ) : hits N y k ≤ (N / primorial y + 1) * patterns y k := by
  classical
  let S := (range N).filter (covered y k)
  let A := (range (N / primorial y + 1))
  let B := (range (primorial y)).filter (covered y k)
  have incl : ∀ x ∈ S, (x/primorial y,x%primorial y) ∈ A ×ˢ B := by
    intro x hx
    obtain ⟨hx',hg⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hx').le)),?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (primorial_pos _)),(covered_mod ..).mpr hg⟩
  have inj : Set.InjOn (fun x : ℕ => (x/primorial y,x%primorial y)) S := by
    intro a ha b hb e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    calc a = primorial y * (a / primorial y) + a % primorial y := (Nat.div_add_mod ..).symm
         _ = b := by rw [show a/primorial y = b/primorial y from e₁,show a%primorial y = b%primorial y from e₂,Nat.div_add_mod]
  have h := card_le_card_of_injOn _ incl inj
  rw [card_product,Finset.card_range] at h
  exact h.trans_eq (congrArg ((N / primorial y + 1) * ·) (hits_period y k))
end FixedPrimeBlocks
