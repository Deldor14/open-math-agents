import Mathlib
namespace GridSeam
open SimpleGraph
abbrev V (m n : ℕ) := Fin (m+1) × Fin (n+3)
abbrev R (m n : ℕ) := (pathGraph (m+1)).boxProd (pathGraph (n+3))
abbrev C (m n : ℕ) := (pathGraph (m+1)).boxProd (cycleGraph (n+3))
def rot {m n} (k : Fin (n+3)) : V m n ≃ V m n :=
  (Equiv.refl _).prodCongr (Equiv.addRight k)
theorem rot_apply {m n} (k : Fin (n+3)) (v : V m n) : rot k v = (v.1,v.2+k) := rfl
def roll {m n} (k : Fin (n+3)) : R m n →g C m n where
  toFun := rot k
  map_rel' := by
    intro x y h
    rcases boxProd_adj.mp h with ⟨h,e⟩|⟨h,e⟩
    · exact boxProd_adj.mpr (.inl ⟨h,congrArg (· + k) e⟩)
    · apply boxProd_adj.mpr; right; refine ⟨?_,e⟩
      have hh := cycleGraph_adj'.mp (pathGraph_le_cycleGraph h)
      simpa only [rot_apply,add_sub_add_right_eq_sub] using (cycleGraph_adj'.mpr (by
        simpa only [add_sub_add_right_eq_sub] using hh) : (cycleGraph (n+3)).Adj (x.2+k) (y.2+k))
theorem roll_bij {m n} (k : Fin (n+3)) : Function.Bijective (@roll m n k) := (rot k).bijective
def jump {m n} (x y : V m n) : ℤ :=
  if x.1=y.1 then
    if x.2.val+1=n+3 ∧ y.2.val=0 then 1
    else if x.2.val=0 ∧ y.2.val+1=n+3 then -1 else 0
  else 0
def level {n} (k j : Fin (n+3)) : ℤ := if n+3 ≤ j.val+k.val then 1 else 0
private theorem add_val {n} (u k : Fin (n+3)) :
    (u+k).val = if u.val+k.val<n+3 then u.val+k.val else u.val+k.val-(n+3) := by
  rw [Fin.val_add]; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega : n+3 ≤ u.val+k.val),Nat.mod_eq_of_lt (by omega)]
theorem jump_roll {m n} (k : Fin (n+3)) {x y : V m n} (h : (R m n).Adj x y) :
    jump (rot k x) (rot k y) = level k y.2 - level k x.2 := by
  rcases boxProd_adj.mp h with ⟨hv,eq⟩|⟨hj,eq⟩
  · simp only [jump,rot_apply,if_neg hv.ne,eq,sub_self]
  · have hh := pathGraph_adj.mp hj
    simp only [jump,rot_apply,eq,if_true,level,add_val]
    split_ifs <;> omega
theorem jump_sum {m n} (k : Fin (n+3)) {x y : V m n} (w : (R m n).Walk x y) :
    ((w.map (roll k)).darts.map (fun d => jump d.fst d.snd)).sum =
      level k y.2 - level k x.2 := by
  induction w with
  | nil => simp
  | cons h w ih =>
    simp only [Walk.map_cons,Walk.darts_cons,List.map_cons,List.sum_cons]
    change jump (rot k _) (rot k _) + _ = _
    rw [jump_roll k h, ih]; omega
end GridSeam
