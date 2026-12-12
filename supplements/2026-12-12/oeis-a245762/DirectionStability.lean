import Ledger
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace CubeEight
private theorem score_zero (f : E → ℕ) : score zeroWeights f = 0 := by simp [score,zeroWeights,read]
private theorem score_bump (v : Weights) (e : E) (w : ℕ) (f : E → ℕ) :
    score (bump v e w) f = score v f + w*f e := by
  unfold score
  have E (i : E) : read (bump v e w) i * f i =
      read v i*f i + (if i=e then w*f e else 0) := by
    by_cases h : i=e
    · subst i; simp [read,bump,Nat.add_mul]
    · have ne : e.val ≠ i.val := fun H => h (Fin.ext H.symm)
      simp [read,bump,Std.TreeMap.getD_insert,ne,h]
  simp only [E,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem score_many (v : Weights) (ls : List E) (w : ℕ) (f : E → ℕ) :
    score (bumpMany v ls w) f = score v f + w*(ls.map f).sum := by
  induction ls generalizing v with
  | nil => simp [bumpMany]
  | cons e es ih =>
    change score (bumpMany (bump v e w) es w) f = _
    rw [ih,score_bump]
    simp [Nat.mul_add,Nat.add_assoc]

theorem local_charge {mask row : ℕ} (ok : validRow mask row = true)
    (g : E → Bool) (sf : SquareFree g) (fixed : Agrees mask g) :
    gain g (source row) ≤ ((blockers mask row).map (loss g)).sum := by
  obtain ⟨⟨⟨_,_⟩,distinct⟩,held⟩ := (by simpa only [validRow,Bool.and_eq_true,decide_eq_true_eq] using ok :
    ((free mask (source row) = true ∧ (!witness (source row)) = true) ∧
    axis (source row) ≠ (transversal row).val) ∧
    (otherEdges (source row) (transversal row)).all witness = true)
  unfold gain
  split_ifs with h
  · obtain ⟨b,hb,absent⟩ := sf _ _ distinct h.2
    have old := List.all_eq_true.mp held b hb
    have mutable : free mask b = true := by
      cases hfree : free mask b with
      | false => have H := fixed b hfree; simp [old,absent] at H
      | true => rfl
    have mem : loss g b ∈ (blockers mask row).map (loss g) :=
      List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,mutable⟩,rfl⟩
    have L := List.single_le_sum (fun (i : ℕ) _ => Nat.zero_le i) _ mem
    rw [show loss g b = 1 by simp [loss,old,absent]] at L
    exact L
  · exact Nat.zero_le _

private theorem post_sound {mask row : ℕ} {v : Books} (ok : validRow mask row = true)
    (g : E → Bool) (sf : SquareFree g) (fixed : Agrees mask g)
    (h : score v.1 (gain g) ≤ score v.2 (loss g)) :
    score (post mask v row).1 (gain g) ≤ score (post mask v row).2 (loss g) := by
  change score (bump _ _ _) _ ≤ score (bumpMany _ _ _) _
  rw [score_bump,score_many]
  exact Nat.add_le_add h (Nat.mul_le_mul_left _ (local_charge ok g sf fixed))

private theorem fold_sound (mask : ℕ) (rows : List ℕ) (v : Books)
    (ok : rows.all (validRow mask) = true) (g : E → Bool) (sf : SquareFree g) (fixed : Agrees mask g)
    (h : score v.1 (gain g) ≤ score v.2 (loss g)) :
    score (rows.foldl (post mask) v).1 (gain g) ≤ score (rows.foldl (post mask) v).2 (loss g) := by
  induction rows generalizing v with
  | nil => exact h
  | cons r rs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ih _ b (post_sound a g sf fixed h)

private theorem weightedCompare (den : ℕ) (v : Books) (g : E → Bool)
    (covers : ∀ e : E, witness e = false → g e = true → den ≤ read v.1 e)
    (balance : score v.1 (gain g) ≤ score v.2 (loss g))
    (cost : (∑ e : E, ((read v.2 e)-den)) < den) : count g ≤ count witness := by
  have lower (e : E) : den*gain g e ≤ (read v.1 e)*gain g e := by
    by_cases h : witness e=false ∧ g e=true
    · simpa only [gain,if_pos h,Nat.mul_one] using covers e h.1 h.2
    · simp [gain,h]
  have upper (e : E) : (read v.2 e)*loss g e ≤ den*loss g e + ((read v.2 e)-den) := by
    unfold loss
    split_ifs <;> simp
    omega
  have L := Finset.sum_le_sum (fun e (_ : e∈(Finset.univ : Finset E)) => lower e)
  have U := Finset.sum_le_sum (fun e (_ : e∈(Finset.univ : Finset E)) => upper e)
  rw [← Finset.mul_sum] at L
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at U
  have total : (∑ e, gain g e) ≤ ∑ e, loss g e := by
    by_contra! no
    have too := Nat.mul_le_mul_left den (Nat.succ_le_of_lt no)
    rw [Nat.mul_succ] at too
    change (∑ e, (read v.1 e)*gain g e) ≤ ∑ e, (read v.2 e)*loss g e at balance
    omega
  have eq (e : E) : (g e).toNat + loss g e = (witness e).toNat + gain g e := by
    cases A : g e <;> cases B : witness e <;> simp [gain,loss,A,B]
  have both := Finset.sum_congr (s₁:=Finset.univ) rfl (fun e _ => eq e)
  simp only [Finset.sum_add_distrib] at both
  unfold count
  omega
theorem mutable_of_new {mask : ℕ} {g : E → Bool} (fixed : Agrees mask g) (e : E)
    (old : witness e = false) (present : g e=true) : free mask e=true := by
  cases F : free mask e with
  | false => exact Bool.noConfusion (present.symm.trans ((fixed e F).trans old))
  | true => rfl

private theorem covers_of_all (mask den : ℕ) (tab : Weights)
    (covers : labels.all (fun e => !(free mask e && !witness e) || decide (den ≤ read tab e))=true)
    (g : E → Bool) (fixed : Agrees mask g) (e : E) (old : witness e=false) (present : g e=true) :
    den ≤ read tab e := by
  have H := List.all_eq_true.mp covers e (labels_eq ▸ List.mem_finRange e)
  simpa only [mutable_of_new fixed e old present,old,Bool.not_false,Bool.and_self,Bool.not_true,
    Bool.false_or,decide_eq_true_eq] using H

private theorem excess_eq (den : ℕ) (tab : Weights) :
    excess den tab = ∑ e : E, (read tab e-den) := by
  rw [excess,labels_eq,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem certificate_sound {mask den : ℕ} {rows : List ℕ} (ok : check mask den rows = true)
    (g : E → Bool) (sf : SquareFree g) (fixed : Agrees mask g) : count g ≤ count witness := by
  let v := audit mask rows
  change ((_ && _) && decide (excess den v.2 < den))=true at ok
  obtain ⟨ab,hbudget⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,covers⟩ := Bool.and_eq_true_iff.mp ab
  have budget := of_decide_eq_true hbudget
  have balance : score v.1 (gain g) ≤ score v.2 (loss g) :=
    fold_sound mask rows (zeroWeights,zeroWeights) valid g sf fixed
      (show score zeroWeights (gain g) ≤ score zeroWeights (loss g) by rw [score_zero,score_zero])
  exact weightedCompare den v g (covers_of_all mask den v.1 covers g fixed) balance
    ((excess_eq den v.2) ▸ budget)
end CubeEight
