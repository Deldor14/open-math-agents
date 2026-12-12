import Injection
open private winding cycleCount contractible from OMAStatements.S_arxiv_2109_07875
namespace GridSeam
open SimpleGraph
private def pos {m n} (x : V m n) : ℤ := x.1.val + (x.2.val : ℤ)
private theorem step_sign {m n} {a b : V m n} (h : (C m n).Adj a b) :
    let d := pos b - pos a + ((n+3:ℕ):ℤ)*jump a b
    d=1 ∨ d= -1 := by
  dsimp only
  rcases boxProd_adj.mp h with ⟨hv,he⟩|⟨hc,he⟩
  · have step := pathGraph_adj.mp hv
    simp only [pos,jump,if_neg hv.ne,mul_zero,add_zero,he]
    omega
  · have oneStep : a.2-b.2=1 ∨ b.2-a.2=1 := cycleGraph_adj.mp hc
    have advance (i j : Fin (n+3)) (eq : j=i+1) :
        j.val=i.val+1 ∨ (i.val+1=n+3 ∧ j.val=0) := by
      rw [eq,Fin.val_add,Fin.val_one]
      by_cases small : i.val+1<n+3
      · exact Or.inl (Nat.mod_eq_of_lt small)
      · have top : i.val+1=n+3 := by omega
        exact Or.inr ⟨top,by rw [top,Nat.mod_self]⟩
    simp only [pos,jump,he,if_true,Nat.cast_add,Nat.cast_ofNat]
    rcases oneStep with hh|hh
    · rcases advance _ _ (sub_eq_iff_eq_add'.mp hh) with aa|⟨aa,bb⟩ <;>
        split_ifs <;> simp only [mul_zero,mul_one,mul_neg,add_zero] <;> omega
    · rcases advance _ _ (sub_eq_iff_eq_add'.mp hh) with aa|⟨aa,bb⟩ <;>
        split_ifs <;> simp only [mul_zero,mul_one,mul_neg,add_zero] <;> omega
private def wind {m n} {a b : V m n} (w : (C m n).Walk a b) : ℤ :=
  (w.darts.map (fun d => jump d.fst d.snd)).sum
private theorem walk_even {m n} {a b : V m n} (w : (C m n).Walk a b) :
    Even ((w.length:ℤ) - (pos b-pos a + ((n+3:ℕ):ℤ)*wind w)) := by
  induction w with
  | nil => simp [wind]
  | @cons a b c adj p ih =>
    obtain ⟨z,hz⟩ := ih
    have hw : wind (Walk.cons adj p)=jump a b+wind p := rfl
    rw [Walk.length_cons,Nat.cast_add_one,hw]
    rcases step_sign adj with h|h
    · refine ⟨z,?_⟩; linear_combination hz - h
    · refine ⟨z+1,?_⟩; linear_combination hz - h
theorem contractible_even_length {m n} {x : V m n} (w : (C m n).Walk x x) (h : winding w=0) :
    Even w.length := by
  have hw : wind w=0 := h
  have e := walk_even w
  simp only [sub_self,hw,mul_zero,add_zero,sub_zero] at e
  exact_mod_cast e
theorem zero_on_odd_width {m n : ℕ} (hm : Even m) (hn : Odd (n+3)) :
    contractible m (n+3)=0 := by
  have empty : cylSets m n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro E ⟨x,w,hw,h,_⟩
    have e := contractible_even_length w h
    rw [hw.length_eq] at e
    simp only [Fintype.card_prod,Fintype.card_fin] at e
    exact (Nat.not_even_iff_odd.mpr (hm.add_one.mul hn)) e
  change (cylSets m n).ncard=0
  rw [empty,Set.ncard_empty]
end GridSeam
