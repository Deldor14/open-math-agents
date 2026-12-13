import Density
import Shift
import Targets
import Guard

/-!
Credit: @Deldor14. A density obstruction to coloring by refining sums.
The density argument uses Gabriel Dahia's theorem in Density.lean.
-/
namespace StarSum
open Finset Combinatorics

private theorem on_line {α : Type} {m : ℕ} (l : Line α (Fin m))
    (p : α → ℕ) (u v : α) (h : p v = 0) :
    ∑ i, p (l u i) = (∑ i, p (l v i)) + p u * (univ.filter fun i => l.idxFun i = none).card := by
  classical
  calc
    _ = ∑ i, (p (l v i) + p u * (if l.idxFun i = none then 1 else 0)) := by
      refine sum_congr rfl fun i _ => ?_
      cases e : l.idxFun i <;> simp [Line.coe_apply,e,h]
    _ = _ := by rw [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id]

theorem grid : Grid := by
  classical
  intro k C hC
  let L := Fin (k+1) × Fin (k+1)
  let δ : ℝ := 1 / (4 * C : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  let m := Line.densityTheoremBound (Fintype.card L) δ
  let r := m*k
  refine ⟨r+1,?_⟩
  intro n hn B _ f count
  let g (p : Fin n × Fin n) := (p.1.val + p.2.val, f p)
  obtain ⟨S,hm,agree⟩ := concentrate (show 0 < n by omega) g count
    (fun p q e => congrArg Prod.fst e)
  let W := Fin m → L
  let X (w : W) := ∑ i, (w i).1.val
  let Y (w : W) := ∑ i, (w i).2.val
  have hx (w : W) : X w ≤ r := by
    simpa [r,X] using sum_le_card_nsmul univ (fun i => (w i).1.val) k
      (fun i _ => Nat.le_of_lt_succ (w i).1.isLt)
  have hy (w : W) : Y w ≤ r := by
    simpa [r,Y] using sum_le_card_nsmul univ (fun i => (w i).2.val) k
      (fun i _ => Nat.le_of_lt_succ (w i).2.isLt)
  obtain ⟨a,b,A,hA,inside⟩ := shift (show 0 < n by omega) (show r ≤ n by omega) S hm X Y hx hy
  have dense : δ * (Fintype.card L : ℝ)^m ≤ A.card := by
    have hc : (Fintype.card L)^m ≤ 4*C*A.card := by
      simpa [W,Fintype.card_fun] using hA
    rw [show δ = (1:ℝ)/(4*C) from rfl,div_mul_eq_mul_div,one_mul,
      div_le_iff₀ (by positivity : 0 < (4*C : ℝ)),mul_comm (A.card : ℝ)]
    exact_mod_cast hc
  obtain ⟨l,hl⟩ := Line.exists_of_density L δ hδ m le_rfl A dense
  obtain ⟨P,hP⟩ := Classical.axiomOfChoice (fun z => inside (l z) (hl z))
  let d := (univ.filter fun i => l.idxFun i = none).card
  have hd : 0 < d := by
    obtain ⟨i,hi⟩ := l.proper
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have formula (i j : Fin (k+1)) :
      (P (i,j)).1.val = (P (0,0)).1.val + i.val*d ∧
      (P (i,j)).2.val = (P (0,0)).2.val + j.val*d := by
    have ex : X (l (i,j)) = X (l (0,0)) + i.val*d :=
      on_line l (fun z => z.1.val) (i,j) (0,0) rfl
    have ey : Y (l (i,j)) = Y (l (0,0)) + j.val*d :=
      on_line l (fun z => z.2.val) (i,j) (0,0) rfl
    have t := (hP (i,j)).2
    have o := (hP (0,0)).2
    omega
  let x := fun i => (P (i,0)).1
  let y := fun j => (P (0,j)).2
  have e (i j) : (x i,y j) = P (i,j) :=
    Prod.ext (Fin.ext ((formula i 0).1.trans (formula i j).1.symm))
      (Fin.ext ((formula 0 j).2.trans (formula i j).2.symm))
  refine ⟨x,y,d,hd,fun i => ⟨(formula i 0).1,(formula 0 i).2⟩,?_⟩
  intro i j u v eq
  rw [e,e]
  apply congrArg Prod.snd (agree _ (hP (i,j)).1 _ (hP (u,v)).1 ?_)
  rw [(formula i j).1,(formula i j).2,(formula u v).1,(formula u v).2]
  have z := congrArg (· * d) eq
  simp only [add_mul] at z
  omega

end StarSum

#oma_guard proof StarSum.grid StarSum.Grid
#print axioms StarSum.grid
