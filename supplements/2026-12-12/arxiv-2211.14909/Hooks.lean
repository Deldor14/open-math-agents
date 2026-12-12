import TwoExtensions
namespace FixedPoly
open OMA.S_arxiv_2211_14909

def rowRun (s : Shape) : ℕ → Shape
  | 0 => s
  | j+1 => extend (rowRun s j) false

theorem row_tip (s : Shape) (j : ℕ) : tip (rowRun s j) = (tipX s + j,height s) := by
  induction j with
  | zero => simp [rowRun,tip]
  | succ j ih =>
    rw [rowRun,tip_extend]
    have x := congrArg Prod.fst ih
    have y := congrArg Prod.snd ih
    change tipX (rowRun s j) = tipX s + j at x
    change height (rowRun s j) = height s at y
    simp [fresh,x,y,Nat.cast_succ,add_assoc]

theorem row_height (s : Shape) (j : ℕ) : height (rowRun s j)=height s :=
  congrArg Prod.snd (row_tip s j)
theorem row_x (s : Shape) (j : ℕ) : tipX (rowRun s j)=tipX s+j :=
  congrArg Prod.fst (row_tip s j)

private theorem row_sub (s : Shape) (j : ℕ) : s ⊆ rowRun s j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (Finset.subset_insert _ _)

private theorem row_poly {s : Shape} (h : IsPoly s) (j : ℕ) : IsPoly (rowRun s j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact extend_poly ih false

private theorem row_size (s : Shape) (j : ℕ) : (rowRun s j).card=s.card+j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [rowRun,extend,Finset.card_insert_of_notMem (new_cell _),ih]; omega

private theorem row_inj (j : ℕ) {s t : Shape} (e : rowRun s j = rowRun t j) : s=t := by
  induction j with
  | zero => exact e
  | succ j ih =>
    exact ih (congrArg Prod.fst (extend_inj (rowRun s j,false) (rowRun t j,false) e))

/-- After j horizontal extensions, add a new top cell above the original tip. -/
def hook (s : Shape) (j : ℕ) := insert (fresh s true) (rowRun s j)
private theorem apex {s : Shape} {j : ℕ} : fresh s true ∉ rowRun s j := by
  intro mem
  have h := le_height mem
  rw [row_height] at h
  change height s+1 ≤ height s at h
  omega

private theorem hook_tip (s : Shape) (j : ℕ) : tip (hook s j) = fresh s true := by
  have new : fresh s true ∈ hook s j := Finset.mem_insert_self _ _
  have mem := tip_mem ⟨_,new⟩
  rcases Finset.mem_insert.mp mem with e|old
  · exact e
  · have le := le_height new
    have bound := le_height old
    rw [row_height] at bound
    change height (hook s j) ≤ height s at bound
    change height s+1 ≤ height (hook s j) at le
    omega
private theorem hook_erase (s : Shape) (j : ℕ) : (hook s j).erase (fresh s true)=rowRun s j := by
  simp [hook,apex]
private theorem hook_poly {s : Shape} (h : IsPoly s) (j : ℕ) : IsPoly (hook s j) := by
  have adj : grid.Adj (fresh s true) (tip s) := mem_neighbors.mp (by simp [neighbors,fresh,tip])
  exact poly_insert (row_poly h j) (Or.inl (by change 0<height s+1; have := pos_height h; omega))
    (row_sub s j (tip_mem ⟨0,h.1⟩)) adj

theorem hook_inj {s t : Shape} {j k : ℕ} (e : hook s j=hook t k) : s=t ∧ j=k := by
  have z := congrArg tip e
  rw [hook_tip,hook_tip] at z
  have parents : rowRun s j=rowRun t k := by
    rw [← hook_erase s j,e,z,hook_erase]
  have x := congrArg Prod.fst z
  change tipX s=tipX t at x
  have ends := congrArg tipX parents
  rw [row_x,row_x,x] at ends
  have len : j=k := by exact_mod_cast (add_left_cancel ends)
  subst k
  exact ⟨row_inj _ parents,rfl⟩

theorem hook_outside {s t : Shape} {j : ℕ} (pos : 0<j) (b : Bool) : hook s j ≠ extend t b := by
  intro e
  have z := congrArg tip e
  rw [hook_tip,tip_extend] at z
  have parent : rowRun s j=t := by
    rw [← hook_erase s j,e,z,extend,Finset.erase_insert (new_cell b)]
  subst t
  cases b
  · have y := congrArg Prod.snd z
    change height s+1=height (rowRun s j) at y
    rw [row_height] at y
    omega
  · have x := congrArg Prod.fst z
    change tipX s=tipX (rowRun s j) at x
    rw [row_x] at x
    omega

/-- The excluded class at area n+2 contains a distinct hook from every
fixed polyomino of each size 1,...,n. -/
theorem residual_lower (n : ℕ) : (∑ i ∈ Finset.range n, P (i+1)) ≤ (residual n).card := by
  classical
  let D := (Finset.range n).sigma layer
  let f := fun p : (i : ℕ) × Shape => hook p.2 (n-p.1)
  have incl : D.image f ⊆ residual n := by
    intro t ht
    obtain ⟨⟨i,s⟩,hp,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hi,hs⟩ := Finset.mem_sigma.mp hp
    have lt : i<n := Finset.mem_range.mp hi
    obtain ⟨card,poly⟩ := (mem_layer ..).mp hs
    change s.card=i+1 at card
    apply Finset.mem_sdiff.mpr
    constructor
    · apply (mem_layer ..).mpr
      exact ⟨by change (insert (fresh s true) (rowRun s (n-i))).card=_; rw [Finset.card_insert_of_notMem apex,row_size,card]; omega,hook_poly poly _⟩
    · intro im
      obtain ⟨⟨u,b⟩,_,eq⟩ := Finset.mem_image.mp im
      exact hook_outside (s:=s) (t:=u) (j:=n-i) (by omega) b eq.symm
  have inj : Set.InjOn f (D : Set _) := by
    rintro ⟨i,s⟩ hp ⟨j,t⟩ hq e
    obtain ⟨ss,kk⟩ := hook_inj e
    change s=t at ss
    subst t
    have cs := ((mem_layer ..).mp (Finset.mem_sigma.mp hp).2).1
    have ct := ((mem_layer ..).mp (Finset.mem_sigma.mp hq).2).1
    change s.card=i+1 at cs
    change s.card=j+1 at ct
    have ij : i=j := by omega
    subst j
    rfl
  have h := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn inj] at h
  simpa only [D,Finset.card_sigma,number] using h
end FixedPoly
