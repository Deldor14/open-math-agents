import OMAStatements.S_oeis_a249565

namespace TruncatedSquare
open OMA.S_oeis_a249565

def total (used : List Vertex) (f : Vertex → ℕ) : List Vertex → ℕ
  | [] => 0
  | u :: us => (if u ∈ used then 0 else f u) + total used f us

private theorem fold (l used : List Vertex) (f : Vertex → ℕ) (s : ℕ) :
    (l.filter (fun w => !used.contains w)).foldl (fun t w => t + f w) s =
    s + total used f l := by
  induction l generalizing s with
  | nil => simp [total]
  | cons u us ih =>
    simp only [List.contains_eq_mem] at ih
    by_cases h : u ∈ used <;> simp [total, h, ih, Nat.add_assoc]

theorem recurrence (n : ℕ) (v : Vertex) (used : List Vertex) :
    countFrom (n+1) v used =
    total used (fun w => countFrom n w (w::used)) (neighbors v) := by
  rw [countFrom,fold, Nat.zero_add]

private theorem totalMono (l s t : List Vertex) (f g : Vertex → ℕ)
    (st : ∀ x ∈ s, x ∈ t) (fg : ∀ x, x ∉ t → f x ≤ g x) :
    total t f l ≤ total s g l := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    simp only [total]
    apply Nat.add_le_add _ ih
    split_ifs with a b b
    · rfl
    · exact Nat.zero_le _
    · exact False.elim (a (st u b))
    · exact fg u a

theorem fewer (n : ℕ) (v : Vertex) (s t : List Vertex)
    (st : ∀ x ∈ s, x ∈ t) : countFrom n v t ≤ countFrom n v s := by
  induction n generalizing v s t with
  | zero => rfl
  | succ n ih =>
    rw [recurrence,recurrence]
    apply totalMono _ _ _ _ _ st
    intro w _
    apply ih
    intro x hx
    rcases List.mem_cons.mp hx with e | hx
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons.mpr (.inr (st _ hx))

private theorem totalMap (l used : List Vertex) (f : Vertex → Vertex)
    (inj : Function.Injective f) (g h : Vertex → ℕ) (gh : ∀ x, g (f x) = h x) :
    total (used.map f) g (l.map f) = total used h l := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    have mem : f u ∈ used.map f ↔ u ∈ used := by
      constructor
      · intro h
        obtain ⟨v,hv,e⟩ := List.mem_map.mp h
        exact inj e ▸ hv
      · exact fun h => List.mem_map.mpr ⟨_,h,rfl⟩
    simp [total, mem, ih, gh]

theorem transport (f : Vertex → Vertex) (inj : Function.Injective f)
    (pres : ∀ v, neighbors (f v) = (neighbors v).map f)
    (n : ℕ) (v : Vertex) (used : List Vertex) :
    countFrom n (f v) (used.map f) = countFrom n v used := by
  induction n generalizing v used with
  | zero => rfl
  | succ n ih =>
    rw [recurrence,recurrence,pres]
    apply totalMap _ _ _ inj
    intro x
    exact ih x (x :: used)

def shift (a b : ℤ) (v : Vertex) : Vertex := (a+v.1,b+v.2.1,v.2.2)
def turn (v : Vertex) : Vertex := (-v.2.1,v.1,v.2.2+1)

theorem shiftCount (a b : ℤ) (n v used) :
    countFrom n (shift a b v) (used.map (shift a b)) = countFrom n v used := by
  apply transport
  · rintro ⟨x,y,d⟩ ⟨p,q,e⟩ H
    simpa [shift] using H
  · rintro ⟨x,y,d⟩
    fin_cases d <;> simp [neighbors, shift, Int.add_assoc, Int.sub_eq_add_neg]

theorem turnCount (n v used) :
    countFrom n (turn v) (used.map turn) = countFrom n v used := by
  apply transport
  · rintro ⟨x,y,d⟩ ⟨p,q,e⟩ H
    simp [turn] at H
    exact Prod.ext H.2.1 (Prod.ext H.1 H.2.2)
  · rintro ⟨x,y,d⟩
    fin_cases d <;> norm_num [neighbors,turn, Fin.val_add, Int.sub_eq_add_neg, Int.add_comm] <;> decide

theorem starts (n : ℕ) (v : Vertex) : countFrom n v [v] = a n := by
  obtain ⟨x,y,d⟩ := v
  have move := shiftCount x y n (0,0,d) [(0,0,d)]
  have turn0 := turnCount n (0,0,0) [(0,0,0)]
  have turn1 := turnCount n (0,0,1) [(0,0,1)]
  have turn2 := turnCount n (0,0,2) [(0,0,2)]
  simp [shift] at move
  rw [move]
  fin_cases d
  · rfl
  · exact turn0
  · exact turn1.trans turn0
  · exact turn2.trans (turn1.trans turn0)

private theorem totalMul (l s : List Vertex) (f : Vertex → ℕ) (k : ℕ) :
    total s (fun v => f v*k) l = total s f l*k := by
  induction l with
  | nil => simp [total]
  | cons v l ih => by_cases h : v ∈ s <;> simp [total,h,ih,Nat.add_mul]

theorem splitBound (m n : ℕ) (v : Vertex) (s : List Vertex) (mem : v ∈ s) :
    countFrom (m+n) v s ≤ countFrom m v s * a n := by
  induction m generalizing v s with
  | zero =>
    simp only [Nat.zero_add,countFrom,Nat.one_mul]
    rw [← starts n v]
    exact fewer _ _ _ _ (by simpa using mem)
  | succ m ih =>
    rw [Nat.succ_add,recurrence,recurrence,← totalMul]
    apply totalMono _ _ _ _ _ (fun _ h => h)
    intro w _
    exact ih w _ List.mem_cons_self

theorem submul (m n : ℕ) : a (m+n) ≤ a m * a n :=
  splitBound m n _ _ List.mem_cons_self

private def rank (v : Vertex) : ℤ :=
  3*v.1 + (if v.2.2 = 0 then 2 else if v.2.2 = 2 then 0 else 1)

private def forward (v : Vertex) : Vertex :=
  if v.2.2 = 0 then (v.1+1,v.2.1,2)
  else if v.2.2 = 2 then (v.1,v.2.1,1) else (v.1,v.2.1,0)

private theorem forwardStep (v : Vertex) :
    forward v ∈ neighbors v ∧ rank v < rank (forward v) := by
  obtain ⟨x,y,d⟩ := v
  fin_cases d <;> norm_num [forward,rank,neighbors,Fin.ext_iff,Fin.val_add] <;> omega

private theorem termLe (u : Vertex) (l s : List Vertex) (f : Vertex → ℕ)
    (hu : u ∈ l) (fresh : u ∉ s) : f u ≤ total s f l := by
  induction l with
  | nil => simp at hu
  | cons w ws ih =>
    rcases List.mem_cons.mp hu with eq | hu
    · subst w
      simp [total,fresh]
    · exact (ih hu).trans (Nat.le_add_left _ _)

private theorem positiveFrom (n : ℕ) (v : Vertex) (s : List Vertex)
    (h : ∀ u ∈ s, rank u ≤ rank v) : 0 < countFrom n v s := by
  induction n generalizing v s with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [recurrence]
    obtain ⟨mem,gt⟩ := forwardStep v
    have fresh : forward v ∉ s := fun H => (not_le_of_gt gt) (h _ H)
    apply lt_of_lt_of_le _ (termLe (forward v) _ _ _ mem fresh)
    apply ih
    intro u hu
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq ▸ le_rfl
    · exact (h u hu).trans gt.le

theorem positive (n : ℕ) : 0 < a n :=
  positiveFrom n _ _ (by simp)

end TruncatedSquare
