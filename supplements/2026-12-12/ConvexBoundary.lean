import OMAStatements.S_mo_382334

/-!
# A boundary bound and the exact convex maximum for MO 382334

This module uses the Left to Solve statement credited to @elviskam518.
The vertical sweep counts each slope class separately before coupling
the two extremal active edges on each side. It does not import a proof
of the unrestricted maximum. The lower bound here uses two interleaved
arcs of parabolas and a local comparison on seven consecutive indices.

* VerticalSweep.Geometry.coupled_boundary gives 2m + 3b + 8 ≤ 8n.
* VerticalSweep.Geometry.coupled_extremal gives b ≤ 4 if m ≥ 4n − 11.
* VerticalSweep.Geometry.Rails.strict_maximum gives the exact maximum
  with every point strictly exposed.
* VerticalSweep.Geometry.Rails.boundary_maximum gives the same answer
  when collinear points along supported sides are allowed.

Here b counts all supported vertices. Subtraction in the formula
(5*n-8)/2 is natural subtraction, also giving zero for n = 0 and n = 1.
-/

namespace VerticalSweep
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def weight (a b : V) : ℤ := if a = b then 2 else if G.Adj a b then 1 else 0
def link (x y : Option V) : ℤ :=
  match x,y with
  | some a, some b => weight G a b
  | _,_ => 0

def credit (x : Option V) : ℤ := if x.isNone then 1 else 0

def cost (a : Option V) : List V → Option V → ℤ
  | [], b => link G a b
  | i::xs, b => link G a (some i) + cost (some i) xs b

def last (a : Option V) : List V → Option V
  | [] => a
  | v::l => last (some v) l

def potential (xs : List V) : ℤ := cost G none xs none

theorem cost_append_left (l : List V) (a b : Option V) (xs : List V) :
    cost G a (l++xs) b = cost G a l none + cost G (last a l) xs b := by
  induction l generalizing a with
  | nil => cases a <;> simp [cost,last,link]
  | cons i l ih => simp only [List.cons_append,cost,last,ih,add_assoc]

theorem cost_append_right (xs r : List V) (a : Option V) :
    cost G a (xs++r) none = cost G a xs r.head? + cost G none r none := by
  induction xs generalizing a with
  | nil => cases r <;> cases a <;> simp [cost,link]
  | cons i l ih => simp only [List.cons_append,cost,ih,add_assoc]

theorem local_change (l r xs ys : List V) :
    potential G (l++ys++r) - potential G (l++xs++r) =
    cost G (last none l) ys r.head? - cost G (last none l) xs r.head? := by
  unfold potential
  rw [List.append_assoc,List.append_assoc,cost_append_left G l none none (ys++r),
      cost_append_left G l none none (xs++r),
      cost_append_right G ys r (last none l),cost_append_right G xs r (last none l)]
  ring

theorem same_origins (a b : Option V) (v : V) (q : ℕ) :
    cost G a (List.replicate (q+1) v) b =
      link G a (some v) + 2*(q:ℤ) + link G (some v) b := by
  induction q generalizing a with
  | zero => simp [cost]
  | succ q ih =>
    rw [List.replicate_succ,cost,ih]
    simp only [link,weight,if_true,Nat.cast_succ]
    ring

theorem incoming (a b : Option V) (i : V) (xs : List V)
    (pair : (i::xs).Pairwise fun u v => weight G u v = 0) :
    cost G a (i::xs) b = link G a (some i) + link G (last (some i) xs) b := by
  induction xs generalizing a i with
  | nil => simp [cost,last]
  | cons j xs ih =>
    obtain ⟨z,tail⟩ := List.pairwise_cons.mp pair
    rw [cost,ih _ _ tail,last]
    have eq : link G (some i) (some j) = 0 := z j (by simp)
    rw [eq,zero_add]

omit [DecidableEq V] in
theorem has_last (i : V) (xs : List V) :
    ∃ j ∈ i::xs, last (some i) xs = some j := by
  induction xs generalizing i with
  | nil => exact ⟨i, by simp, rfl⟩
  | cons j xs ih =>
    obtain ⟨k,h,e⟩ := ih j
    exact ⟨k,List.mem_cons_of_mem _ h,e⟩

theorem weight_symm (a b : V) : weight G a b = weight G b a := by
  unfold weight
  simp only [eq_comm, G.adj_comm]

theorem link_symm (a b : Option V) : link G a b = link G b a := by
  cases a <;> cases b <;> simp only [link]
  exact weight_symm G _ _

theorem link_range (a b : Option V) :
    0 ≤ link G a b ∧ link G a b ≤ 2 := by
  cases a <;> cases b <;> simp [link,weight]
  split_ifs <;> omega

theorem link_side (a : Option V) (v : V) :
    link G a (some v) ≤ 2-2*credit a := by
  cases a with
  | none => simp [link,credit]
  | some u => simpa [credit] using (link_range G (some u) (some v)).2

theorem link_drop (a : Option V) {i v : V} (iv : G.Adj i v) :
    link G a (some i) - link G a (some v) ≤ 1 - credit a := by
  cases a with
  | none => simp [link,credit]
  | some u =>
    by_cases eq : u = i
    · subst u; simp [link,weight,credit,iv.ne,iv]
    · have h : link G (some u) (some i) ≤ 1 := by
        simp only [link,weight,if_neg eq]
        split <;> omega
      have g := (link_range G (some u) (some v)).1
      simp only [credit,Option.isNone_some, Bool.false_eq_true, if_false]
      omega

/-- Minimum saving, depending on which side lists are empty. -/
def saving (a b : Option V) (xs : List V) (q : ℕ) : ℤ :=
  match xs,q with
  | [],0 => 4
  | [],_+1 => if a.isNone || b.isNone then 2 else 0
  | _::_,0 => 2*(credit a + credit b)
  | _::_,_+1 => credit a + credit b

theorem change_bound (a b : Option V) (xs : List V) (v : V) (q : ℕ)
    (pair : xs.Pairwise fun i j => weight G i j = 0)
    (adj : ∀ i ∈ xs, G.Adj i v) :
    2*(q:ℤ) - 4 + saving a b xs q ≤ cost G a (List.replicate q v) b - cost G a xs b := by
  cases xs with
  | nil =>
    cases q with
    | zero => simp [saving]
    | succ q =>
      rw [same_origins,cost,saving]
      have h := (link_range G a (some v)).1
      have g := (link_range G (some v) b).1
      have z := (link_range G a b).2
      have cap : link G a b ≤ 2 - (if a.isNone || b.isNone then 2 else 0) := by
        cases a <;> cases b <;> simp [link] at z ⊢
        assumption
      omega
  | cons i xs =>
    obtain ⟨j,hj,e⟩ := has_last i xs
    rw [incoming G a b i xs pair, e]
    cases q with
    | zero =>
      rw [List.replicate_zero,cost,saving,link_symm G (some j) b]
      have h := link_side G a i
      have g := link_side G b j
      have z := (link_range G a b).1
      omega
    | succ q =>
      rw [same_origins,saving,link_symm G (some j) b,link_symm G (some v) b]
      have h := link_drop G a (adj i (by simp))
      have g := link_drop G b (adj j hj)
      omega

structure Event (V : Type) where
  node : V
  pre : List V
  entering : List V
  post : List V
  leaving : ℕ

namespace Event
variable (e : Event V)
def before : List V := e.pre ++ e.entering ++ e.post
def after : List V := e.pre ++ List.replicate e.leaving e.node ++ e.post
def bonus : ℤ := saving (last none e.pre) e.post.head? e.entering e.leaving

def Legal : Prop :=
  e.entering.Nodup ∧ (∀ i ∈ e.entering, G.Adj i e.node) ∧
  (∀ i j, G.Adj i e.node → G.Adj j e.node → ¬ G.Adj i j)

theorem bound (ok : Legal G e) :
    2*(e.leaving:ℤ) - 4 + e.bonus ≤ potential G e.after - potential G e.before := by
  obtain ⟨nd,adj,tri⟩ := ok
  have pair : e.entering.Pairwise fun i j => weight G i j = 0 := by
    refine nd.pairwise_of_forall_ne ?_
    intro i hi j hj ne
    simp [weight,ne,tri i j (adj i hi) (adj j hj)]
  unfold after before bonus
  rw [local_change]
  exact change_bound G _ _ _ _ _ pair adj

end Event

inductive Trace : List V → List (Event V) → List V → Prop where
  | done (a : List V) : Trace a [] a
  | step {e : Event V} {tail : List (Event V)} {b : List V} :
      Event.Legal G e → Trace e.after tail b → Trace e.before (e::tail) b

theorem telescope {a b : List V} {es : List (Event V)} (ok : Trace G a es b) :
    2*((es.map Event.leaving).sum:ℤ) - 4*(es.length:ℤ) + (es.map Event.bonus).sum ≤
      potential G b - potential G a := by
  induction ok with
  | done => simp
  | @step e tail b legal _ ih =>
    have h := Event.bound G e legal
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,Nat.cast_add]
    omega

theorem sweep_bound (es : List (Event V)) (ok : Trace G [] es []) :
    2*((es.map Event.leaving).sum:ℤ) + (es.map Event.bonus).sum ≤ 4*(es.length:ℤ) := by
  have h := telescope G ok
  omega

section
open OMA.S_mo_382334
noncomputable section
/- Projection to vertical lines. A shear separates tied abscissae before sorting. -/
private def heightAt (a b : Point) (x : ℝ) : ℝ :=
  a.2 + ((x-a.1)/(b.1-a.1))*(b.2-a.2)

private theorem height_left (a b : Point) : heightAt a b a.1 = a.2 := by
  simp [heightAt]

private theorem height_right {a b : Point} (h : a.1 < b.1) : heightAt a b b.1 = b.2 := by
  simp [heightAt, div_self (sub_ne_zero.mpr h.ne')]

private theorem height_segment {a b : Point} {x : ℝ} (l : a.1 < x) (r : x < b.1) :
    (x, heightAt a b x) ∈ openSegment ℝ a b := by
  have pos := sub_pos.mpr (l.trans r)
  let t := (x-a.1)/(b.1-a.1)
  have ht : 0 < t := div_pos (sub_pos.mpr l) pos
  have hu : t < 1 := (div_lt_one pos).mpr (by linarith)
  refine ⟨1-t, t, sub_pos.mpr hu, ht, sub_add_cancel _ _, ?_⟩
  apply Prod.ext
  · have eq : t*(b.1-a.1) = x-a.1 := div_mul_cancel₀ _ pos.ne'
    dsimp
    linarith
  · dsimp [t, heightAt]
    ring

private theorem no_flip {a b c d : Point} {u v : ℝ}
    (apart : Disjoint (openSegment ℝ a b) (openSegment ℝ c d))
    (au : a.1 ≤ u) (cu : c.1 ≤ u) (uv : u ≤ v) (vb : v ≤ b.1) (vd : v ≤ d.1)
    (hu : heightAt a b u ≠ heightAt c d u) (hv : heightAt a b v ≠ heightAt c d v) :
    (heightAt a b u < heightAt c d u ↔ heightAt a b v < heightAt c d v) := by
  let f := fun x => heightAt a b x - heightAt c d x
  have cont : ContinuousOn f (Set.Icc u v) := by
    unfold f heightAt
    fun_prop (disch := first | positivity | linarith)
  have nz : 0 ∉ f '' (Set.Ioo u v) := by
    rintro ⟨x, ⟨l,r⟩, eq⟩
    have e : heightAt a b x = heightAt c d x := sub_eq_zero.mp eq
    apply Set.disjoint_left.mp apart (height_segment (au.trans_lt l) (r.trans_le vb))
    rw [e]
    exact height_segment (cu.trans_lt l) (r.trans_le vd)
  constructor
  · intro l
    by_contra r
    exact nz (intermediate_value_Ioo uv cont
      ⟨sub_neg.mpr l, sub_pos.mpr (lt_of_le_of_ne (not_lt.mp r) hv.symm)⟩)
  · intro r
    by_contra l
    exact nz (intermediate_value_Ioo' uv cont
      ⟨sub_neg.mpr r, sub_pos.mpr (lt_of_le_of_ne (not_lt.mp l) hu.symm)⟩)

end
end
namespace Geometry

open OMA.S_mo_382334
noncomputable section

variable {n : ℕ}

abbrev Edge (n : ℕ) := Fin n × Fin n

structure Layer (G : SimpleGraph (Fin n)) (p : Fin n → Point) : Prop where
  xs : StrictMono fun i => (p i).1
  tri : ∀ i j k, G.Adj i k → G.Adj j k → ¬ G.Adj i j
  clear : ∀ i j k, G.Adj i j → k ≠ i → k ≠ j →
    p k ∉ openSegment ℝ (p i) (p j)
  apart : ∀ i j k l, G.Adj i j → G.Adj k l → (i≠k ∨ j≠l) → (i≠l ∨ j≠k) →
    Disjoint (openSegment ℝ (p i) (p j)) (openSegment ℝ (p k) (p l))

def active (G : SimpleGraph (Fin n)) (i : ℕ) (e : Edge n) : Prop :=
  G.Adj e.1 e.2 ∧ e.1.val < i ∧ i ≤ e.2.val

def cut (p : Fin n → Point) (i : ℕ) : ℝ :=
  if hi : i < n then
    if hp : 0 < i then ((p ⟨i-1, by omega⟩).1 + (p ⟨i,hi⟩).1)/2 else (p ⟨i,hi⟩).1-1
  else if h : 0 < n then (p ⟨n-1, by omega⟩).1 + 1 else 0

def ht (p : Fin n → Point) (x : ℝ) (e : Edge n) :=
  heightAt (p e.1) (p e.2) x

def row (G : SimpleGraph (Fin n)) (p : Fin n → Point) (i : ℕ) : List (Edge n) := by
  classical
  exact ((Finset.univ.filter (active G i)).toList).mergeSort
    (fun e f => decide (ht p (cut p i) e ≤ ht p (cut p i) f))

variable {H : SimpleGraph (Fin n)} {p : Fin n → Point}

theorem mem_row {i : ℕ} {e : Edge n} : e ∈ row H p i ↔ active H i e := by
  classical
  rw [row,List.mem_mergeSort]
  simp

theorem row_nodup (H : SimpleGraph (Fin n)) (p : Fin n → Point) (i : ℕ) :
    (row H p i).Nodup := by
  unfold row
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem row_sorted (H : SimpleGraph (Fin n)) (p : Fin n → Point) (i : ℕ) :
    (row H p i).Pairwise (fun e f => ht p (cut p i) e ≤ ht p (cut p i) f) := by
  unfold row
  refine List.Pairwise.imp ?_ (List.pairwise_mergeSort
    (le := fun e f : Edge n => decide (ht p (cut p i) e ≤ ht p (cut p i) f))
    ?_ ?_ _)
  · intro a b h; exact of_decide_eq_true h
  · intro a b c h k
    exact decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true k))
  · intro a b
    simpa using le_total (ht p (cut p i) a) (ht p (cut p i) b)

theorem cut_inside (L : Layer H p) {i : ℕ} {e : Edge n} (h : active H i e) :
    (p e.1).1 < cut p i ∧ cut p i < (p e.2).1 := by
  obtain ⟨_,l,r⟩ := h
  have hi : i < n := by omega
  have hp : 0 < i := by omega
  let a : Fin n := ⟨i-1,by omega⟩
  let b : Fin n := ⟨i,hi⟩
  have ab : (p a).1 < (p b).1 := L.xs (show a < b from by change i-1 < i; omega)
  have va : (p e.1).1 ≤ (p a).1 := L.xs.monotone (show e.1 ≤ a from by change e.1.val ≤ i-1; omega)
  have vb : (p b).1 ≤ (p e.2).1 := L.xs.monotone (show b ≤ e.2 from by unfold b; omega)
  simp only [cut,hi,hp,dite_true]
  change (p e.1).1 < ((p a).1 + (p b).1)/2 ∧ ((p a).1 + (p b).1)/2 < (p e.2).1
  constructor <;> linarith

theorem disjoint (L : Layer H p) {i : ℕ} {e f : Edge n}
    (he : active H i e) (hf : active H i f) (ne : e ≠ f) :
    Disjoint (openSegment ℝ (p e.1) (p e.2)) (openSegment ℝ (p f.1) (p f.2)) := by
  apply L.apart _ _ _ _ he.1 hf.1
  · by_contra! h
    exact ne (Prod.ext h.1 h.2)
  · left
    intro eq
    have := he.2.1
    have := hf.2.2
    omega

theorem at_cut_ne (L : Layer H p) {i : ℕ} {e f : Edge n}
    (he : active H i e) (hf : active H i f) (ne : e ≠ f) :
    ht p (cut p i) e ≠ ht p (cut p i) f := by
  intro eq
  have a := cut_inside L he
  have b := cut_inside L hf
  apply Set.disjoint_left.mp (disjoint L he hf ne) (height_segment a.1 a.2)
  unfold ht at eq
  rw [eq]
  exact height_segment b.1 b.2

theorem order_at (L : Layer H p) (i : ℕ) (x : ℝ)
    (between : ∀ e, active H i e → (p e.1).1 ≤ x ∧ x ≤ (p e.2).1) :
    (row H p i).Pairwise (fun e f => ht p x e ≤ ht p x f) := by
  apply (row_sorted H p i).imp_of_mem
  intro e f he hf ef
  by_contra! lt
  have ne : e ≠ f := by intro eq; subst f; exact lt_irrefl _ lt
  have a := mem_row.mp he
  have b := mem_row.mp hf
  have nc := at_cut_ne L a b ne
  have sep := disjoint L a b ne
  have ce := cut_inside L a
  have cf := cut_inside L b
  have xe := between e a
  have xf := between f b
  rcases le_total (cut p i) x with first|second
  · have eq := no_flip sep ce.1.le cf.1.le first xe.2 xf.2 nc lt.ne'
    exact lt.not_ge (eq.mp (lt_of_le_of_ne ef nc)).le
  · have eq := no_flip sep xe.1 xf.1 second ce.2.le cf.2.le lt.ne' nc
    exact lt.not_ge (eq.mpr (lt_of_le_of_ne ef nc)).le

theorem three_parts {α : Type} (f : α → ℝ) (ls : List α) (y : ℝ)
    (sorted : ls.Pairwise (fun i j => f i ≤ f j)) :
    ls = ls.filter (fun e => decide (f e < y)) ++ ls.filter (fun e => decide (f e = y)) ++
      ls.filter (fun e => decide (y < f e)) := by
  induction ls with
  | nil => simp
  | cons a t ih =>
    obtain ⟨le,st⟩ := List.pairwise_cons.mp sorted
    have split := ih st
    rcases lt_trichotomy (f a) y with lo|eq|hi
    · simp only [List.filter_cons,lo,lo.ne,lo.not_gt,decide_true,decide_false,if_true,
        Bool.false_eq_true,if_false,List.cons_append]
      exact congrArg (List.cons a) split
    · have h : t.filter (fun e => decide (f e < y)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        simp [not_lt.mpr (eq ▸ le e he : y ≤ f e)]
      rw [h] at split
      simp only [List.filter_cons,eq,lt_self_iff_false,decide_true,decide_false,if_true,
        Bool.false_eq_true,if_false,h,List.nil_append,List.cons_append] at split ⊢
      exact congrArg (List.cons a) split
    · have h : t.filter (fun e => decide (f e < y)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        simp [(hi.trans_le (le e he)).not_gt]
      have g : t.filter (fun e => decide (f e = y)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        simp [(hi.trans_le (le e he)).ne']
      rw [h,g] at split
      simp only [List.filter_cons,hi,hi.ne',hi.not_gt,decide_true,decide_false,if_true,
        Bool.false_eq_true,if_false,h,g,List.nil_append] at split ⊢
      exact congrArg (List.cons a) split

def atV (p : Fin n → Point) (v : Fin n) (e : Edge n) : ℝ := ht p (p v).1 e

theorem near_bounds {i : ℕ} {v : Fin n} {e : Edge n}
    (hi : i = v.val ∨ i = v.val+1) (h : active H i e) :
    e.1 ≤ v ∧ v ≤ e.2 ∧ e.1 < e.2 := by
  obtain ⟨_,l,r⟩ := h
  omega

theorem row_at (L : Layer H p) {i : ℕ} {v : Fin n}
    (hi : i = v.val ∨ i = v.val+1) :
    (row H p i).Pairwise (fun e f => atV p v e ≤ atV p v f) := by
  apply order_at L
  intro e h
  obtain ⟨l,r,_⟩ := near_bounds hi h
  exact ⟨L.xs.monotone l,L.xs.monotone r⟩

theorem hitting (L : Layer H p) {i : ℕ} {v : Fin n} {e : Edge n}
    (hi : i = v.val ∨ i = v.val+1) (h : active H i e) :
    atV p v e = (p v).2 ↔ e.1 = v ∨ e.2 = v := by
  obtain ⟨l,r,lt⟩ := near_bounds hi h
  unfold atV ht
  constructor
  · intro eq
    by_contra! ne
    have m := height_segment (L.xs (lt_of_le_of_ne l ne.1)) (L.xs (lt_of_le_of_ne r ne.2.symm))
    rw [eq] at m
    exact L.clear e.1 e.2 v h.1 ne.1.symm ne.2.symm m
  · rintro (eq|eq)
    · rw [← eq, height_left]
    · rw [← eq, height_right (L.xs lt)]

theorem unaltered (L : Layer H p) (v : Fin n) (s : ℝ → Bool) (hs : s (p v).2 = false) :
    (row H p v.val).filter (fun e => s (atV p v e)) =
      (row H p (v.val+1)).filter (fun e => s (atV p v e)) := by
  let keep := fun e => s (atV p v e)
  have both : ∀ {i : ℕ}, i = v.val ∨ i = v.val+1 → ∀ e : Edge n,
      e ∈ (row H p i).filter keep →
      H.Adj e.1 e.2 ∧ e.1 < v ∧ v < e.2 ∧ keep e = true := by
    intro i hi e mem
    obtain ⟨m,y⟩ := List.mem_filter.mp mem
    have a := mem_row.mp m
    have ne : ¬(e.1 = v ∨ e.2 = v) := by
      intro q
      have z := (hitting L hi a).mpr q
      simp [keep,z,hs] at y
    obtain ⟨l,r,_⟩ := near_bounds hi a
    exact ⟨a.1,lt_of_le_of_ne l (fun e => ne (.inl e)),
      lt_of_le_of_ne r (fun e => ne (.inr e.symm)),y⟩
  have conv : ∀ {i : ℕ}, i = v.val ∨ i = v.val+1 → ∀ e : Edge n,
      H.Adj e.1 e.2 ∧ e.1 < v ∧ v < e.2 ∧ keep e = true → e ∈ (row H p i).filter keep := by
    rintro i hi e ⟨a,l,r,k⟩
    exact List.mem_filter.mpr ⟨mem_row.mpr ⟨a,by omega,by omega⟩,k⟩
  have a : v.val = v.val ∨ v.val = v.val+1 := .inl rfl
  have b : v.val+1 = v.val ∨ v.val+1 = v.val+1 := .inr rfl
  refine List.Perm.eq_of_pairwise ?_ ((row_at L (v:=v) a).filter keep)
    ((row_at L (v:=v) b).filter keep) ?_
  · intro e f he hf ef fe
    by_contra ne
    obtain ⟨_,l,r,_⟩ := both a e he
    obtain ⟨_,l',r',_⟩ := both b f hf
    have ae := mem_row.mp (List.mem_filter.mp he).1
    have af := mem_row.mp (List.mem_filter.mp (conv a f (both b f hf))).1
    apply Set.disjoint_left.mp (disjoint L ae af ne) (height_segment (L.xs l) (L.xs r))
    have y := le_antisymm ef fe
    unfold atV ht at y
    rw [y]
    exact height_segment (L.xs l') (L.xs r')
  · exact (List.perm_ext_iff_of_nodup ((row_nodup H p _).filter keep)
      ((row_nodup H p _).filter keep)).mpr
      (fun e => ⟨fun h => conv b e (both a e h), fun h => conv a e (both b e h)⟩)

def middle (H : SimpleGraph (Fin n)) (p : Fin n → Point) (v : Fin n) (i : ℕ) :=
  (row H p i).filter fun e => decide (atV p v e = (p v).2)

def lower (H : SimpleGraph (Fin n)) (p : Fin n → Point) (v : Fin n) (i : ℕ) :=
  (row H p i).filter fun e => decide (atV p v e < (p v).2)

def upper (H : SimpleGraph (Fin n)) (p : Fin n → Point) (v : Fin n) (i : ℕ) :=
  (row H p i).filter fun e => decide ((p v).2 < atV p v e)

def occur (H : SimpleGraph (Fin n)) (p : Fin n → Point) (v : Fin n) : Event (Fin n) where
  node := v
  pre := (lower H p v v.val).map Prod.fst
  entering := (middle H p v v.val).map Prod.fst
  post := (upper H p v v.val).map Prod.fst
  leaving := (middle H p v (v.val+1)).length

def origins (H : SimpleGraph (Fin n)) (p : Fin n → Point) (k : ℕ) :=
  (row H p k).map Prod.fst

theorem enter_iff (L : Layer H p) {e : Edge n} {v : Fin n} :
    e ∈ middle H p v v.val ↔ H.Adj e.1 v ∧ e.1 < v ∧ e.2 = v := by
  simp only [middle,List.mem_filter,mem_row,decide_eq_true_eq]
  constructor
  · rintro ⟨a,y⟩
    have e2 := ((hitting L (.inl rfl) a).mp y).resolve_left
      (show e.1 ≠ v from (show e.1 < v from a.2.1).ne)
    exact ⟨e2 ▸ a.1, a.2.1, e2⟩
  · rintro ⟨adj,lt,eq⟩
    have a : active H v.val e := ⟨eq.symm ▸ adj,lt,by rw [eq]⟩
    exact ⟨a,(hitting L (.inl rfl) a).mpr (.inr eq)⟩

theorem leave_iff (L : Layer H p) {e : Edge n} {v : Fin n} :
    e ∈ middle H p v (v.val+1) ↔ H.Adj v e.2 ∧ v < e.2 ∧ e.1 = v := by
  simp only [middle,List.mem_filter,mem_row,decide_eq_true_eq]
  constructor
  · rintro ⟨a,y⟩
    have e1 := ((hitting L (.inr rfl) a).mp y).resolve_right
      (show e.2 ≠ v from (show v < e.2 from a.2.2).ne')
    exact ⟨e1 ▸ a.1, a.2.2, e1⟩
  · rintro ⟨adj,lt,eq⟩
    have a : active H (v.val+1) e := ⟨eq.symm ▸ adj,by rw [eq]; omega,lt⟩
    exact ⟨a,(hitting L (.inr rfl) a).mpr (.inl eq)⟩

theorem legal_event (L : Layer H p) (v : Fin n) : Event.Legal H (occur H p v) := by
  refine ⟨?_,?_,fun i j => L.tri i j v⟩
  · refine List.Nodup.map_on ?_ ((row_nodup H p v.val).filter _)
    intro e he f hf eq
    exact Prod.ext eq (((enter_iff L).mp he).2.2.trans ((enter_iff L).mp hf).2.2.symm)
  · intro j hj
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hj
    exact ((enter_iff L).mp he).1

theorem row_parts (L : Layer H p) {i : ℕ} {v : Fin n} (hi : i=v.val ∨ i=v.val+1) :
    row H p i = lower H p v i ++ middle H p v i ++ upper H p v i :=
  three_parts (atV p v) _ (p v).2 (row_at L hi)

theorem before_eq (L : Layer H p) (v : Fin n) :
    (occur H p v).before = origins H p v.val := by
  unfold origins
  rw [row_parts L (v:=v) (.inl rfl),List.map_append,List.map_append]
  rfl

theorem after_eq (L : Layer H p) (v : Fin n) :
    (occur H p v).after = origins H p (v.val+1) := by
  have lo : lower H p v v.val = lower H p v (v.val+1) :=
    unaltered L v (fun z => decide (z < (p v).2)) (by simp)
  have hi : upper H p v v.val = upper H p v (v.val+1) :=
    unaltered L v (fun z => decide ((p v).2 < z)) (by simp)
  have eq : (middle H p v (v.val+1)).map Prod.fst =
      List.replicate (middle H p v (v.val+1)).length v :=
    List.map_eq_replicate_iff.mpr (fun _ he => ((leave_iff L).mp he).2.2)
  unfold origins
  rw [row_parts L (v:=v) (.inr rfl),List.map_append,List.map_append,← lo,← hi,eq]
  rfl

theorem origins_empty (H : SimpleGraph (Fin n)) (p : Fin n → Point) {k : ℕ}
    (h : k = 0 ∨ k = n) : origins H p k = [] := by
  have empty : row H p k = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨_,l,r⟩ := mem_row.mp he
    omega
  simp [origins,empty]

def events (H : SimpleGraph (Fin n)) (p : Fin n → Point) :=
  (List.finRange n).map (occur H p)

theorem trace_aux (L : Layer H p) (vs : List (Fin n)) (k : ℕ)
    (seq : vs.map Fin.val = List.range' k vs.length) :
    Trace H (origins H p k) (vs.map (occur H p)) (origins H p (k + vs.length)) := by
  induction vs generalizing k with
  | nil => simp; exact .done _
  | cons v vs ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at seq
    obtain ⟨rfl,seq⟩ := seq
    have step := ih (v.val+1) seq
    rw [← after_eq L] at step
    rw [List.map_cons,List.length_cons,← before_eq L,
      show v.val + (vs.length+1) = v.val+1+vs.length by omega]
    exact .step (legal_event L v) step

theorem trace (L : Layer H p) : Trace H [] (events H p) [] := by
  have seq : (List.finRange n).map Fin.val = List.range' 0 (List.finRange n).length := by
    apply List.ext_getElem
    · simp
    · intro i h j; simp
  have h := trace_aux L _ 0 seq
  rw [List.length_finRange, zero_add, origins_empty H p (.inl rfl),
    origins_empty H p (.inr rfl)] at h
  exact h

theorem leaving_count (L : Layer H p) [DecidableRel H.Adj] (v : Fin n) :
    (occur H p v).leaving =
      ∑ j : Fin n, if v < j ∧ H.Adj v j then 1 else 0 := by
  let m := middle H p v (v.val+1)
  have dn : (m.map Prod.snd).Nodup := by
    refine List.Nodup.map_on ?_ ((row_nodup H p (v.val+1)).filter _)
    intro e he f hf eq
    exact Prod.ext (((leave_iff L).mp he).2.2.trans ((leave_iff L).mp hf).2.2.symm) eq
  have eq : (m.map Prod.snd).toFinset = Finset.univ.filter (fun j => v < j ∧ H.Adj v j) := by
    ext j
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨e,he,rfl⟩
      obtain ⟨a,b,_⟩ := (leave_iff L).mp he
      exact ⟨b,a⟩
    · rintro ⟨lt,a⟩
      exact ⟨(v,j),(leave_iff L).mpr ⟨a,lt,rfl⟩,rfl⟩
  have count := Finset.natCast_card_filter (R := ℕ) (fun j => v < j ∧ H.Adj v j) Finset.univ
  rw [Nat.cast_id, ← eq, List.toFinset_card_of_nodup dn, List.length_map] at count
  exact count

theorem upper_pairs [DecidableRel H.Adj] :
    (Finset.univ.filter (fun e : Edge n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card =
      H.edgeFinset.card := by
  refine Finset.card_bij (fun e _ => s(e.1,e.2)) ?_ ?_ ?_
  · intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp he).2.2
  · intro a ha b hb eq
    have la := (Finset.mem_filter.mp ha).2.1
    have lb := (Finset.mem_filter.mp hb).2.1
    rcases Sym2.eq_iff.mp eq with ⟨x,y⟩|⟨x,y⟩
    · exact Prod.ext x y
    · rw [x,y] at la
      exact (lt_asymm la lb).elim
  · intro e
    induction e using Sym2.ind with
    | _ i j =>
      intro he
      have a : H.Adj i j := SimpleGraph.mem_edgeFinset.mp he
      rcases a.ne.lt_or_gt with lt|lt
      · exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,a⟩,rfl⟩
      · exact ⟨(j,i), Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,a.symm⟩, Sym2.eq_swap⟩

theorem total_edges (L : Layer H p) [DecidableRel H.Adj] :
    ((events H p).map Event.leaving).sum = H.edgeFinset.card := by
  have count := Finset.natCast_card_filter (R:=ℕ)
    (fun e : Edge n => e.1 < e.2 ∧ H.Adj e.1 e.2) Finset.univ
  rw [Nat.cast_id, upper_pairs, Fintype.sum_prod_type] at count
  unfold events
  rw [List.map_map, ← Fin.sum_univ_def, count]
  exact Finset.sum_congr rfl fun v _ => leaving_count L v

def positive (a b : Point) : Prop := 0 < slopeProduct a b

theorem slope_symm (a b : Point) : slopeProduct a b = slopeProduct b a := by
  unfold slopeProduct
  ring

def signGraph (H : SimpleGraph (Fin n)) (p : Fin n → Point) (s : Prop) : SimpleGraph (Fin n) where
  Adj i j := H.Adj i j ∧ (positive (p i) (p j) ↔ s)
  symm := ⟨by
    rintro i j ⟨e,h⟩
    exact ⟨e.symm, by simpa only [positive,slope_symm (p j) (p i)] using h⟩⟩
  loopless := ⟨by rintro i ⟨e,_⟩; exact e.ne rfl⟩

theorem signs_equal {s : Prop} (ok : admissible H p) {i j k l : Fin n}
    (a : (signGraph H p s).Adj i j) (b : (signGraph H p s).Adj k l) :
    sameSlopeSign (p i) (p j) (p k) (p l) := by
  by_cases hs : s
  · exact mul_pos (a.2.mpr hs) (b.2.mpr hs)
  · have x := lt_of_le_of_ne (not_lt.mp (mt a.2.mp hs)) (ok.2.1 i j a.1)
    have y := lt_of_le_of_ne (not_lt.mp (mt b.2.mp hs)) (ok.2.1 k l b.1)
    exact mul_pos_of_neg_of_neg x y

theorem sign_layer (ok : admissible H p) (xs : StrictMono fun i => (p i).1) (s : Prop) :
    Layer (signGraph H p s) p := by
  refine ⟨xs,?_,?_,?_⟩
  · intro i j k ik jk ij
    exact ok.2.2.2.2 i j k ij.1 jk.1 ik.1.symm
      ⟨signs_equal ok ij jk, signs_equal ok ij ik.symm⟩
  · intro i j k e
    exact ok.2.2.1 i j k e.1
  · intro i j k l e f a b
    exact ok.2.2.2.1 i j k l e.1 f.1 a b (signs_equal ok e f)

theorem split_card (H : SimpleGraph (Fin n)) (p : Fin n → Point) :
    (signGraph H p True).edgeSet.ncard + (signGraph H p False).edgeSet.ncard =
      H.edgeSet.ncard := by
  have split : (signGraph H p True).edgeSet ∪ (signGraph H p False).edgeSet = H.edgeSet := by
    ext z
    induction z using Sym2.ind with
    | _ i j =>
      simp only [Set.mem_union,SimpleGraph.mem_edgeSet]
      change (H.Adj i j ∧ (positive (p i) (p j) ↔ True)) ∨
        (H.Adj i j ∧ (positive (p i) (p j) ↔ False)) ↔ H.Adj i j
      tauto
  have apart : Disjoint (signGraph H p True).edgeSet (signGraph H p False).edgeSet := by
    apply Set.disjoint_left.mpr
    intro z
    induction z using Sym2.ind with
    | _ i j =>
      intro a b
      exact b.2.mp (a.2.mpr trivial)
  rw [← Set.ncard_union_eq apart,split]

theorem start_end (L : Layer H p) {l r : Fin n}
    (left : ∀ i, l ≤ i) (right : ∀ i, i ≤ r) :
    (occur H p l).before = [] ∧ (occur H p r).after = [] := by
  have hn := l.isLt
  have a := left ⟨0, by omega⟩
  have b := right ⟨n-1, by omega⟩
  have le : l.val ≤ 0 := a
  have ge : n-1 ≤ r.val := b
  rw [before_eq L,after_eq L]
  exact ⟨origins_empty _ _ (.inl (by omega)),origins_empty _ _ (.inr (by omega))⟩

/- A horizontal shear removes ties in the abscissae without changing any
edge sign, collinearity or segment incidence. -/
open Filter Topology

def shear (t : ℝ) (a : Point) : Point := (a.1 + t*a.2, a.2)

theorem shear_inj (t : ℝ) : Function.Injective (shear t) := by
  intro a b h
  have y : a.2 = b.2 := by exact (congrArg Prod.snd h : (shear t a).2 = (shear t b).2)
  have x : a.1+t*a.2 = b.1+t*b.2 := congrArg Prod.fst h
  rw [y] at x
  exact Prod.ext (add_right_cancel x) y

theorem shear_segment (t : ℝ) (a b : Point) :
    openSegment ℝ (shear t a) (shear t b) = shear t '' openSegment ℝ a b := by
  have mix (r s : ℝ) : shear t (r • a + s • b) = r • shear t a + s • shear t b := by
    apply Prod.ext <;> dsimp [shear]; ring
  ext x
  constructor
  · rintro ⟨r,s,hr,hs,h,rfl⟩
    exact ⟨_,⟨r,s,hr,hs,h,rfl⟩,mix r s⟩
  · rintro ⟨y,⟨r,s,hr,hs,h,rfl⟩,rfl⟩
    exact ⟨r,s,hr,hs,h,(mix r s).symm⟩

theorem shear_good (ok : admissible H p) (t : ℝ)
    (keep : ∀ i j, H.Adj i j → 0 < slopeProduct (p i) (p j) *
      slopeProduct (shear t (p i)) (shear t (p j))) :
    admissible H (shear t ∘ p) := by
  have sign : ∀ i j k l, H.Adj i j → H.Adj k l →
      sameSlopeSign (shear t (p i)) (shear t (p j)) (shear t (p k)) (shear t (p l)) →
      sameSlopeSign (p i) (p j) (p k) (p l) := by
    intro i j k l ij kl h
    have h' := mul_pos (keep i j ij) (keep k l kl)
    rw [mul_mul_mul_comm] at h'
    exact pos_of_mul_pos_left h' (le_of_lt h)
  refine ⟨(shear_inj t).comp ok.1,?_,?_,?_,?_⟩
  · intro i j e
    exact right_ne_zero_of_mul (keep i j e).ne'
  · intro i j k e ki kj mem
    simp only [Function.comp_apply,shear_segment] at mem
    obtain ⟨y,hy,eq⟩ := mem
    exact ok.2.2.1 i j k e ki kj ((shear_inj t eq) ▸ hy)
  · intro i j k l ij kl a b same
    have dis := ok.2.2.2.1 i j k l ij kl a b (sign i j k l ij kl same)
    simp only [Function.comp_apply,shear_segment]
    exact Set.disjoint_image_of_injective (shear_inj t) dis
  · intro i j k ij jk ki bad
    exact ok.2.2.2.2 i j k ij jk ki
      ⟨sign i j j k ij jk bad.1, sign i j k i ij ki bad.2⟩

theorem generic_shear (ok : admissible H p) :
    ∃ t, admissible H (shear t ∘ p) ∧ Function.Injective (fun i => (shear t (p i)).1) := by
  have P : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, H.Adj i j →
      0 < slopeProduct (p i) (p j) * slopeProduct (shear t (p i)) (shear t (p j)) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases ij : H.Adj i j
    · let f := fun t => slopeProduct (p i) (p j) * slopeProduct (shear t (p i)) (shear t (p j))
      have c : Continuous f := by unfold f slopeProduct shear; fun_prop
      have z : 0 < f 0 := by
        have zero (a : Point) : shear 0 a = a := by simp [shear]
        simp only [f,zero]
        exact mul_self_pos.mpr (ok.2.1 i j ij)
      filter_upwards [c.continuousAt.eventually (eventually_gt_nhds z)] with t ht _
      exact ht
    · exact Eventually.of_forall fun _ h => (ij h).elim
  have Q : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, (p i).1 < (p j).1 →
      (shear t (p i)).1 < (shear t (p j)).1 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases ij : (p i).1 < (p j).1
    · let f := fun t => (shear t (p j)).1 - (shear t (p i)).1
      have c : Continuous f := by unfold f shear; fun_prop
      have z : 0 < f 0 := by simpa [f,shear] using sub_pos.mpr ij
      filter_upwards [c.continuousAt.eventually (eventually_gt_nhds z)] with t ht _
      exact sub_pos.mp ht
    · exact Eventually.of_forall fun _ h => (ij h).elim
  have S : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,sign,order⟩ := (S.and ((P.and Q).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t, shear_good ok t sign, ?_⟩
  intro i j h
  change (shear t (p i)).1 = (shear t (p j)).1 at h
  rcases lt_trichotomy (p i).1 (p j).1 with l|e|r
  · exact ((order i j l).ne h).elim
  · dsimp [shear] at h
    rw [e] at h
    exact ok.1 (Prod.ext e (mul_left_cancel₀ ht.ne' (add_left_cancel h)))
  · exact ((order j i r).ne h.symm).elim

theorem relabel (ok : admissible H p) (e : Equiv.Perm (Fin n)) :
    admissible (H.comap e) (p ∘ e) := by
  obtain ⟨inj,strict,clear,apart,tri⟩ := ok
  refine ⟨inj.comp e.injective,?_,?_,?_,?_⟩
  · intro i j h; exact strict _ _ h
  · intro i j k h ki kj; exact clear _ _ _ h (e.injective.ne ki) (e.injective.ne kj)
  · intro i j k l ij kl ne nr sign
    exact apart _ _ _ _ ij kl (ne.imp e.injective.ne e.injective.ne)
      (nr.imp e.injective.ne e.injective.ne) sign
  · intro i j k ij jk ki; exact tri _ _ _ ij jk ki

end

noncomputable section

/-! Boundary penalty in a two-slope drawing. A point lying on a supporting
line counts even if it is in the relative interior of a side. -/
variable {n : ℕ} {H : SimpleGraph (Fin n)} {p : Fin n → Point}

def OnBoundary (p : Fin n → Point) (v : Fin n) : Prop :=
  ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i, a*(p i).1 + b*(p i).2 ≤ a*(p v).1 + b*(p v).2

def boundary (p : Fin n → Point) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (OnBoundary p)

theorem mem_boundary {v : Fin n} : v ∈ boundary p ↔ OnBoundary p v := by
  classical
  simp [boundary]

theorem affine_interpolate {a b s : ℝ} {x y z : Point}
    (le : a*x.1 + b*x.2 ≤ s) (ge : a*y.1 + b*y.2 ≤ s)
    (seg : z ∈ openSegment ℝ x y) : a*z.1 + b*z.2 ≤ s := by
  obtain ⟨r,t,hr,ht,sum,rfl⟩ := seg
  have bound := add_le_add (mul_le_mul_of_nonneg_left le hr.le)
    (mul_le_mul_of_nonneg_left ge ht.le)
  rw [← add_mul,sum,one_mul] at bound
  dsimp
  linarith only [bound]


theorem sides (hn : 2 ≤ n) : ∃ l r : Fin n, l ≠ r ∧ (∀ i, l ≤ i) ∧ (∀ i, i ≤ r) := by
  refine ⟨⟨0,by omega⟩,⟨n-1,by omega⟩,?_,?_,?_⟩
  · intro h; have z : 0 = n-1 := congrArg Fin.val h; omega
  · intro i; exact Nat.zero_le _
  · intro i; change i.val ≤ n-1; omega


theorem boundary_shear (p : Fin n → Point) (t : ℝ) :
    (boundary p).card ≤ (boundary (shear t ∘ p)).card := by
  apply Finset.card_le_card
  intro v hv
  obtain ⟨a,b,ne,le⟩ := mem_boundary.mp hv
  refine mem_boundary.mpr ⟨a,b-a*t,?_,?_⟩
  · by_cases h : a = 0
    · right; simpa [h] using ne.resolve_left (by simp [h])
    · exact .inl h
  · intro j
    dsimp [shear]
    linarith only [le j]

theorem boundary_relabel (p : Fin n → Point) (e : Equiv.Perm (Fin n)) :
    (boundary p).card ≤ (boundary (p ∘ e)).card := by
  apply Finset.card_le_card_of_injOn e.symm _ e.symm.injective.injOn
  intro i hi
  obtain ⟨a,b,ne,le⟩ := mem_boundary.mp hi
  apply mem_boundary.mpr
  refine ⟨a,b,ne,?_⟩
  intro j
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using le (e j)


/-! Couple the two sweeps at their top and bottom positions.
A disagreement of two origins is worth a unit of potential. -/
abbrev Ev (n : ℕ) := Event (Fin n)

def rim (up : Bool) (xs : List (Fin n)) : Option (Fin n) :=
  if up then xs.getLast? else xs.head?

def outside (up : Bool) (e : Ev n) : Bool :=
  if up then e.post.isEmpty else e.pre.isEmpty

def incomingFee (e : Ev n) : ℤ :=
  if e.entering.isEmpty && !e.before.isEmpty then 1 else 0

def outgoingFee (e : Ev n) : ℤ := if e.leaving = 0 then 1 else 0

def price (up : Bool) (e : Ev n) : ℤ :=
  if outside up e then 1 + incomingFee e + outgoingFee e else 0

def common (up : Bool) (a b : Ev n) : ℤ :=
  if outside up a && outside up b then 1 else 0

def mismatch (up : Bool) (x y : List (Fin n)) : ℤ :=
  if rim up x = rim up y ∧ rim up x ≠ none then 0 else 1

theorem last_live (a : Option (Fin n)) (v : Fin n) (xs : List (Fin n)) :
    (last a (v::xs)).isNone = false := by
  obtain ⟨j,_,e⟩ := has_last v xs
  simp [last,e]

theorem price_bound (e : Ev n) : price false e + price true e ≤ e.bonus := by
  obtain ⟨v,l,m,r,q⟩ := e
  cases l <;> cases m <;> cases r <;> cases q <;>
    simp [price,outside,incomingFee,outgoingFee,Event.before,Event.bonus,saving,
      credit,last_live,show last (none : Option (Fin n)) [] = none from rfl]

theorem fee_nonneg (e : Ev n) : 0 ≤ incomingFee e ∧ 0 ≤ outgoingFee e := by
  unfold incomingFee outgoingFee
  split_ifs <;> omega

theorem mismatch_range (up : Bool) (x y : List (Fin n)) :
    0 ≤ mismatch up x y ∧ mismatch up x y ≤ 1 := by
  unfold mismatch
  split <;> omega

theorem rim_keep (up : Bool) (e : Ev n) (h : outside up e = false) :
    rim up e.after = rim up e.before := by
  cases up
  · have ne : e.pre ≠ [] := by simpa [outside] using h
    simp only [rim,Bool.false_eq_true,if_false,Event.after,Event.before,List.append_assoc,
      List.head?_append_of_ne_nil _ ne]
  · have ne : e.post ≠ [] := by simpa [outside] using h
    simp only [rim,if_true,Event.after,Event.before,List.getLast?_append_of_ne_nil _ ne]

theorem rim_arrive (up : Bool) (e : Ev n) (h : outside up e)
    (ne : e.entering ≠ []) : ∃ v ∈ e.entering, rim up e.before = some v := by
  cases up
  · have empty : e.pre = [] := by simpa [outside] using h
    refine ⟨_,List.head_mem ne,?_⟩
    simp only [rim,Bool.false_eq_true,if_false,Event.before,empty,List.nil_append,
      List.head?_append_of_ne_nil _ ne,List.head?_eq_some_head ne]
  · have empty : e.post = [] := by simpa [outside] using h
    refine ⟨_,List.getLast_mem ne,?_⟩
    simp only [rim,if_true,Event.before,empty,List.append_nil,
      List.getLast?_append_of_ne_nil _ ne,List.getLast?_eq_some_getLast ne]

theorem rim_depart (up : Bool) (e : Ev n) (h : outside up e)
    (ne : e.leaving ≠ 0) : rim up e.after = some e.node := by
  have nz : List.replicate e.leaving e.node ≠ [] := by simp [ne]
  cases up
  · have empty : e.pre = [] := by simpa [outside] using h
    simp only [rim,Bool.false_eq_true,if_false,Event.after,empty,List.nil_append,
      List.head?_append_of_ne_nil _ nz]
    simp [List.head?_replicate,ne]
  · have empty : e.post = [] := by simpa [outside] using h
    simp only [rim,if_true,Event.after,empty,List.append_nil,List.getLast?_append_of_ne_nil _ nz]
    simp [List.getLast?_replicate,ne]

theorem rim_live {up : Bool} {e : Ev n} (h : rim up e.before ≠ none)
    (zero : incomingFee e = 0) : e.entering ≠ [] := by
  have ne : e.before ≠ [] := by intro nil; simp [nil,rim] at h
  intro nil
  simp [incomingFee,nil,ne] at zero

def Separate (a b : Ev n) := ∀ i ∈ a.entering, i ∉ b.entering

theorem in_charge (up : Bool) {a b : Ev n} (sep : Separate a b)
    (oa : outside up a) (ob : outside up b) :
    1 ≤ mismatch up a.before b.before + incomingFee a + incomingFee b := by
  have x := fee_nonneg a
  have y := fee_nonneg b
  unfold mismatch
  split
  · rename_i h
    by_contra! diff
    have na := rim_live (up:=up) (e:=a) h.2 (by omega)
    have nb := rim_live (up:=up) (e:=b) (h.1 ▸ h.2) (by omega)
    obtain ⟨i,hi,ai⟩ := rim_arrive up a oa na
    obtain ⟨j,hj,bj⟩ := rim_arrive up b ob nb
    have ij := Option.some.inj (ai.symm.trans (h.1.trans bj))
    exact sep i hi (ij.symm ▸ hj)
  · omega

theorem out_charge (up : Bool) {a b : Ev n} (same : a.node = b.node)
    (oa : outside up a) (ob : outside up b) :
    mismatch up a.after b.after ≤ outgoingFee a + outgoingFee b := by
  have h := mismatch_range up a.after b.after
  unfold outgoingFee
  by_cases ha : a.leaving = 0
  · split_ifs <;> omega
  by_cases hb : b.leaving = 0
  · split_ifs; omega
  simp [mismatch,rim_depart up a oa ha,rim_depart up b ob hb,same,ha,hb]

theorem pair_charge (up : Bool) {a b : Ev n} (same : a.node = b.node)
    (sep : Separate a b) :
    3*common up a b + mismatch up a.after b.after ≤
      price up a + price up b + mismatch up a.before b.before := by
  have x := fee_nonneg a
  have y := fee_nonneg b
  have g := mismatch_range up a.after b.after
  have j := mismatch_range up a.before b.before
  cases oa : outside up a <;> cases ob : outside up b
  · have eq : mismatch up a.after b.after = mismatch up a.before b.before := by
      unfold mismatch
      rw [rim_keep up a oa,rim_keep up b ob]
    simp [price,common,oa,ob,eq]
  · simp [price,common,oa,ob]; omega
  · simp [price,common,oa,ob]; omega
  · have inc := in_charge up sep oa ob
    have out := out_charge up same oa ob
    simp [price,common,oa,ob]
    omega

theorem last_charge (up : Bool) {a b : Ev n} (sep : Separate a b)
    (stopA : a.after = []) (stopB : b.after = []) :
    3*common up a b + mismatch up a.after b.after + 1 ≤
      price up a + price up b + mismatch up a.before b.before := by
  simp only [Event.after,List.append_eq_nil_iff,List.replicate_eq_nil_iff] at stopA stopB
  have oa : outside up a := by simp [outside,stopA.1.1,stopA.2]
  have ob : outside up b := by simp [outside,stopB.1.1,stopB.2]
  have inc := in_charge up sep oa ob
  have g := mismatch_range up a.after b.after
  simp [price,common,oa,ob,outgoingFee,stopA.1.2,stopB.1.2]
  omega

def potentialPair (x y : List (Fin n)) :=
  mismatch false x y + mismatch true x y

theorem sum_charge {a b : Ev n} (same : a.node = b.node) (sep : Separate a b)
    (stop : Prop) [Decidable stop] (endp : stop → a.after = [] ∧ b.after = []) :
    3*(common false a b + common true a b) + (if stop then 2 else 0) +
      potentialPair a.after b.after ≤ a.bonus + b.bonus + potentialPair a.before b.before := by
  have xa := price_bound a
  have xb := price_bound b
  unfold potentialPair
  split
  · rename_i h
    have lo := last_charge false sep (endp h).1 (endp h).2
    have hi := last_charge true sep (endp h).1 (endp h).2
    omega
  · have lo := pair_charge false same sep
    have hi := pair_charge true same sep
    omega

theorem saved_side (L : Layer H p) {v : Fin n} {a b : ℝ} (ne : a ≠ 0 ∨ b ≠ 0)
    (le : ∀ i, a*(p i).1 + b*(p i).2 ≤ a*(p v).1 + b*(p v).2) :
    outside (decide (0 < b)) (occur H p v) := by
  have through : ∀ e ∈ row H p v.val, atV p v e ≠ (p v).2 →
      b*(atV p v e - (p v).2) ≤ 0 ∧ e.1 < v ∧ v < e.2 := by
    intro e he diff
    have act := mem_row.mp he
    have lt : e.1 < v := act.2.1
    have gt : v < e.2 := lt_of_le_of_ne (show v ≤ e.2 from act.2.2)
      (fun z => diff ((hitting L (.inl rfl) act).mpr (.inr z.symm)))
    have m : ((p v).1,atV p v e) ∈ openSegment ℝ (p e.1) (p e.2) :=
      height_segment (L.xs lt) (L.xs gt)
    have g := affine_interpolate (le e.1) (le e.2) m
    dsimp at g
    exact ⟨by linarith only [g],lt,gt⟩
  rcases lt_trichotomy b 0 with neg|eq|pos
  · have z : lower H p v v.val = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      simp only [decide_eq_true_eq]
      intro h
      exact (mul_pos_of_neg_of_neg neg (sub_neg.mpr h)).not_ge (through e he h.ne).1
    simp [outside,occur,z,neg.not_gt]
  · subst b
    have anz : a ≠ 0 := ne.resolve_right (by simp)
    have z : lower H p v v.val = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      simp only [decide_eq_true_eq]
      intro h
      obtain ⟨_,lt,gt⟩ := through e he h.ne
      simp only [zero_mul,add_zero] at le
      rcases anz.lt_or_gt with neg|pos
      · exact (mul_lt_mul_of_neg_left (L.xs lt) neg).not_ge (le e.1)
      · exact (mul_lt_mul_of_pos_left (L.xs gt) pos).not_ge (le e.2)
    simp [outside,occur,z]
  · have z : upper H p v v.val = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      simp only [decide_eq_true_eq]
      intro h
      exact (mul_pos pos (sub_pos.mpr h)).not_ge (through e he h.ne').1
    simp [outside,occur,z,pos]

variable {K : SimpleGraph (Fin n)}

theorem common_cover (A : Layer H p) (B : Layer K p) {i : Fin n} (hi : i ∈ boundary p) :
    1 ≤ common false (occur H p i) (occur K p i) + common true (occur H p i) (occur K p i) := by
  obtain ⟨a,b,ne,le⟩ := mem_boundary.mp hi
  have x := saved_side A ne le
  have y := saved_side B ne le
  cases h : decide (0 < b) <;> rw [h] at x y <;>
    simp [common,x,y] <;> split <;> omega

theorem side_count (A : Layer H p) (B : Layer K p) {l r : Fin n}
    (lr : l ≠ r) (left : ∀ i, l ≤ i) (right : ∀ i, i ≤ r) (i : Fin n) :
    (if i ∈ boundary p then (1:ℤ) else 0) + (if i=l then 1 else 0) +
      (if i=r then 1 else 0) ≤
      common false (occur H p i) (occur K p i) + common true (occur H p i) (occur K p i) := by
  obtain ⟨al,ar⟩ := start_end A left right
  obtain ⟨bl,br⟩ := start_end B left right
  by_cases il : i = l
  · subst i
    simp only [Event.before,List.append_eq_nil_iff] at al bl
    simp [common,outside,al.1.1,al.2,bl.1.1,bl.2,lr]; split <;> omega
  by_cases ir : i = r
  · subst i
    simp only [Event.after,List.append_eq_nil_iff] at ar br
    simp [common,outside,ar.1.1,ar.2,br.1.1,br.2,il]; split <;> omega
  rw [if_neg il,if_neg ir,add_zero,add_zero]
  split
  · exact common_cover A B (by assumption)
  · unfold common; split_ifs <;> omega

def totalMismatch (H K : SimpleGraph (Fin n)) (p : Fin n → Point) (k : ℕ) : ℤ :=
  potentialPair (origins H p k) (origins K p k)

theorem both_sides (A : Layer H p) (B : Layer K p) {l r : Fin n}
    (sep : ∀ i j, H.Adj i j → ¬ K.Adj i j)
    (lr : l ≠ r) (left : ∀ i, l ≤ i) (right : ∀ i, i ≤ r) (i : Fin n) :
    3*(if i ∈ boundary p then (1:ℤ) else 0) + (if i=l then 3 else 0) +
      (if i=r then 5 else 0) + totalMismatch H K p (i.val+1) ≤
      (occur H p i).bonus + (occur K p i).bonus + totalMismatch H K p i.val := by
  have dis : Separate (occur H p i) (occur K p i) := by
    intro j h k
    exact sep j i ((legal_event A i).2.1 j h) ((legal_event B i).2.1 j k)
  have pay := sum_charge (a:=occur H p i) (b:=occur K p i) rfl dis (i=r)
    (by rintro rfl; exact ⟨(start_end A left right).2,(start_end B left right).2⟩)
  have cnt := side_count A B lr left right i
  rw [after_eq A,after_eq B,before_eq A,before_eq B] at pay
  unfold totalMismatch
  split_ifs at * <;> omega

theorem closing_sum (f : ℕ → ℤ) (eq : f 0 = f n) :
    (∑ i : Fin n, f i.val) = ∑ i : Fin n, f (i.val+1) := by
  rw [Fin.sum_univ_eq_sum_range f,Fin.sum_univ_eq_sum_range (fun i => f (i+1))]
  have h := Finset.sum_range_succ' f n
  rw [Finset.sum_range_succ,eq] at h
  exact add_right_cancel h

theorem layer_sum (A : Layer H p) :
    2*(H.edgeSet.ncard:ℤ) + (∑ i, (occur H p i).bonus) ≤ 4*(n:ℤ) := by
  classical
  have eq : ((events H p).map Event.bonus).sum = ∑ i, (occur H p i).bonus := by
    unfold events
    rw [List.map_map,← Fin.sum_univ_def]
    rfl
  have h := sweep_bound H _ (trace A)
  rw [total_edges A,eq] at h
  rw [Set.ncard_eq_toFinset_card']
  change 2*(H.edgeFinset.card:ℤ) + (∑ i, (occur H p i).bonus) ≤ 4*(n:ℤ)
  simpa only [events,List.length_map,List.length_finRange] using h

/-- Two arbitrary edge-disjoint triangle-free noncrossing layers on the
same ordered points. Slopes may have either sign in either layer. -/
theorem coupled_layers (A : Layer H p) (B : Layer K p)
    (sep : ∀ i j, H.Adj i j → ¬ K.Adj i j) (hn : 2 ≤ n) :
    2*(H.edgeSet.ncard + K.edgeSet.ncard) + 3*(boundary p).card + 8 ≤ 8*n := by
  obtain ⟨l,r,lr,left,right⟩ := sides hn
  have cnt := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => both_sides A B sep lr left right i)
  have bd : (∑ i, 3*(if i ∈ boundary p then (1:ℤ) else 0)) = 3*((boundary p).card:ℤ) := by
    rw [← Finset.mul_sum,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    simp
  have clean : totalMismatch H K p 0 = totalMismatch H K p n := by
    unfold totalMismatch
    rw [origins_empty _ _ (.inl rfl),origins_empty _ _ (.inl rfl),
      origins_empty _ _ (.inr rfl),origins_empty _ _ (.inr rfl)]
  simp only [Finset.sum_add_distrib,bd,closing_sum _ clean] at cnt
  have lsum : (∑ i, if i=l then (3:ℤ) else 0) = 3 := by simp
  have rsum : (∑ i, if i=r then (5:ℤ) else 0) = 5 := by simp
  rw [lsum,rsum] at cnt
  have aa := layer_sum A
  have bb := layer_sum B
  omega

theorem coupled_ordered (ok : admissible H p) (xs : StrictMono fun i => (p i).1)
    (hn : 2 ≤ n) :
    2*H.edgeSet.ncard + 3*(boundary p).card + 8 ≤ 8*n := by
  rw [← split_card H p]
  exact coupled_layers (sign_layer ok xs True) (sign_layer ok xs False)
    (fun _ _ a b => b.2.mp (a.2.mpr trivial)) hn

/-- A boundary penalty valid for every admissible drawing. -/
theorem coupled_boundary (ok : admissible H p) (hn : 2 ≤ n) :
    2*H.edgeSet.ncard + 3*(boundary p).card + 8 ≤ 8*n := by
  classical
  obtain ⟨t,good,inj⟩ := generic_shear ok
  let q := shear t ∘ p
  let e := Tuple.sort (fun i => (q i).1)
  have sorted : Monotone fun i => (q (e i)).1 := Tuple.monotone_sort (fun i => (q i).1)
  have strict : StrictMono fun i => (q (e i)).1 := by
    intro i j ij
    exact lt_of_le_of_ne (sorted ij.le) (fun h => ij.ne (e.injective (inj h)))
  have weak : (boundary p).card ≤ (boundary (q ∘ e)).card :=
    (boundary_shear p t).trans (boundary_relabel q e)
  have count : (H.comap e).edgeSet.ncard = H.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card']
    exact (SimpleGraph.Iso.comap e H).card_edgeFinset_eq
  have h := coupled_ordered (relabel (p:=q) good e) strict hn
  rw [count] at h
  omega

theorem coupled_extremal (ok : admissible H p) (hn : 2 ≤ n)
    (sharp : 4*n ≤ H.edgeSet.ncard + 11) : (boundary p).card ≤ 4 := by
  have h := coupled_boundary ok hn
  omega

theorem coupled_defect (ok : admissible H p) (hn : 2 ≤ n) {k : ℕ}
    (near : 4*n ≤ H.edgeSet.ncard + 11 + k) :
    (boundary p).card ≤ (14+2*k)/3 := by
  have h := coupled_boundary ok hn
  omega

theorem convex_case (ok : admissible H p) (hn : 2 ≤ n)
    (all : ∀ v, OnBoundary p v) : 2*H.edgeSet.ncard + 8 ≤ 5*n := by
  have eq : boundary p = Finset.univ := by ext v; simp [mem_boundary,all]
  have h := coupled_boundary ok hn
  rw [eq,Finset.card_univ,Fintype.card_fin] at h
  omega

end

namespace Rails
noncomputable section
open OMA.S_mo_382334 Filter Topology
private abbrev det {R : Type} [Ring R] (a b c : R×R) :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

private abbrev oneSide {R : Type} [LinearOrder R] [Zero R] (x y : R) :=
  (0≤x ∧ 0≤y ∧ (0<x ∨ 0<y)) ∨ (x≤0 ∧ y≤0 ∧ (x<0 ∨ y<0))

private theorem det_mix (a b c d : Point) {s t : ℝ} (h : s+t=1) :
    det a b (s • c + t • d)=s*det a b c+t*det a b d := by
  dsimp [det,Prod.smul_fst,Prod.smul_snd]
  linear_combination ((b.2-a.2)*a.1-(b.1-a.1)*a.2)*(-h)

private theorem det_zero_on {a b x : Point} (hx : x∈openSegment ℝ a b) :
    det a b x=0 := by
  obtain ⟨s,t,_,_,hs,rfl⟩ := hx
  rw [det_mix _ _ _ _ hs]
  simp [det, mul_comm]

private theorem avoid {a b c d : Point} (h : oneSide (det a b c) (det a b d)) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  apply Set.disjoint_left.mpr
  intro x hx ex
  obtain ⟨s,t,hs,ht,st,rfl⟩ := ex
  have z := det_zero_on hx
  rw [det_mix _ _ _ _ st] at z
  rcases h with ⟨hc,hd,pc|pd⟩|⟨hc,hd,pc|pd⟩
  · linarith [mul_pos hs pc, mul_nonneg ht.le hd]
  · linarith [mul_nonneg hs.le hc,mul_pos ht pd]
  · linarith [mul_neg_of_pos_of_neg hs pc,mul_nonpos_of_nonneg_of_nonpos ht.le hd]
  · linarith [mul_nonpos_of_nonneg_of_nonpos hs.le hc,mul_neg_of_pos_of_neg ht pd]


/- A matching family on two parallel support lines. Every edge spans
at most three integer abscissae, so all relevant comparisons fit in
a translated window of seven consecutive indices. -/
def near (i j : ℕ) : Prop :=
  let a := min i j
  let b := max i j
  b = a+1 ∨ b = a+2 ∨ (b = a+3 ∧ a%2=0)

instance (i j : ℕ) : Decidable (near i j) := by unfold near; dsimp; infer_instance

def graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := near i.val j.val
  symm := ⟨by intro i j h; unfold near at *; omega⟩
  loopless := ⟨by intro i h; unfold near at h; omega⟩

instance (n : ℕ) : DecidableRel (graph n).Adj := fun i j => inferInstanceAs (Decidable (near i.val j.val))

def raw (i : ℕ) : ℤ × ℤ := (i,(i:ℤ)+if i%2=0 then 4 else 0)
def zs (i j : ℕ) : ℤ := ((raw j).1-(raw i).1)*((raw j).2-(raw i).2)
def zd (i j k : ℕ) := det (raw i) (raw j) (raw k)

def Inside (i j k : ℕ) := min i j < k ∧ k < max i j
def Inter (i j k l : ℕ) := min i j < max k l ∧ min k l < max i j

instance (i j k : ℕ) : Decidable (Inside i j k) := by unfold Inside; infer_instance
instance (i j k l : ℕ) : Decidable (Inter i j k l) := by unfold Inter; infer_instance

private abbrev separated (i j k l : ℕ) :=
  ((k=i ∨ k=j) ∧ zd i j l ≠ 0) ∨ ((l=i ∨ l=j) ∧ zd i j k ≠ 0) ∨
    0 < zd i j k * zd i j l

private instance (i j k l : ℕ) : Decidable (separated i j k l) := by unfold separated; infer_instance

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem local_check :
    (∀ i j : Fin 7, near i j → zs i j ≠ 0) ∧
    (∀ i j k : Fin 7, near i j → Inside i j k → zd i j k ≠ 0) ∧
    (∀ i j k l : Fin 7, near i j → near k l → Inter i j k l →
      (i.val ≠ k.val ∨ j.val ≠ l.val) → (i.val ≠ l.val ∨ j.val ≠ k.val) →
      0 < zs i j * zs k l → separated i j k l ∨ separated k l i j) ∧
    (∀ i j k : Fin 7, near i j → near j k → near k i →
      ¬ (0 < zs i j * zs j k ∧ 0 < zs i j * zs k i)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

def atMost (m i : ℕ) := m%2=0 ∧ m ≤ i ∧ i < m+7
def idx (m i : ℕ) : Fin 7 := ⟨(i-m)%7, by omega⟩

theorem idx_val {m i : ℕ} (a : atMost m i) : (idx m i).val = i-m := by
  unfold atMost at a
  exact Nat.mod_eq_of_lt (by omega)

theorem shift {m i : ℕ} (a : atMost m i) :
    (raw (idx m i)).1 = (raw i).1 - (m:ℤ) ∧ (raw (idx m i)).2 = (raw i).2 - (m:ℤ) := by
  unfold atMost at a
  have eq := idx_val (m:=m) (i:=i) a
  have b : (idx m i).val%2=i%2 := by omega
  simp only [raw,b]
  omega

theorem shift_zs {m i j : ℕ} (a : atMost m i) (b : atMost m j) :
    zs (idx m i) (idx m j) = zs i j := by
  unfold zs
  rw [(shift a).1,(shift a).2,(shift b).1,(shift b).2]
  ring

theorem shift_zd {m i j k : ℕ} (a : atMost m i) (b : atMost m j) (c : atMost m k) :
    zd (idx m i) (idx m j) (idx m k) = zd i j k := by
  unfold zd det
  rw [(shift a).1,(shift a).2,(shift b).1,(shift b).2,(shift c).1,(shift c).2]
  ring

theorem shift_eq {m i j : ℕ} (a : atMost m i) (b : atMost m j) :
    (idx m i).val = (idx m j).val ↔ i = j := by
  rw [idx_val a,idx_val b]
  unfold atMost at *
  omega

theorem shift_near {m i j : ℕ} (a : atMost m i) (b : atMost m j) (h : near i j) :
    near (idx m i) (idx m j) := by
  rw [idx_val a,idx_val b]
  unfold atMost at a b
  unfold near at *
  omega

theorem short {i j : ℕ} (h : near i j) :
    min i j < max i j ∧ max i j ≤ min i j + 3 := by
  unfold near at h
  omega

theorem window {i j k l : ℕ} (e : near i j) (f : near k l) (cross : Inter i j k l) :
    ∃ m, atMost m i ∧ atMost m j ∧ atMost m k ∧ atMost m l := by
  have a := short e
  have b := short f
  unfold Inter at cross
  let v := min (min i j) (min k l)
  have h : v ≤ i ∧ v ≤ j ∧ v ≤ k ∧ v ≤ l ∧
      i ≤ v+5 ∧ j ≤ v+5 ∧ k ≤ v+5 ∧ l ≤ v+5 := by
    unfold v
    omega
  refine ⟨2*(v/2),?_⟩
  unfold atMost
  omega

theorem no_flat {i j : ℕ} (e : near i j) : zs i j ≠ 0 := by
  have x := (short e).1
  obtain ⟨m,a,b,_,_⟩ := window e e ⟨x,x⟩
  rw [← shift_zs a b]
  exact local_check.1 _ _ (shift_near a b e)

theorem no_inside {i j k : ℕ} (e : near i j) (inside : Inside i j k) : zd i j k ≠ 0 := by
  have x := (short e).1
  obtain ⟨m,a,b,_,_⟩ := window e e ⟨x,x⟩
  have c : atMost m k := by unfold Inside at inside; unfold atMost at *; omega
  rw [← shift_zd a b c]
  apply local_check.2.1 _ _ _ (shift_near a b e)
  rw [idx_val a,idx_val b,idx_val c]
  unfold Inside at *
  unfold atMost at *
  omega

theorem no_triangle {i j k : ℕ} (e : near i j) (f : near j k) (g : near k i) :
    ¬ (0 < zs i j * zs j k ∧ 0 < zs i j * zs k i) := by
  have a := short e
  have b := short f
  have c := short g
  let v := min i (min j k)
  let m := 2*(v/2)
  have all : atMost m i ∧ atMost m j ∧ atMost m k := by
    unfold atMost m v
    omega
  obtain ⟨x,y,z⟩ := all
  rw [← shift_zs x y,← shift_zs y z,← shift_zs z x]
  exact local_check.2.2.2 _ _ _ (shift_near x y e) (shift_near y z f) (shift_near z x g)

private theorem shift_sep {m i j k l : ℕ} (a : atMost m i) (b : atMost m j)
    (c : atMost m k) (d : atMost m l) :
    separated (idx m i) (idx m j) (idx m k) (idx m l) ↔ separated i j k l := by
  unfold separated
  rw [shift_eq c a,shift_eq c b,shift_eq d a,shift_eq d b,shift_zd a b c,shift_zd a b d]

private theorem no_meet {i j k l : ℕ} (e : near i j) (f : near k l) (cross : Inter i j k l)
    (ne : i ≠ k ∨ j ≠ l) (nr : i ≠ l ∨ j ≠ k)
    (same : 0 < zs i j * zs k l) : separated i j k l ∨ separated k l i j := by
  obtain ⟨m,a,b,c,d⟩ := window e f cross
  rw [← shift_sep a b c d,← shift_sep c d a b]
  apply local_check.2.2.1 _ _ _ _ (shift_near a b e) (shift_near c d f)
  · rw [idx_val a,idx_val b,idx_val c,idx_val d]
    unfold Inter at *
    unfold atMost at *
    omega
  · simpa only [ne_eq,shift_eq a c,shift_eq b d] using ne
  · simpa only [ne_eq,shift_eq a d,shift_eq b c] using nr
  · rwa [shift_zs a b,shift_zs c d]

def point (t : ℝ) (i : ℕ) : Point :=
  let x := (i:ℝ)
  (x, x + if i%2=0 then 4 - t*x^2 else t*x^2)

def drawing (n : ℕ) (t : ℝ) (i : Fin n) : Point := point t i.val

variable {n : ℕ}

theorem point_zero (i : ℕ) : point 0 i = (((raw i).1:ℝ), ((raw i).2:ℝ)) := by
  by_cases h : i%2=0 <;> simp [point,raw,h]

theorem sl_zero (i j : ℕ) : slopeProduct (point 0 i) (point 0 j) = (zs i j : ℝ) := by
  rw [point_zero,point_zero]
  unfold slopeProduct zs
  push_cast
  rfl

theorem det_zero (i j k : ℕ) : det (point 0 i) (point 0 j) (point 0 k) = (zd i j k : ℝ) := by
  rw [point_zero,point_zero,point_zero]
  unfold zd det
  push_cast
  rfl

def Agrees (x y : ℝ) := 0 < x*y

structure Stable (n : ℕ) (t : ℝ) : Prop where
  slope : ∀ i j : Fin n, near i j → Agrees (zs i j)
    (slopeProduct (drawing n t i) (drawing n t j))
  orient : ∀ i j k : Fin n, zd i j k ≠ 0 → Agrees (zd i j k)
    (det (drawing n t i) (drawing n t j) (drawing n t k))

/-- A positive rational parameter, valid even for the empty drawing. -/
def epsilon (n : ℕ) : ℝ := 1 / (8 * ((n:ℝ)+1)^3)

def Small (n : ℕ) (t : ℝ) : Prop := 0 < t ∧ t*((n:ℝ)+1)^3 ≤ 1/8

theorem epsilon_small (n : ℕ) : Small n (epsilon n) := by
  unfold Small epsilon
  constructor
  · positivity
  · have nz : ((n:ℝ)+1) ≠ 0 := by positivity
    apply le_of_eq
    field_simp

theorem abs_cast_diff (i j : Fin n) : |(i.val:ℝ)-j.val| ≤ (n:ℝ)+1 := by
  have a : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  have b : (j.val:ℝ) < n := by exact_mod_cast j.isLt
  exact abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j.val],
    by linarith [Nat.cast_nonneg (α:=ℝ) i.val]⟩

theorem square_bound (i : Fin n) : (i.val:ℝ)^2 ≤ ((n:ℝ)+1)^2 := by
  have a : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  gcongr; linarith

theorem shift_bound {t : ℝ} (h : Small n t) (i : Fin n) :
    |(point t i).2 - (point 0 i).2| ≤ t*((n:ℝ)+1)^2 := by
  have s := mul_le_mul_of_nonneg_left (square_bound i) h.1.le
  have u := mul_nonneg h.1.le (sq_nonneg (i.val:ℝ))
  rw [abs_le]
  by_cases e : i.val%2=0 <;> simp [point,e] <;> constructor <;> linarith

theorem small_error {t : ℝ} (h : Small n t) (i j k l : Fin n) :
    |((i.val:ℝ)-j.val)*(((point t k).2-(point 0 k).2)-((point t l).2-(point 0 l).2))| ≤ 1/4 := by
  have a := shift_bound h k
  have b := shift_bound h l
  have z := (abs_sub _ _).trans (add_le_add a b)
  rw [abs_mul]
  apply (mul_le_mul (abs_cast_diff i j) z (abs_nonneg _) (by positivity)).trans
  linarith only [h.2]

theorem agrees_close {z : ℤ} {x : ℝ} (ne : z ≠ 0) (close : |x-z| ≤ 1/2) :
    Agrees z x := by
  obtain ⟨a,b⟩ := abs_le.mp close
  rcases ne.lt_or_gt with neg|pos
  · have h : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have h : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    exact mul_pos (by linarith) (by linarith)

theorem small_stable {t : ℝ} (h : Small n t) : Stable n t := by
  constructor
  · intro i j e
    apply agrees_close (no_flat e)
    rw [← sl_zero,abs_le]
    have z := abs_le.mp (small_error h j i j i)
    simp only [drawing,slopeProduct,point] at z ⊢
    constructor <;> linarith only [z.1,z.2]
  · intro i j k nz
    apply agrees_close nz
    rw [← det_zero,abs_le]
    have a := abs_le.mp (small_error h j i k i)
    have b := abs_le.mp (small_error h k i j i)
    simp only [drawing,det,point] at a b ⊢
    constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem agrees_mul {a b c d : ℝ} (h : Agrees a b) (g : Agrees c d) :
    0 < a*c ↔ 0 < b*d := by
  have m := mul_pos h g
  rw [mul_mul_mul_comm] at m
  exact ⟨fun x => pos_of_mul_pos_right m x.le,fun y => pos_of_mul_pos_left m y.le⟩

variable {t : ℝ} {i j k l : Fin n}

theorem stable_same (h : Stable n t) (ij : near i j) (kl : near k l)
    (same : sameSlopeSign (drawing n t i) (drawing n t j) (drawing n t k) (drawing n t l)) :
    0 < zs i j * zs k l := by
  have pos := (agrees_mul (h.slope i j ij) (h.slope k l kl)).mpr same
  exact_mod_cast pos

theorem stable_ne (h : Stable n t) (ne : zd i j k ≠ 0) :
    det (drawing n t i) (drawing n t j) (drawing n t k) ≠ 0 :=
  right_ne_zero_of_mul (h.orient i j k ne).ne'

private theorem by_side {a b : ℝ}
    (h : (a=0 ∧ b≠0) ∨ (b=0 ∧ a≠0) ∨ 0 < a*b) : oneSide a b := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|h
  · rcases h.lt_or_gt with x|x <;> unfold oneSide <;> grind
  · rcases h.lt_or_gt with x|x <;> unfold oneSide <;> grind
  · rcases mul_pos_iff.mp h with ⟨x,y⟩|⟨x,y⟩ <;> unfold oneSide <;> grind

private theorem stable_apart (h : Stable n t) (z : separated i j k l) :
    Disjoint (openSegment ℝ (drawing n t i) (drawing n t j))
      (openSegment ℝ (drawing n t k) (drawing n t l)) := by
  apply avoid
  apply by_side
  have zero (u : Fin n) (eq : u.val = i.val ∨ u.val = j.val) :
      det (drawing n t i) (drawing n t j) (drawing n t u) = 0 := by
    rcases eq with e|e
    · rw [Fin.ext e]; unfold det; ring
    · rw [Fin.ext e]; unfold det; ring
  rcases z with ⟨a,b⟩|⟨a,b⟩|m
  · exact .inl ⟨zero k a,stable_ne h b⟩
  · exact .inr (.inl ⟨zero l a,stable_ne h b⟩)
  · exact .inr (.inr ((agrees_mul (h.orient i j k (left_ne_zero_of_mul m.ne'))
        (h.orient i j l (right_ne_zero_of_mul m.ne'))).mp (by exact_mod_cast m)))

theorem horizontal {x : Point} (e : near i j)
    (mem : x ∈ openSegment ℝ (drawing n t i) (drawing n t j)) :
    (↑(min i.val j.val) : ℝ) < x.1 ∧ x.1 < (↑(max i.val j.val) : ℝ) := by
  obtain ⟨a,b,ha,hb,sum,rfl⟩ := mem
  have pos := (short e).1
  dsimp [drawing,point]
  rcases lt_or_ge i.val j.val with l|r
  · rw [min_eq_left l.le,max_eq_right l.le]
    have x : (i.val:ℝ) < (j.val:ℝ) := by exact_mod_cast l
    constructor <;> nlinarith
  · rw [min_eq_right r,max_eq_left r]
    have x : (j.val:ℝ) < (i.val:ℝ) := by exact_mod_cast (show j.val < i.val by omega)
    constructor <;> nlinarith

theorem good_drawing (h : Stable n t) : admissible (graph n) (drawing n t) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b eq
    have x : (a.val:ℝ) = b.val := congrArg Prod.fst eq
    exact Fin.ext (by exact_mod_cast x)
  · intro a b e; exact right_ne_zero_of_mul (h.slope a b e).ne'
  · intro a b c e _ _ mem
    have r := horizontal (i:=a) (j:=b) e mem
    change (↑(min a.val b.val) : ℝ) < c.val ∧ (c.val:ℝ) < ↑(max a.val b.val) at r
    have inside : Inside a b c := by unfold Inside; exact_mod_cast r
    exact stable_ne h (no_inside e inside) (det_zero_on mem)
  · intro a b c d e f ne nr sign
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨al,ar⟩ := horizontal (i:=a) (j:=b) e h₁
    obtain ⟨bl,br⟩ := horizontal (i:=c) (j:=d) f h₂
    have cross : Inter a b c d :=
      ⟨by exact_mod_cast al.trans br,by exact_mod_cast bl.trans ar⟩
    have z := no_meet e f cross (ne.imp (mt Fin.ext) (mt Fin.ext))
      (nr.imp (mt Fin.ext) (mt Fin.ext)) (stable_same h e f sign)
    rcases z with z|z
    · exact Set.disjoint_left.mp (stable_apart h z) h₁ h₂
    · exact Set.disjoint_left.mp (stable_apart h z) h₂ h₁
  · intro a b c e f g bad
    exact no_triangle e f g ⟨stable_same h e f bad.1,stable_same h e g bad.2⟩

def StrictPosition {n : ℕ} (p : Fin n → Point) : Prop :=
  ∀ i, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ j, j ≠ i →
    a*(p j).1 + b*(p j).2 < a*(p i).1 + b*(p i).2

theorem on_edge {p : Fin n → Point} (h : StrictPosition p) : ∀ v, OnBoundary p v := by
  intro i
  obtain ⟨a,b,ne,le⟩ := h i
  refine ⟨a,b,ne,?_⟩
  intro j
  by_cases e : j = i
  · rw [e]
  · exact (le j e).le

def ax (i : ℕ) (t : ℝ) := 2*t*(i:ℝ) + if i%2=0 then -1 else 1
def ay (i : ℕ) : ℝ := if i%2=0 then 1 else -1
def supportValue (i j : ℕ) (t : ℝ) := ax i t * (point t j).1 + ay i * (point t j).2

theorem small_quad (h : Small n t) (i : Fin n) : t*(i.val:ℝ)^2 ≤ 1/8 := by
  apply (mul_le_mul_of_nonneg_left (square_bound i) h.1.le).trans
  have g : ((n:ℝ)+1)^2 ≤ ((n:ℝ)+1)^3 :=
    pow_le_pow_right₀ (by simp) (by decide)
  exact (mul_le_mul_of_nonneg_left g h.1.le).trans h.2

theorem strict_support (h : Small n t) (i j : Fin n) (ne : j ≠ i) :
    supportValue i j t < supportValue i i t := by
  have d : 0 < t*((j.val:ℝ)-i.val)^2 :=
    mul_pos h.1 (sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast mt Fin.ext ne)))
  have a := small_quad h i
  have b := small_quad h j
  have u := mul_nonneg h.1.le (sq_nonneg (i.val:ℝ))
  by_cases e : i.val%2=0 <;> by_cases f : j.val%2=0 <;>
    simp [supportValue,ax,ay,point,e,f] <;> linarith only [a,b,u,d]

theorem strict_small (h : Small n t) : StrictPosition (drawing n t) := by
  intro i
  exact ⟨ax i t,ay i,.inr (by unfold ay; split <;> norm_num),fun j ne => strict_support h i j ne⟩

/-- An explicit extremal witness for every order. -/
theorem rational_attainment (n : ℕ) :
    admissible (graph n) (drawing n (epsilon n)) ∧ StrictPosition (drawing n (epsilon n)) :=
  ⟨good_drawing (small_stable (epsilon_small n)),strict_small (epsilon_small n)⟩

theorem attainable (n : ℕ) : ∃ t, admissible (graph n) (drawing n t) ∧
    StrictPosition (drawing n t) := ⟨epsilon n,rational_attainment n⟩

def entry (i j : ℕ) : ℕ := if near i j then 1 else 0

theorem entry_symm (i j : ℕ) : entry i j = entry j i := by
  have e : near i j ↔ near j i := by unfold near; omega
  simp only [entry,e]

theorem doubled (n : ℕ) : 2*(graph n).edgeFinset.card =
    ∑ i : Fin n, ∑ j : Fin n, entry i j := by
  rw [SimpleGraph.two_mul_card_edgeFinset]
  have h := Finset.natCast_card_filter (R := ℕ)
    (fun ij : Fin n × Fin n => (graph n).Adj ij.1 ij.2) Finset.univ
  rw [Nat.cast_id, Fintype.sum_prod_type] at h
  exact h

theorem row_add (n : ℕ) (hn : 3 ≤ n) : (∑ i : Fin n, entry i n) = 2+n%2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
  have h : (∑ i : Fin m, entry i (m+3)) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    exact if_neg (show ¬near i (m+3) by unfold near; omega)
  have a : entry (m+2) (m+3) = 1 := if_pos (by unfold near; omega)
  have b : entry (m+1) (m+3) = 1 := if_pos (by unfold near; omega)
  have c : entry m (m+3) = (m+3)%2 := by unfold entry; split <;> unfold near at * <;> omega
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,h,a,b,c]
  omega

theorem step (n : ℕ) (hn : 3 ≤ n) :
    (graph (n+1)).edgeFinset.card = (graph n).edgeFinset.card + 2+n%2 := by
  have e := doubled (n+1)
  rw [Fin.sum_univ_castSucc] at e
  have r : (∑ j : Fin (n+1), entry (Fin.last n).val j.val) = 2+n%2 := by
    rw [Fin.sum_univ_castSucc]
    have z : entry n n = 0 := if_neg (by unfold near; omega)
    simp only [Fin.val_last,Fin.val_castSucc,z,add_zero]
    simp_rw [entry_symm n]
    exact row_add n hn
  rw [r] at e
  conv_rhs at e =>
    lhs
    arg 2
    ext i
    rw [Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last]
  simp only [Fin.val_castSucc, Finset.sum_add_distrib, row_add n hn, ← doubled] at e
  omega

def maximum (n : ℕ) := (5*n-8)/2

theorem graph_count (n : ℕ) : (graph n).edgeSet.ncard = maximum n := by
  rw [Set.ncard_eq_toFinset_card']
  change (graph n).edgeFinset.card = maximum n
  by_cases low : n ≤ 3
  · interval_cases n <;> decide +kernel
  have start : 3 ≤ n := by omega
  clear low
  induction n, start using Nat.le_induction with
  | base => decide +kernel
  | succ n h ih =>
    rw [step n h,ih]
    unfold maximum
    have parity : (∃ k, n=2*k) ∨ ∃ k, n=2*k+1 := by
      by_cases even : n%2=0
      · exact .inl ⟨n/2,by omega⟩
      · exact .inr ⟨n/2,by omega⟩
    rcases parity with ⟨k,rfl⟩ | ⟨k,rfl⟩ <;> omega

def counts (n : ℕ) (C : (Fin n → Point) → Prop) : Set ℕ :=
  {m | ∃ (H : SimpleGraph (Fin n)) (p : Fin n → Point),
    admissible H p ∧ C p ∧ H.edgeSet.ncard = m}

theorem boundary_upper {H : SimpleGraph (Fin n)} {p : Fin n → Point}
    (ok : admissible H p) (h : ∀ i, OnBoundary p i) : H.edgeSet.ncard ≤ maximum n := by
  classical
  by_cases hn : 2 ≤ n
  · have g := convex_case ok hn h
    unfold maximum
    omega
  rw [Set.ncard_eq_toFinset_card']
  change H.edgeFinset.card ≤ maximum n
  have bound := H.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin] at bound
  have z : n ≤ 1 := by omega
  exact bound.trans (by interval_cases n <;> decide)

/-- Exact extremum with all vertices strictly exposed. -/
theorem strict_maximum (n : ℕ) :
    IsGreatest (counts n StrictPosition) (maximum n) := by
  obtain ⟨t,h,s⟩ := attainable n
  refine ⟨⟨graph n,drawing n t,h,s,graph_count n⟩,?_⟩
  rintro m ⟨H,p,ok,w,rfl⟩
  exact boundary_upper ok (on_edge w)

/-- The same extremum when extra collinear points along sides are allowed. -/
theorem boundary_maximum (n : ℕ) :
    IsGreatest (counts n (fun p => ∀ v, OnBoundary p v)) (maximum n) := by
  obtain ⟨t,h,s⟩ := attainable n
  refine ⟨⟨graph n,drawing n t,h,on_edge s,graph_count n⟩,?_⟩
  rintro m ⟨H,p,ok,w,rfl⟩
  exact boundary_upper ok w

end
end Rails
end Geometry
end VerticalSweep
