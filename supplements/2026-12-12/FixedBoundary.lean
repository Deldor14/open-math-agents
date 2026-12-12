import OMAStatements.S_mo_382334

/-!
# Exact bound at fixed boundary size, for five or more boundary vertices

The statement of MO 382334 uses strictly positive and strictly negative
slopes. This file sharpens the count with a boundary parameter b, counting
all vertices on support lines, including collinear boundary vertices.

For 5 ≤ b ≤ n, the maximum equals (8*n - 3*b - 8)/2 in natural arithmetic.
The proof couples two vertical sweeps. The lower bound starts from two
specific configurations with a segment of interior twins, then attaches
complete quadrilaterals along a supporting edge. See FixedBoundary.fixed_maximum.

The Left to Solve statement and original twin construction are credited
to @elviskam518. The endpoint test is due to @sunidhiashtekar. The bases
below and their extension differ from that original configuration.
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

namespace FixedBoundary
open OMA.S_mo_382334
noncomputable section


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

private def integral (a : ℤ × ℤ) : Point := (a.1,a.2)
private abbrev sl {R : Type} [Ring R] (a b : R×R) := (b.1-a.1)*(b.2-a.2)

private theorem det_cast (p q r : ℤ×ℤ) :
    det (integral p) (integral q) (integral r)=(det p q r : ℤ) := by
  push_cast; rfl

private theorem sl_cast (p q : ℤ×ℤ) :
    slopeProduct (integral p) (integral q)=(sl p q : ℤ) := by
  push_cast; rfl

private theorem side_cast {p q r s : ℤ×ℤ} (h : oneSide (det p q r) (det p q s)) :
    Disjoint (openSegment ℝ (integral p) (integral q)) (openSegment ℝ (integral r) (integral s)) := by
  apply avoid
  rw [det_cast,det_cast]
  dsimp [oneSide] at h ⊢
  exact_mod_cast h

private abbrev Cert {n : ℕ} (a : Fin n → ℤ × ℤ) (edge : Fin n → Fin n → Prop) :=
  (∀ i j, i ≠ j → (a i).1 ≠ (a j).1) ∧
  (∀ i j, edge i j → sl (a i) (a j)≠0) ∧
  (∀ i j k, edge i j → k≠i → k≠j → det (a i) (a j) (a k)≠0) ∧
  (∀ i j k l, edge i j → edge k l → (i≠k ∨ j≠l) → (i≠l ∨ j≠k) →
    0<sl (a i) (a j)*sl (a k) (a l) →
    oneSide (det (a i) (a j) (a k)) (det (a i) (a j) (a l)) ∨
    oneSide (det (a k) (a l) (a i)) (det (a k) (a l) (a j))) ∧
  ∀ i j k, edge i j → edge j k → edge k i →
    ¬(0<sl (a i) (a j)*sl (a j) (a k) ∧ 0<sl (a i) (a j)*sl (a k) (a i))

private theorem sound {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → ℤ × ℤ)
    (h : Cert a G.Adj) : admissible G (integral ∘ a) := by
  obtain ⟨inj,strict,clear,separate,tri⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j e
    by_contra ne
    apply inj i j ne
    have eq := congrArg Prod.fst e
    simp only [Function.comp_apply, integral] at eq
    exact_mod_cast eq
  · intro i j ij
    simp only [Function.comp_apply,sl_cast]
    exact_mod_cast strict i j ij
  · intro i j k ij ki kj inside
    have z := det_zero_on inside
    simp only [Function.comp_apply,det_cast] at z
    exact clear i j k ij ki kj (by exact_mod_cast z)
  · intro i j k l ij kl ne nr sign
    simp only [sameSlopeSign,Function.comp_apply,sl_cast] at sign
    rcases separate i j k l ij kl ne nr (by exact_mod_cast sign) with h|h
    · exact side_cast h
    · exact (side_cast h).symm
  · intro i j k ij jk ki t
    simp only [sameSlopeSign,Function.comp_apply,sl_cast] at t
    exact tri i j k ij jk ki (by exact_mod_cast t)

def blockPoints : Fin 4 → ℤ×ℤ := ![(5,0),(0,5),(11,4),(6,9)]

def affine (t r d : ℝ) (x : Point) : Point := (t+d*x.1,r+d*x.2)

variable {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Point}
    {d t r : ℝ} {u v : Fin n}

theorem affine_inj (t r : ℝ) (hd : 0 < d) : Function.Injective (affine t r d) := by
  intro a b eq
  have x : t+d*a.1 = t+d*b.1 := congrArg Prod.fst eq
  have y : r+d*a.2 = r+d*b.2 := congrArg Prod.snd eq
  exact Prod.ext (mul_left_cancel₀ hd.ne' (add_left_cancel x))
    (mul_left_cancel₀ hd.ne' (add_left_cancel y))

theorem affine_segment (t R d : ℝ) (a b : Point) :
    openSegment ℝ (affine t R d a) (affine t R d b) = affine t R d '' openSegment ℝ a b := by
  have mix (r s : ℝ) (h : r+s=1) :
      affine t R d (r • a + s • b) = r • affine t R d a + s • affine t R d b := by
    have z : r = 1-s := by linarith
    rw [z]
    apply Prod.ext <;> dsimp [affine] <;> ring
  ext x
  constructor
  · rintro ⟨r,s,hr,hs,h,rfl⟩
    exact ⟨_,⟨r,s,hr,hs,h,rfl⟩,mix r s h⟩
  · rintro ⟨y,⟨r,s,hr,hs,h,rfl⟩,rfl⟩
    exact ⟨r,s,hr,hs,h,(mix r s h).symm⟩

theorem affine_ok (ok : admissible G p) (t r : ℝ) (hd : 0 < d) :
    admissible G (affine t r d ∘ p) := by
  have mul (a b : Point) :
      slopeProduct (affine t r d a) (affine t r d b) = d^2 * slopeProduct a b := by
    dsimp [slopeProduct,affine]; ring
  have sign (a b c z : Point) :
      sameSlopeSign (affine t r d a) (affine t r d b) (affine t r d c) (affine t r d z) →
        sameSlopeSign a b c z := by
    unfold sameSlopeSign
    rw [mul,mul,mul_mul_mul_comm]
    intro h; exact pos_of_mul_pos_right h (by positivity)
  refine ⟨(affine_inj t r hd).comp ok.1,?_,?_,?_,?_⟩
  · intro i j e
    simp only [Function.comp_apply,mul]
    exact mul_ne_zero (by positivity) (ok.2.1 i j e)
  · intro i j k e ki kj mem
    simp only [Function.comp_apply,affine_segment] at mem
    obtain ⟨y,hy,eq⟩ := mem
    exact ok.2.2.1 i j k e ki kj ((affine_inj t r hd eq) ▸ hy)
  · intro i j k l ij kl a b same
    have dis := ok.2.2.2.1 i j k l ij kl a b (sign _ _ _ _ same)
    simp only [Function.comp_apply,affine_segment]
    exact Set.disjoint_image_of_injective (affine_inj t r hd) dis
  · intro i j k ij jk ki bad
    exact ok.2.2.2.2 i j k ij jk ki ⟨sign _ _ _ _ bad.1, sign _ _ _ _ bad.2⟩

def block (t r d : ℝ) : Fin 4 → Point := affine t r d ∘ integral ∘ blockPoints

theorem complete_block (t r : ℝ) (hd : 0 < d) :
    admissible (⊤ : SimpleGraph (Fin 4)) (block t r d) := by
  have h : Cert blockPoints (fun i j => i ≠ j) := by
    dsimp only [Cert,oneSide]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel
  exact affine_ok (sound (⊤ : SimpleGraph (Fin 4)) blockPoints h) t r hd

def behind (p : Fin n → Point) (v : Fin n) : Prop :=
  ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 3*a+2*b ≤ 0 ∧
    ∀ i, a*(p i).1 + b*(p i).2 ≤ a*(p v).1 + b*(p v).2

def back (p : Fin n → Point) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (behind p)

theorem mem_back {i : Fin n} : i ∈ back p ↔ behind p i := by
  classical
  simp [back]

theorem back_subset (p : Fin n → Point) : back p ⊆ boundary p := by
  intro i hi
  obtain ⟨a,b,z,_,le⟩ := mem_back.mp hi
  exact mem_boundary.mpr ⟨a,b,z,le⟩

structure Front (G : SimpleGraph (Fin n)) (p : Fin n → Point)
    (u v : Fin n) (t r d : ℝ) : Prop where
  ok : admissible G p
  edge : G.Adj u v
  pos : 0 < d
  pu : p u = (t+5*d,r)
  pv : p v = (t,r+5*d)
  along : ∀ i, (p i).1 + (p i).2 ≤ t+r+5*d
  across : ∀ i, 2*t-3*r-15*d ≤ 2*(p i).1 - 3*(p i).2 ∧ 2*(p i).1 - 3*(p i).2 ≤ 2*t-3*r+10*d


def emb (i : Fin n) : Fin (n+2) := ⟨i.val,by omega⟩
def uNew (n : ℕ) : Fin (n+2) := ⟨n,by omega⟩
def vNew (n : ℕ) : Fin (n+2) := ⟨n+1,by omega⟩

def old (i : Fin (n+2)) : Prop := i.val < n
instance (i : Fin (n+2)) : Decidable (old i) := by unfold old; infer_instance

def idx (u : Fin n) (i : Fin (n+2)) : Fin n := if h : old i then ⟨i.val,h⟩ else u

def corner (u v : Fin n) (i : Fin (n+2)) : Prop :=
  i = emb u ∨ i = emb v ∨ ¬ old i

def tag (u v : Fin n) (i : Fin (n+2)) : Fin 4 :=
  if i = emb u then 0 else if i = emb v then 1 else if i.val=n then 2 else 3

def layout (p : Fin n → Point) (u : Fin n) (t r d : ℝ) (i : Fin (n+2)) : Point :=
  if old i then p (idx u i) else if i.val=n then (t+11*d,r+4*d) else (t+6*d,r+9*d)

def attach (G : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin (n+2)) where
  Adj i j := (old i ∧ old j ∧ G.Adj (idx u i) (idx u j)) ∨
    (corner u v i ∧ corner u v j ∧ i ≠ j ∧ ¬(old i ∧ old j))
  symm := ⟨by
    rintro i j (⟨a,b,c⟩|⟨a,b,c,x⟩)
    · exact .inl ⟨b,a,c.symm⟩
    · exact .inr ⟨b,a,c.symm,fun h => x h.symm⟩⟩
  loopless := ⟨by rintro i (⟨_,_,a⟩|⟨_,_,a,_⟩); exact a.ne rfl; exact a rfl⟩

variable {i j k l : Fin (n+2)}

theorem basic (i : Fin n) : old (emb i) := i.isLt

theorem emb_inj : Function.Injective (emb (n:=n)) := by
  intro i j h
  have h1 := congrArg Fin.val h
  exact Fin.ext h1

theorem emb_idx (u : Fin n) (h : old i) : emb (idx u i) = i := by
  simp [idx,h,emb]

theorem idx_emb (u j : Fin n) : idx u (emb j) = j :=
  emb_inj (emb_idx u (basic _))

theorem idx_ne (u : Fin n) (a : old i) (b : old j) (ne : i ≠ j) : idx u i ≠ idx u j :=
  fun e => ne ((emb_idx u a).symm.trans ((congrArg emb e).trans (emb_idx u b)))

theorem layout_old (p : Fin n → Point) (u : Fin n) (t r d : ℝ) (a : old i) :
    layout p u t r d i = p (idx u i) := if_pos a

theorem layout_emb (p : Fin n → Point) (u : Fin n) (t r d : ℝ) (i : Fin n) :
    layout p u t r d (emb i) = p i := by rw [layout_old _ _ _ _ _ (basic _),idx_emb]

theorem layout_u (p : Fin n → Point) (u : Fin n) (t r d : ℝ) :
    layout p u t r d (uNew n) = (t+11*d,r+4*d) := by simp [layout,old,uNew]

theorem layout_v (p : Fin n → Point) (u : Fin n) (t r d : ℝ) :
    layout p u t r d (vNew n) = (t+6*d,r+9*d) := by simp [layout,old,vNew]

theorem fresh (h : ¬old i) : i = uNew n ∨ i = vNew n := by
  change ¬i.val < n at h
  apply or_iff_not_imp_left.mpr
  intro a
  apply Fin.ext
  have ne : i.val ≠ n := fun e => a (Fin.ext e)
  change i.val = n+1
  omega

theorem corner_cases (h : corner u v i) :
    i = emb u ∨ i = emb v ∨ i = uNew n ∨ i = vNew n :=
  h.imp_right (Or.imp_right fresh)

theorem tag_ne (a : corner u v i) (b : corner u v j) (ne : i ≠ j) :
    tag u v i ≠ tag u v j := by
  unfold tag
  have ca := corner_cases a
  have cb := corner_cases b
  have xu : (uNew n).val=n := rfl
  have xv : (vNew n).val=n+1 := rfl
  split_ifs <;> omega

theorem layout_corner (F : Front G p u v t r d) (h : corner u v i) :
    layout p u t r d i = block t r d (tag u v i) := by
  have ne : emb v ≠ emb u := emb_inj.ne F.edge.ne.symm
  have f (x : Fin n) : uNew n ≠ emb x := by
    intro eq
    have e : n = x.val := congrArg Fin.val eq
    omega
  have g (x : Fin n) : vNew n ≠ emb x := by
    intro eq
    have e : n+1 = x.val := congrArg Fin.val eq
    omega
  rcases corner_cases h with rfl|rfl|rfl|rfl
  · rw [layout_emb,F.pu]
    norm_num [tag,block,affine,integral,blockPoints,mul_comm]
  · rw [layout_emb,F.pv]
    norm_num [tag,ne,block,affine,integral,blockPoints,mul_comm]
  · rw [layout_u]
    simp only [tag,if_neg (f _),show (uNew n).val = n from rfl,if_true]
    norm_num [block,affine,integral,show blockPoints 2 = (11,4) by rfl,mul_comm]
  · rw [layout_v]
    simp only [tag,if_neg (g _),show (vNew n).val = n+1 from rfl,Nat.succ_ne_self,if_false]
    norm_num [block,affine,integral,show blockPoints 3 = (6,9) by rfl,mul_comm]

theorem old_adj (e : (attach G u v).Adj i j) (a : old i) (b : old j) :
    G.Adj (idx u i) (idx u j) := by
  rcases e with x|x
  · exact x.2.2
  · exact (x.2.2.2 ⟨a,b⟩).elim

theorem corner_edge (e : (attach G u v).Adj i j) (h : ¬(old i ∧ old j)) :
    corner u v i ∧ corner u v j := by
  rcases e with x|x
  · exact (h ⟨x.1,x.2.1⟩).elim
  · exact ⟨x.1,x.2.1⟩


section
local notation "Q" => layout p u t r d
local notation "B" => (t+r+5*d)

def sumxy (a : Point) := a.1 + a.2

theorem old_sum (F : Front G p u v t r d) (a : old i) : sumxy (Q i) ≤ B := by
  rw [layout_old _ _ _ _ _ a]
  exact F.along _

theorem fresh_sum (F : Front G p u v t r d) (a : ¬old i) : B < sumxy (Q i) := by
  rcases fresh a with rfl|rfl <;> simp only [layout_u,layout_v,sumxy] <;> linarith [F.pos]

theorem corner_sum (F : Front G p u v t r d) (a : corner u v i) : B ≤ sumxy (Q i) := by
  rcases a with rfl|rfl|a
  · rw [layout_emb,F.pu]; dsimp [sumxy]; linarith
  · rw [layout_emb,F.pv]; dsimp [sumxy]; linarith
  · exact (fresh_sum F a).le

theorem old_seg (F : Front G p u v t r d) (a : old i) (b : old j)
    {z : Point} (h : z ∈ openSegment ℝ (Q i) (Q j)) : sumxy z ≤ B := by
  obtain ⟨x,y,hx,hy,e,rfl⟩ := h
  have bound := add_le_add (mul_le_mul_of_nonneg_left (old_sum F a) hx.le)
    (mul_le_mul_of_nonneg_left (old_sum F b) hy.le)
  rw [← add_mul,e,one_mul] at bound
  dsimp [sumxy] at bound ⊢
  linarith only [bound]

theorem new_seg (F : Front G p u v t r d) (e : (attach G u v).Adj i j)
    (ab : ¬(old i ∧ old j)) {z : Point} (h : z ∈ openSegment ℝ (Q i) (Q j)) :
    B < sumxy z := by
  obtain ⟨a,b⟩ := corner_edge e ab
  obtain ⟨x,y,hx,hy,eq,rfl⟩ := h
  have bound : x*B + y*B < x*sumxy (Q i) + y*sumxy (Q j) := by
    rcases not_and_or.mp ab with na|nb
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (fresh_sum F na) hx)
        (mul_le_mul_of_nonneg_left (corner_sum F b) hy.le)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (corner_sum F a) hx.le)
        (mul_lt_mul_of_pos_left (fresh_sum F nb) hy)
  rw [← add_mul,eq,one_mul] at bound
  dsimp [sumxy] at bound ⊢
  linarith only [bound]

end

section
local notation "Q" => layout p u t r d

theorem attach_ok (F : Front G p u v t r d) : admissible (attach G u v) Q := by
  have K := complete_block t r F.pos
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j eq
    by_cases a : old i
    · by_cases b : old j
      · rw [layout_old _ _ _ _ _ a,layout_old _ _ _ _ _ b] at eq
        exact (emb_idx u a).symm.trans ((congrArg emb (F.ok.1 eq)).trans (emb_idx u b))
      · exact False.elim ((fresh_sum F b).not_ge (eq ▸ old_sum F a))
    · by_cases b : old j
      · exact False.elim ((fresh_sum F a).not_ge (eq.symm ▸ old_sum F b))
      · have ci : corner u v i := .inr (.inr a)
        have cj : corner u v j := .inr (.inr b)
        rw [layout_corner F ci,layout_corner F cj] at eq
        exact of_not_not fun h => tag_ne ci cj h (K.1 eq)
  · intro i j e
    by_cases ab : old i ∧ old j
    · rw [layout_old _ _ _ _ _ ab.1,layout_old _ _ _ _ _ ab.2]
      exact F.ok.2.1 _ _ (old_adj e ab.1 ab.2)
    · obtain ⟨ci,cj⟩ := corner_edge e ab
      rw [layout_corner F ci,layout_corner F cj]
      exact K.2.1 _ _ (tag_ne ci cj e.ne)
  · intro i j k e ki kj mem
    by_cases ab : old i ∧ old j
    · by_cases c : old k
      · rw [layout_old _ _ _ _ _ ab.1,layout_old _ _ _ _ _ ab.2,layout_old _ _ _ _ _ c] at mem
        exact F.ok.2.2.1 _ _ _ (old_adj e ab.1 ab.2) (idx_ne u c ab.1 ki)
          (idx_ne u c ab.2 kj) mem
      · exact (fresh_sum F c).not_ge (old_seg F ab.1 ab.2 mem)
    · by_cases c : old k
      · exact (new_seg F e ab mem).not_ge (old_sum F c)
      · obtain ⟨ci,cj⟩ := corner_edge e ab
        have ck : corner u v k := .inr (.inr c)
        rw [layout_corner F ci,layout_corner F cj,layout_corner F ck] at mem
        exact K.2.2.1 _ _ _ (tag_ne ci cj e.ne) (tag_ne ck ci ki) (tag_ne ck cj kj) mem
  · intro i j k l e f a b same
    by_cases ij : old i ∧ old j
    · by_cases kl : old k ∧ old l
      · rw [layout_old _ _ _ _ _ ij.1,layout_old _ _ _ _ _ ij.2,
            layout_old _ _ _ _ _ kl.1,layout_old _ _ _ _ _ kl.2] at same ⊢
        exact F.ok.2.2.2.1 _ _ _ _ (old_adj e ij.1 ij.2) (old_adj f kl.1 kl.2)
          (a.imp (idx_ne u ij.1 kl.1) (idx_ne u ij.2 kl.2))
          (b.imp (idx_ne u ij.1 kl.2) (idx_ne u ij.2 kl.1)) same
      · exact Set.disjoint_left.mpr fun _ x y => (new_seg F f kl y).not_ge (old_seg F ij.1 ij.2 x)
    · by_cases kl : old k ∧ old l
      · exact Set.disjoint_left.mpr fun _ x y => (new_seg F e ij x).not_ge (old_seg F kl.1 kl.2 y)
      · obtain ⟨ci,cj⟩ := corner_edge e ij
        obtain ⟨ck,cl⟩ := corner_edge f kl
        rw [layout_corner F ci,layout_corner F cj,layout_corner F ck,layout_corner F cl] at same ⊢
        exact K.2.2.2.1 _ _ _ _ (tag_ne ci cj e.ne) (tag_ne ck cl f.ne)
          (a.imp (tag_ne ci ck) (tag_ne cj cl)) (b.imp (tag_ne ci cl) (tag_ne cj ck)) same
  · intro i j k e f g same
    by_cases h : old i ∧ old j ∧ old k
    · obtain ⟨a,b,c⟩ := h
      rw [layout_old _ _ _ _ _ a,layout_old _ _ _ _ _ b,layout_old _ _ _ _ _ c] at same
      exact F.ok.2.2.2.2 _ _ _ (old_adj e a b) (old_adj f b c) (old_adj g c a) same
    · have h' : corner u v i ∧ corner u v j ∧ corner u v k := by
        rcases not_and_or.mp h with a|bc
        · exact ⟨.inr (.inr a),(corner_edge e fun o => a o.1).2,(corner_edge g fun o => a o.2).1⟩
        rcases not_and_or.mp bc with b|c
        · exact ⟨(corner_edge e fun o => b o.2).1,.inr (.inr b),(corner_edge f fun o => b o.1).2⟩
        · exact ⟨(corner_edge g fun o => c o.1).2,(corner_edge f fun o => c o.2).1,.inr (.inr c)⟩
      obtain ⟨ci,cj,ck⟩ := h'
      rw [layout_corner F ci,layout_corner F cj,layout_corner F ck] at same
      exact K.2.2.2.2 _ _ _ (tag_ne ci cj e.ne) (tag_ne cj ck f.ne) (tag_ne ck ci g.ne) same

end

def adjVal (G : SimpleGraph (Fin n)) (i j : Fin n) : ℕ := by
  classical
  exact if G.Adj i j then 1 else 0

def row (G : SimpleGraph (Fin n)) (i : Fin n) := ∑ j : Fin n, adjVal G i j

theorem doubled (G : SimpleGraph (Fin n)) : 2*G.edgeSet.ncard = ∑ i : Fin n, row G i := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  change 2*G.edgeFinset.card = _
  rw [SimpleGraph.two_mul_card_edgeFinset]
  have h := Finset.natCast_card_filter (R := ℕ)
    (fun ij : Fin n × Fin n => G.Adj ij.1 ij.2) Finset.univ
  rw [Nat.cast_id, Fintype.sum_prod_type] at h
  exact h

theorem expand_sum (f : Fin (n+2) → ℕ) :
    ∑ i, f i = (∑ i : Fin n, f (emb i)) + f (uNew n) + f (vNew n) := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  rfl

theorem no_u : ¬old (uNew n) := by simp [old,uNew]
theorem no_v : ¬old (vNew n) := by simp [old,vNew]
theorem uv_ne : uNew n ≠ vNew n := by simp [uNew,vNew]

theorem val_emb (G : SimpleGraph (Fin n)) (u v i j : Fin n) :
    adjVal (attach G u v) (emb i) (emb j) = adjVal G i j := by
  classical
  simp [adjVal,attach,basic,idx_emb]

theorem val_new (G : SimpleGraph (Fin n)) (ne : u ≠ v) (i : Fin n) (a : ¬old j) :
    adjVal (attach G u v) (emb i) j =
      (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
  classical
  have neq : emb i ≠ j := fun eq => a (eq ▸ basic i)
  have f : (attach G u v).Adj (emb i) j ↔ i=u ∨ i=v := by
    simp [attach,corner,basic,a,neq,emb_inj.eq_iff]
  simp only [adjVal,f]
  split_ifs <;> grind

theorem val_symm (G : SimpleGraph (Fin n)) (i j : Fin n) : adjVal G i j = adjVal G j i := by
  classical
  simp only [adjVal,G.adj_comm]

theorem new_row (G : SimpleGraph (Fin n)) (ne : u ≠ v) (a : ¬old j) :
    row (attach G u v) j = 3 := by
  classical
  have s (i : Fin n) := (val_symm (attach G u v) j (emb i)).trans (val_new G ne i a)
  have t (k : Fin (n+2)) (b : ¬old k) :
      adjVal (attach G u v) j k = if j=k then 0 else 1 := by
    simp [adjVal,attach,a,b,corner]
  rw [row,expand_sum,t _ no_u,t _ no_v]
  simp only [s,Finset.sum_add_distrib]
  rcases fresh a with rfl|rfl <;> simp [uv_ne,uv_ne.symm]

theorem attach_count (G : SimpleGraph (Fin n)) (ne : u ≠ v) :
    (attach G u v).edgeSet.ncard = G.edgeSet.ncard + 5 := by
  have old_row (i : Fin n) :
      row (attach G u v) (emb i) = row G i +
        ((if i=u then 1 else 0) + (if i=v then 1 else 0)) +
        ((if i=u then 1 else 0) + (if i=v then 1 else 0)) := by
    rw [row,expand_sum,val_new G ne _ no_u,val_new G ne _ no_v]
    simp only [val_emb,row]
  have h := doubled (attach G u v)
  rw [expand_sum,new_row G ne no_u,new_row G ne no_v] at h
  simp only [old_row,Finset.sum_add_distrib,← doubled] at h
  simp at h
  omega

theorem attach_front (F : Front G p u v t r d) :
    Front (attach G u v) (layout p u t r d) (uNew n) (vNew n) (t+6*d) (r+4*d) d := by
  refine ⟨attach_ok F,?_,F.pos,?_,?_,?_,?_⟩
  · exact Or.inr ⟨.inr (.inr no_u),.inr (.inr no_v),uv_ne,fun e => no_u e.1⟩
  · rw [layout_u]; congr 1; ring
  · rw [layout_v]; congr 1; ring
  · intro i
    by_cases h : old i
    · rw [layout_old _ _ _ _ _ h]
      linarith [F.along (idx u i),F.pos]
    rcases fresh h with rfl|rfl <;> simp only [layout_u,layout_v] <;> linarith
  · intro i
    by_cases h : old i
    · rw [layout_old _ _ _ _ _ h]
      constructor <;> linarith [(F.across (idx u i)).1,(F.across (idx u i)).2]
    rcases fresh h with rfl|rfl <;> simp only [layout_u,layout_v] <;>
      constructor <;> linarith [F.pos]

theorem anchors_back (F : Front G p u v t r d) : u ∈ back p ∧ v ∈ back p := by
  constructor
  · refine mem_back.mpr ⟨2,-3,by norm_num,by norm_num,?_⟩
    intro i
    rw [F.pu]; dsimp; linarith [(F.across i).2]
  · refine mem_back.mpr ⟨-2,3,by norm_num,by norm_num,?_⟩
    intro i
    rw [F.pv]; dsimp; linarith [(F.across i).1]

theorem back_embed (F : Front G p u v t r d) {i : Fin n} (h : i ∈ back p) :
    emb i ∈ back (layout p u t r d) := by
  obtain ⟨a,b,z,neg,bound⟩ := mem_back.mp h
  refine mem_back.mpr ⟨a,b,z,neg,?_⟩
  intro j
  rw [layout_emb]
  by_cases hj : old j
  · rw [layout_old _ _ _ _ _ hj]; exact bound _
  have sub := mul_nonpos_of_nonpos_of_nonneg neg F.pos.le
  rcases fresh hj with rfl|rfl
  · have e := bound u
    rw [F.pu] at e
    rw [layout_u]
    dsimp at e ⊢
    linarith only [e,sub]
  · have e := bound v
    rw [F.pv] at e
    rw [layout_v]
    dsimp at e ⊢
    linarith only [e,sub]

theorem back_count (F : Front G p u v t r d) :
    (back p).card + 2 ≤ (back (layout p u t r d)).card := by
  have a := anchors_back (attach_front F)
  have incl : insert (uNew n) (insert (vNew n) ((back p).image emb)) ⊆
      back (layout p u t r d) := by
    refine Finset.insert_subset_iff.mpr ⟨a.1,Finset.insert_subset_iff.mpr ⟨a.2,?_⟩⟩
    exact Finset.image_subset_iff.mpr (fun _ x => back_embed F x)
  have miss (i : Fin (n+2)) (h : ¬old i) : i ∉ (back p).image emb := by
    intro mem
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
    exact h (basic j)
  have card := Finset.card_le_card incl
  rw [Finset.card_insert_of_notMem (by simp [uv_ne,miss _ no_u]),
    Finset.card_insert_of_notMem (miss _ no_v),Finset.card_image_of_injective _ emb_inj] at card
  exact card

def Good (n b : ℕ) : Prop :=
  ∃ (H : SimpleGraph (Fin n)) (q : Fin n → Point) (i j : Fin n) (x y z : ℝ),
    Front H q i j x y z ∧ b ≤ (back q).card ∧ 2*H.edgeSet.ncard + 3*b + 8 + b%2 = 8*n

theorem step {b : ℕ} (h : Good n b) : Good (n+2) (b+2) := by
  obtain ⟨H,q,i,j,x,y,z,F,a,e⟩ := h
  refine ⟨_,_,_,_,_,_,_,attach_front F,?_,?_⟩
  · exact (Nat.add_le_add_right a 2).trans (back_count F)
  · rw [attach_count H F.edge.ne]
    omega

/- A positive rescaling preserves all the signs used in the certificate. -/
private def Scale (x y : ℝ) : Prop := ∃ r : ℝ, 0 < r ∧ x = r * y

private theorem Scale.refl (x : ℝ) : Scale x x := ⟨1, one_pos, (one_mul _).symm⟩

private theorem Scale.neg {x y : ℝ} (h : Scale x y) : Scale (-x) (-y) := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, hr, (mul_neg r y).symm⟩

private theorem Scale.mul {x y z w : ℝ} (h : Scale x y) (k : Scale z w) :
    Scale (x*z) (y*w) := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := k
  exact ⟨r*s, mul_pos hr hs, by ring⟩

private theorem Scale.pos {x y : ℝ} (h : Scale x y) : 0 < x ↔ 0 < y := by
  obtain ⟨r, hr, rfl⟩ := h
  exact mul_pos_iff_of_pos_left hr

private theorem Scale.ne {x y : ℝ} (h : Scale x y) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨r, hr, rfl⟩ := h
  exact mul_ne_zero hr.ne' hy

private theorem Scale.side {x y z w : ℝ} (h : Scale x y) (k : Scale z w)
    (s : oneSide y w) : oneSide x z := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨u, hu, rfl⟩ := k
  rcases s with ⟨hy,hw,hyw⟩|⟨hy,hw,hyw⟩
  · exact Or.inl ⟨mul_nonneg hr.le hy, mul_nonneg hu.le hw,
      hyw.imp (mul_pos hr) (mul_pos hu)⟩
  · exact Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hr.le hy,
      mul_nonpos_of_nonneg_of_nonpos hu.le hw,
      hyw.imp (mul_neg_of_pos_of_neg hr) (mul_neg_of_pos_of_neg hu)⟩

private theorem scale_of_pos {x y : ℝ} (h : 0 < x*y) : Scale x y := by
  have ny := right_ne_zero_of_mul h.ne'
  exact ⟨x/y, (div_pos_iff.mpr (mul_pos_iff.mp h)), (div_mul_cancel₀ _ ny).symm⟩

private theorem scale_mix {x y t : ℝ} (ht : 0 ≤ t) (hu : t < 1)
    (h : 0 < x*y) (c : Prop) [Decidable c] :
    Scale ((1-t)*x+t*y) (if c then x else y) := by
  apply scale_of_pos
  split
  · have hx := left_ne_zero_of_mul h.ne'
    nlinarith [mul_pos (sub_pos.mpr hu) (sq_pos_of_ne_zero hx), mul_nonneg ht h.le]
  · nlinarith [mul_pos (sub_pos.mpr hu) h, mul_nonneg ht (sq_nonneg y)]

private def param (i : ℕ) : ℝ := (i:ℝ) / ((i:ℝ)+1)
private theorem param_nonneg (i : ℕ) : 0 ≤ param i := by unfold param; positivity
private theorem param_lt (i : ℕ) : param i < 1 := by
  unfold param
  exact (div_lt_one (by positivity)).mpr (by linarith)

private theorem param_mono : StrictMono param := by
  intro i j h
  have h' : (i : ℝ) < j := by exact_mod_cast h
  unfold param
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private theorem det_swap12 (a b c : Point) : det b a c = - det a b c := by
  dsimp [det]; ring

private theorem det_swap23 (a b c : Point) : det a c b = - det a b c := by
  dsimp [det]; ring


namespace Hull5

private def refPoints : Fin 7 → ℤ×ℤ := ![(268356, 0), (0, 268356), (-98439, 110424), (-147345, -66768), (-53295, -84744), (-65835, 26964), (-66462, 27392)]
private def mask : Fin 6 → ℕ := ![62, 36, 24, 48, 32, 0]
private def label (i : ℕ) : Fin 6 := ⟨min i 5,by omega⟩
private def rel (i j : ℕ) : Prop :=
  label i≠label j ∧ (mask (min (label i) (label j))).testBit (max (label i) (label j)).val=true
private def graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := rel i.val j.val
  symm := ⟨by
    intro i j h
    unfold rel at h ⊢
    rw [min_comm, max_comm, ne_comm]
    exact h⟩
  loopless := ⟨by simp [rel]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 16384 in
private theorem ref_good : Cert refPoints (fun i j => rel i.val j.val) := by
  dsimp only [Cert, rel, oneSide]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private instance decAdj (n : ℕ) : DecidableRel (graph n).Adj :=
  fun i j => by change Decidable (rel i.val j.val); unfold rel; infer_instance
private instance relDec (i j : ℕ) : Decidable (rel i j) := by
  unfold rel
  infer_instance

private def entry (i j : ℕ) : ℕ := if rel i j then 1 else 0

private theorem entry_symm (i j : ℕ) : entry i j = entry j i := by
  have eq : rel i j ↔ rel j i := by unfold rel; rw [min_comm, max_comm, ne_comm]
  simp only [entry, eq]

private theorem count_eq (n : ℕ) :
    2 * (graph n).edgeFinset.card =
      ∑ i : Fin n, ∑ j : Fin n, entry i.val j.val := by
  rw [SimpleGraph.two_mul_card_edgeFinset]
  have h := Finset.natCast_card_filter (R := ℕ)
    (fun ij : Fin n × Fin n => (graph n).Adj ij.1 ij.2) Finset.univ
  rw [Nat.cast_id, Fintype.sum_prod_type] at h
  exact h

private theorem row_eq (n : ℕ) (hn : 5 ≤ n) :
    (∑ i : Fin n, entry i.val 5) = 4 := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have h : entry n 5 = 0 := by simp [entry, rel, label, min_eq_right hn]
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, entry i.val 5) + entry n 5 = 4
    rw [h,ih]

private theorem edge_step (n : ℕ) (hn : 5 ≤ n) :
    (graph (n+1)).edgeFinset.card = (graph n).edgeFinset.card + 4 := by
  have e : ∀ i, entry i n = entry i 5 := by
    intro i
    have eq : label n = label 5 := by simp [label, min_eq_right hn]
    simp [entry, rel, eq]
  have h := count_eq (n+1)
  rw [Fin.sum_univ_castSucc] at h
  have r : (∑ j : Fin (n+1), entry (Fin.last n).val j.val) = 4 := by
    simp_rw [Fin.val_last, entry_symm n, e]
    exact row_eq _ (by omega)
  rw [r] at h
  conv_rhs at h =>
    lhs
    arg 2
    ext i
    rw [Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,e]
  simp only [Fin.val_castSucc, Finset.sum_add_distrib, row_eq n hn, ← count_eq] at h
  omega

private def pick (m i : ℕ) : Fin 7 :=
  if h : i < 5 then ⟨i, by omega⟩ else if i ≤ m then 5 else 6

private def anchor (i : Fin 7) : Point := integral (refPoints i)
private def twin (t : ℝ) : Point := (1-t) • anchor 5 + t • anchor 6

private def place (i : ℕ) : Point :=
  if h : i < 5 then anchor ⟨i, by omega⟩ else twin (param i)

private theorem place_base (m i : ℕ) (h : i < 5) : place i = anchor (pick m i) := by
  simp [place, pick, h]

private theorem pick_base (m i : ℕ) (h : i < 5) : (pick m i).val < 5 := by
  simp [pick, h]

private theorem pick_tail (m i : ℕ) (h : 5 ≤ i) :
    anchor (pick m i) = if i ≤ m then anchor 5 else anchor 6 := by
  simp [pick, not_lt.mpr h, apply_ite anchor]

private theorem place_tail (i : ℕ) (h : 5 ≤ i) : place i = twin (param i) := by
  simp [place, not_lt.mpr h]

private theorem fixed_coords (a : Fin 7) (ha : a.val < 5) :
    0 < ((anchor 5).1-(anchor a).1)*((anchor 6).1-(anchor a).1) ∧
    0 < ((anchor 5).2-(anchor a).2)*((anchor 6).2-(anchor a).2) := by
  have check : ∀ i : Fin 7, i.val < 5 →
      0 < ((refPoints 5).1-(refPoints i).1)*((refPoints 6).1-(refPoints i).1) ∧
      0 < ((refPoints 5).2-(refPoints i).2)*((refPoints 6).2-(refPoints i).2) := by
    decide +kernel
  dsimp only [anchor, integral]
  exact_mod_cast check a ha

private theorem fixed_dets (a b : Fin 7) (ha : a.val < 5) (hb : b.val < 5) (ab : a ≠ b) :
    0 < det (anchor a) (anchor b) (anchor 5)*det (anchor a) (anchor b) (anchor 6) := by
  have check : ∀ i j : Fin 7, i.val < 5 → j.val < 5 → i ≠ j →
      0 < det (refPoints i) (refPoints j) (refPoints 5)*
        det (refPoints i) (refPoints j) (refPoints 6) := by
    decide +kernel
  unfold anchor
  rw [det_cast,det_cast]
  exact_mod_cast check a b ha hb ab

private theorem coords_base (m a j : ℕ) (ha : a < 5) :
    Scale ((place j).1-(place a).1)
      ((anchor (pick m j)).1-(anchor (pick m a)).1) ∧
    Scale ((place j).2-(place a).2)
      ((anchor (pick m j)).2-(anchor (pick m a)).2) := by
  rw [place_base m a ha]
  by_cases hj : j < 5
  · rw [place_base m j hj]
    exact ⟨Scale.refl _, Scale.refl _⟩
  rw [place_tail j (by omega), pick_tail m j (by omega)]
  obtain ⟨hx, hy⟩ := fixed_coords _ (pick_base m a ha)
  have ex := scale_mix (param_nonneg j) (param_lt j) hx (j ≤ m)
  have ey := scale_mix (param_nonneg j) (param_lt j) hy (j ≤ m)
  dsimp only [twin, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  split <;> rename_i h <;> simp only [h, if_true, if_false] at ex ey
  all_goals
    constructor
    · convert ex using 1
      ring
    · convert ey using 1
      ring

private theorem scale_slope (m i j : ℕ) (h : rel i j) :
    Scale (slopeProduct (place i) (place j))
      (slopeProduct (anchor (pick m i)) (anchor (pick m j))) := by
  by_cases hi : i < 5
  · obtain ⟨hx,hy⟩ := coords_base m i j hi
    exact hx.mul hy
  have hj : j < 5 := by
    by_contra hj
    exact h.1 (Fin.ext (by simp [label, min_eq_right (not_lt.mp hi), min_eq_right (not_lt.mp hj)]))
  obtain ⟨hx,hy⟩ := coords_base m j i hj
  simpa only [slopeProduct, neg_sub] using hx.neg.mul hy.neg

private theorem det_twins (a : Point) (s t : ℝ) :
    det a (twin s) (twin t) = (t-s) * det a (anchor 5) (anchor 6) := by
  dsimp [det, twin, Prod.smul_fst, Prod.smul_snd]
  ring

private theorem det_fixed_pair (m i j k : ℕ) (hi : i < 5) (hj : j < 5) :
    Scale (det (place i) (place j) (place k))
      (det (anchor (pick m i)) (anchor (pick m j)) (anchor (pick m k))) := by
  rw [place_base m i hi, place_base m j hj]
  by_cases hk : k < 5
  · rw [place_base m k hk]
    exact Scale.refl _
  by_cases h : pick m i = pick m j
  · rw [h]; simp only [det,sub_self,zero_mul]; exact Scale.refl _
  have ok := fixed_dets _ _ (pick_base m i hi) (pick_base m j hj) h
  rw [place_tail k (by omega), pick_tail m k (by omega)]
  unfold twin
  rw [det_mix _ _ _ _ (sub_add_cancel 1 (param k))]
  have e := scale_mix (param_nonneg k) (param_lt k) ok (k ≤ m)
  split <;> rename_i hh <;> simpa only [hh, if_true, if_false] using e

private theorem det_two_tails (m i j k : ℕ) (hj : 5 ≤ j) (hk : 5 ≤ k)
    (inj : pick m j = pick m k → j = k) :
    Scale (det (place i) (place j) (place k))
      (det (place i) (anchor (pick m j)) (anchor (pick m k))) := by
  rw [place_tail j hj, place_tail k hk, det_twins, pick_tail m j hj, pick_tail m k hk]
  by_cases eq : j = k
  · subst k
    simp only [sub_self, zero_mul]
    have z : ∀ a b : Point, det a b b = 0 := by intro a b; dsimp [det]; ring
    rw [z]
    exact Scale.refl _
  have ne := mt inj eq
  simp only [pick, not_lt.mpr hj, not_lt.mpr hk, dite_false] at ne
  by_cases jm : j ≤ m <;> by_cases km : k ≤ m
  · exact (ne (by simp [jm, km])).elim
  · simp only [jm, km, if_true, if_false]
    exact ⟨_, sub_pos.mpr (param_mono (show j < k by omega)), rfl⟩
  · simp only [jm, km, if_true, if_false]
    rw [det_swap23 (place i) (anchor 5) (anchor 6)]
    exact ⟨_, sub_pos.mpr (param_mono (show k < j by omega)), by ring⟩
  · exact (ne (by simp [jm, km])).elim

private theorem det_fixed_first (m i j k : ℕ) (hi : i < 5)
    (inj : pick m j = pick m k → j = k) :
    Scale (det (place i) (place j) (place k))
      (det (anchor (pick m i)) (anchor (pick m j)) (anchor (pick m k))) := by
  by_cases hj : j < 5
  · exact det_fixed_pair m i j k hi hj
  by_cases hk : k < 5
  · rw [det_swap23 (place i) (place k) (place j),
        det_swap23 (anchor (pick m i)) (anchor (pick m k)) (anchor (pick m j))]
    exact (det_fixed_pair m i k j hi hk).neg
  have h := det_two_tails m i j k (not_lt.mp hj) (not_lt.mp hk) inj
  rw [place_base m i hi] at h ⊢
  exact h

private theorem fixed_end {i j : ℕ} (h : rel i j) : i < 5 ∨ j < 5 := by
  by_contra! h'
  exact h.1 (Fin.ext (by simp [label, min_eq_right h'.1, min_eq_right h'.2]))

private theorem det_scale (m i j k : ℕ) (h : rel i j)
    (ik : pick m i = pick m k → i = k) (jk : pick m j = pick m k → j = k) :
    Scale (det (place i) (place j) (place k))
      (det (anchor (pick m i)) (anchor (pick m j)) (anchor (pick m k))) := by
  rcases fixed_end h with hi|hj
  · exact det_fixed_first m i j k hi jk
  · rw [det_swap12 (place j) (place i) (place k),
        det_swap12 (anchor (pick m j)) (anchor (pick m i)) (anchor (pick m k))]
    exact (det_fixed_first m j i k hj ik).neg

private theorem label_pick (m i : ℕ) : label (pick m i).val = label i := by
  unfold pick label
  split_ifs <;> apply Fin.ext <;> simp <;> omega

private theorem project_edge (m i j : ℕ) (h : rel i j) :
    rel (pick m i).val (pick m j).val := by
  simpa only [rel, label_pick] using h

private theorem pick_val (m i : ℕ) :
    (pick m i).val = (if i < 5 then i else if i ≤ m then 5 else 6) := by
  unfold pick
  split_ifs <;> rfl

private theorem cross_inj {m i j k l : ℕ} (h : i < 5 ∨ j < 5) (g : k < 5 ∨ l < 5)
    (hm : m = min (max i j) (max k l)) (e : pick m i = pick m k) : i = k := by
  have val := congrArg Fin.val e
  rw [pick_val, pick_val] at val
  split_ifs at val <;> omega

private theorem symm_inj {i k : ℕ} {a b : Fin 7} (h : a = b → i = k) (e : b = a) :
    k = i := (h e.symm).symm

private theorem place_injective : Function.Injective place := by
  intro i j e
  have fixed : ∀ a b, a < 5 → place a = place b → a = b := by
    intro a b ha eq
    by_contra ne
    have pab : pick 0 a ≠ pick 0 b := by
      intro h
      have val := congrArg Fin.val h
      rw [pick_val, pick_val] at val
      split_ifs at val <;> omega
    have px : (anchor (pick 0 a)).1 ≠ (anchor (pick 0 b)).1 := by
      dsimp only [anchor, integral]
      exact_mod_cast ref_good.1 _ _ pab
    have h := (coords_base 0 a b ha).1.ne (sub_ne_zero.mpr px.symm)
    exact h (by rw [eq, sub_self])
  by_cases hi : i < 5
  · exact fixed i j hi e
  by_cases hj : j < 5
  · exact (fixed j i hj e.symm).symm
  rw [place_tail i (not_lt.mp hi), place_tail j (not_lt.mp hj)] at e
  have hx := congrArg Prod.fst e
  have e9 : (anchor 5).1 = -65835 := by
    dsimp only [anchor,integral]
    exact_mod_cast (show (refPoints 5).1 = -65835 from by decide +kernel)
  have e10 : (anchor 6).1 = -66462 := by
    dsimp only [anchor,integral]
    exact_mod_cast (show (refPoints 6).1 = -66462 from by decide +kernel)
  simp only [twin, Prod.fst_add, Prod.smul_fst, smul_eq_mul, e9, e10] at hx
  exact param_mono.injective (by linarith)

private theorem projected_slope {i j k l : ℕ} (m : ℕ) (ij : rel i j) (kl : rel k l)
    (s : sameSlopeSign (place i) (place j) (place k) (place l)) :
    0 < sl (refPoints (pick m i)) (refPoints (pick m j)) *
        sl (refPoints (pick m k)) (refPoints (pick m l)) := by
  have h := ((scale_slope m i j ij).mul (scale_slope m k l kl)).pos.mp s
  unfold anchor at h
  rw [sl_cast,sl_cast] at h
  exact_mod_cast h

private theorem placed_strict {i j : ℕ} (ij : rel i j) :
    slopeProduct (place i) (place j) ≠ 0 := by
  apply (scale_slope 0 i j ij).ne
  unfold anchor
  rw [sl_cast]
  exact_mod_cast ref_good.2.1 _ _ (project_edge 0 i j ij)

private theorem placed_clear {i j k : ℕ} (ij : rel i j) (ki : k ≠ i) (kj : k ≠ j) :
    place k ∉ openSegment ℝ (place i) (place j) := by
  let m := min (max i j) (max k 0)
  have ik : pick m i = pick m k → i = k :=
    cross_inj (fixed_end ij) (show k < 5 ∨ 0 < 5 from Or.inr (by decide)) rfl
  have jk : pick m j = pick m k → j = k :=
    cross_inj (fixed_end ij).symm (show k < 5 ∨ 0 < 5 from Or.inr (by decide))
      (by unfold m; rw [max_comm j i])
  intro inside
  refine (det_scale m i j k ij ik jk).ne ?_ (det_zero_on inside)
  unfold anchor
  rw [det_cast]
  exact_mod_cast ref_good.2.2.1 _ _ _ (project_edge m i j ij)
    (mt (symm_inj ik) ki) (mt (symm_inj jk) kj)

private theorem lift_side {m i j k l : ℕ} (ij : rel i j)
    (ik : pick m i = pick m k → i = k) (jk : pick m j = pick m k → j = k)
    (il : pick m i = pick m l → i = l) (jl : pick m j = pick m l → j = l)
    (side : oneSide
      (det (refPoints (pick m i)) (refPoints (pick m j)) (refPoints (pick m k)))
      (det (refPoints (pick m i)) (refPoints (pick m j)) (refPoints (pick m l)))) :
    Disjoint (openSegment ℝ (place i) (place j)) (openSegment ℝ (place k) (place l)) := by
  apply avoid
  apply (det_scale m i j k ij ik jk).side (det_scale m i j l ij il jl)
  unfold anchor
  rw [det_cast,det_cast]
  dsimp only [oneSide] at side ⊢
  exact_mod_cast side

private theorem placed_apart {i j k l : ℕ} (ij : rel i j) (kl : rel k l)
    (neq : i ≠ k ∨ j ≠ l) (rev : i ≠ l ∨ j ≠ k)
    (same : sameSlopeSign (place i) (place j) (place k) (place l)) :
    Disjoint (openSegment ℝ (place i) (place j)) (openSegment ℝ (place k) (place l)) := by
  let m := min (max i j) (max k l)
  have ik : pick m i = pick m k → i = k := cross_inj (fixed_end ij) (fixed_end kl) rfl
  have jk : pick m j = pick m k → j = k :=
    cross_inj (fixed_end ij).symm (fixed_end kl) (by unfold m; rw [max_comm j i])
  have il : pick m i = pick m l → i = l :=
    cross_inj (fixed_end ij) (fixed_end kl).symm (by unfold m; rw [max_comm l k])
  have jl : pick m j = pick m l → j = l :=
    cross_inj (fixed_end ij).symm (fixed_end kl).symm (by unfold m; rw [max_comm j i, max_comm l k])
  rcases ref_good.2.2.2.1 _ _ _ _ (project_edge m i j ij) (project_edge m k l kl)
    (neq.imp (mt ik) (mt jl)) (rev.imp (mt il) (mt jk)) (projected_slope m ij kl same) with h|h
  · exact lift_side ij ik jk il jl h
  · exact (lift_side kl (symm_inj ik) (symm_inj il) (symm_inj jk) (symm_inj jl) h).symm

private theorem placed_admissible (n : ℕ) :
    admissible (graph n) (fun i => place i.val) := by
  refine ⟨fun i j e => Fin.ext (place_injective e), ?_, ?_, ?_, ?_⟩
  · intro i j ij
    exact placed_strict ij
  · intro i j k ij ki kj
    exact placed_clear ij (mt Fin.ext ki) (mt Fin.ext kj)
  · intro i j k l ij kl ne nr
    exact placed_apart ij kl (ne.imp (mt Fin.ext) (mt Fin.ext)) (nr.imp (mt Fin.ext) (mt Fin.ext))
  · intro i j k ij jk ki t
    exact ref_good.2.2.2.2 _ _ _ (project_edge 0 _ _ ij) (project_edge 0 _ _ jk)
      (project_edge 0 _ _ ki) ⟨projected_slope 0 ij jk t.1, projected_slope 0 ij ki t.2⟩

theorem count (n : ℕ) (hn : 5 ≤ n) : (graph n).edgeSet.ncard = 4*n-12 := by
  rw [Set.ncard_eq_toFinset_card']
  change (graph n).edgeFinset.card = _
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [edge_step n hn,ih]
    omega

private def normal : Fin 5 → ℤ×ℤ := ![(1, -2), (-1, 1), (-2, 1), (-1, -1), (0, -1)]

private theorem certificate :
    ∀ i : Fin 5, ((normal i).1 ≠ 0 ∨ (normal i).2 ≠ 0) ∧
      3*(normal i).1+2*(normal i).2 ≤ 0 ∧
      ∀ j : Fin 7, (normal i).1 * (refPoints j).1 + (normal i).2 * (refPoints j).2 ≤
        (normal i).1 * (refPoints (pick 0 i)).1 + (normal i).2 * (refPoints (pick 0 i)).2 := by
  decide +kernel

theorem onBorder (n : ℕ) (hn : 5 ≤ n) :
    5 ≤ (back (fun i : Fin n => place i.val)).card := by
  have full : 5 = (Finset.univ : Finset (Fin 5)).card := by simp
  rw [full]
  apply Finset.card_le_card_of_injOn (Fin.castLE hn) _ (Fin.castLE_injective hn).injOn
  intro i _
  apply mem_back.mpr
  let a := ((normal i).1:ℝ)
  let b := ((normal i).2:ℝ)
  obtain ⟨nz,neg,h⟩ := certificate i
  have bound (j : Fin 7) : a*(anchor j).1 + b*(anchor j).2 ≤
      a*(anchor (pick 0 i)).1 + b*(anchor (pick 0 i)).2 := by
    dsimp only [a,b,anchor,integral]
    exact_mod_cast h j
  refine ⟨a,b,by unfold a b; exact_mod_cast nz,by unfold a b; exact_mod_cast neg,?_⟩
  intro j
  dsimp only [Fin.val_castLE]
  rw [place_base 0 i i.isLt]
  by_cases small : j.val < 5
  · rw [place_base 0 j small]
    exact bound _
  rw [place_tail j (not_lt.mp small)]
  have lo := mul_le_mul_of_nonneg_left (bound 5) (sub_nonneg.mpr (param_lt j).le)
  have hi := mul_le_mul_of_nonneg_left (bound 6) (param_nonneg j)
  dsimp only [twin,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [lo,hi]

private theorem region (i : ℕ) :
    (place i).1+(place i).2 ≤ 268356 ∧
    -(3*268356) ≤ 2*(place i).1-3*(place i).2 ∧
    2*(place i).1-3*(place i).2 ≤ 2*268356 := by
  have check : ∀ j : Fin 7,
      (refPoints j).1+(refPoints j).2 ≤ 268356 ∧
      -(3*268356) ≤ 2*(refPoints j).1-3*(refPoints j).2 ∧
      2*(refPoints j).1-3*(refPoints j).2 ≤ 2*268356 := by decide +kernel
  have bound (j : Fin 7) :
      (anchor j).1+(anchor j).2 ≤ 268356 ∧
      -(3*268356) ≤ 2*(anchor j).1-3*(anchor j).2 ∧
      2*(anchor j).1-3*(anchor j).2 ≤ 2*268356 := by
    dsimp only [anchor,integral]
    exact_mod_cast check j
  by_cases small : i < 5
  · rw [place_base 0 i small]
    exact bound _
  rw [place_tail i (not_lt.mp small)]
  have l := sub_nonneg.mpr (param_lt i).le
  have h := param_nonneg i
  dsimp only [twin,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (bound 5).1 l,mul_le_mul_of_nonneg_left (bound 6).1 h]
  · linarith only [mul_le_mul_of_nonneg_left (bound 5).2.1 l,mul_le_mul_of_nonneg_left (bound 6).2.1 h]
  · linarith only [mul_le_mul_of_nonneg_left (bound 5).2.2 l,mul_le_mul_of_nonneg_left (bound 6).2.2 h]

theorem good (n : ℕ) (hn : 5 ≤ n) : Good n 5 := by
  refine ⟨graph n,fun i => place i.val,⟨0,by omega⟩,⟨1,by omega⟩,0,0,268356/5,
    ⟨placed_admissible n,?_,by norm_num,?_,?_,?_,?_⟩,onBorder n hn,?_⟩
  · change rel 0 1
    decide +kernel
  · change place 0 = _
    norm_num [place,anchor,integral,refPoints]
  · change place 1 = _
    norm_num [place,anchor,integral,refPoints]
  · intro i
    linarith [(region i.val).1]
  · intro i
    constructor <;> linarith [(region i.val).2.1,(region i.val).2.2]
  · rw [count n hn]
    omega

end Hull5

namespace Hull6

private def refPoints : Fin 8 → ℤ×ℤ := ![(161588, 0), (0, 161588), (-79576, 47362), (-118958, -21890), (-118552, -128156), (-39788, -120992), (-54404, 2388), (-54810, 2786)]
private def mask : Fin 7 → ℕ := ![102, 100, 56, 48, 96, 64, 0]
private def label (i : ℕ) : Fin 7 := ⟨min i 6,by omega⟩
private def rel (i j : ℕ) : Prop :=
  label i≠label j ∧ (mask (min (label i) (label j))).testBit (max (label i) (label j)).val=true
private def graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := rel i.val j.val
  symm := ⟨by
    intro i j h
    unfold rel at h ⊢
    rw [min_comm, max_comm, ne_comm]
    exact h⟩
  loopless := ⟨by simp [rel]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 16384 in
private theorem ref_good : Cert refPoints (fun i j => rel i.val j.val) := by
  dsimp only [Cert, rel, oneSide]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private instance decAdj (n : ℕ) : DecidableRel (graph n).Adj :=
  fun i j => by change Decidable (rel i.val j.val); unfold rel; infer_instance
private instance relDec (i j : ℕ) : Decidable (rel i j) := by
  unfold rel
  infer_instance

private def entry (i j : ℕ) : ℕ := if rel i j then 1 else 0

private theorem entry_symm (i j : ℕ) : entry i j = entry j i := by
  have eq : rel i j ↔ rel j i := by unfold rel; rw [min_comm, max_comm, ne_comm]
  simp only [entry, eq]

private theorem count_eq (n : ℕ) :
    2 * (graph n).edgeFinset.card =
      ∑ i : Fin n, ∑ j : Fin n, entry i.val j.val := by
  rw [SimpleGraph.two_mul_card_edgeFinset]
  have h := Finset.natCast_card_filter (R := ℕ)
    (fun ij : Fin n × Fin n => (graph n).Adj ij.1 ij.2) Finset.univ
  rw [Nat.cast_id, Fintype.sum_prod_type] at h
  exact h

private theorem row_eq (n : ℕ) (hn : 6 ≤ n) :
    (∑ i : Fin n, entry i.val 6) = 4 := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have h : entry n 6 = 0 := by simp [entry, rel, label, min_eq_right hn]
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, entry i.val 6) + entry n 6 = 4
    rw [h,ih]

private theorem edge_step (n : ℕ) (hn : 6 ≤ n) :
    (graph (n+1)).edgeFinset.card = (graph n).edgeFinset.card + 4 := by
  have e : ∀ i, entry i n = entry i 6 := by
    intro i
    have eq : label n = label 6 := by simp [label, min_eq_right hn]
    simp [entry, rel, eq]
  have h := count_eq (n+1)
  rw [Fin.sum_univ_castSucc] at h
  have r : (∑ j : Fin (n+1), entry (Fin.last n).val j.val) = 4 := by
    simp_rw [Fin.val_last, entry_symm n, e]
    exact row_eq _ (by omega)
  rw [r] at h
  conv_rhs at h =>
    lhs
    arg 2
    ext i
    rw [Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,e]
  simp only [Fin.val_castSucc, Finset.sum_add_distrib, row_eq n hn, ← count_eq] at h
  omega

private def pick (m i : ℕ) : Fin 8 :=
  if h : i < 6 then ⟨i, by omega⟩ else if i ≤ m then 6 else 7

private def anchor (i : Fin 8) : Point := integral (refPoints i)
private def twin (t : ℝ) : Point := (1-t) • anchor 6 + t • anchor 7

private def place (i : ℕ) : Point :=
  if h : i < 6 then anchor ⟨i, by omega⟩ else twin (param i)

private theorem place_base (m i : ℕ) (h : i < 6) : place i = anchor (pick m i) := by
  simp [place, pick, h]

private theorem pick_base (m i : ℕ) (h : i < 6) : (pick m i).val < 6 := by
  simp [pick, h]

private theorem pick_tail (m i : ℕ) (h : 6 ≤ i) :
    anchor (pick m i) = if i ≤ m then anchor 6 else anchor 7 := by
  simp [pick, not_lt.mpr h, apply_ite anchor]

private theorem place_tail (i : ℕ) (h : 6 ≤ i) : place i = twin (param i) := by
  simp [place, not_lt.mpr h]

private theorem fixed_coords (a : Fin 8) (ha : a.val < 6) :
    0 < ((anchor 6).1-(anchor a).1)*((anchor 7).1-(anchor a).1) ∧
    0 < ((anchor 6).2-(anchor a).2)*((anchor 7).2-(anchor a).2) := by
  have check : ∀ i : Fin 8, i.val < 6 →
      0 < ((refPoints 6).1-(refPoints i).1)*((refPoints 7).1-(refPoints i).1) ∧
      0 < ((refPoints 6).2-(refPoints i).2)*((refPoints 7).2-(refPoints i).2) := by
    decide +kernel
  dsimp only [anchor, integral]
  exact_mod_cast check a ha

private theorem fixed_dets (a b : Fin 8) (ha : a.val < 6) (hb : b.val < 6) (ab : a ≠ b) :
    0 < det (anchor a) (anchor b) (anchor 6)*det (anchor a) (anchor b) (anchor 7) := by
  have check : ∀ i j : Fin 8, i.val < 6 → j.val < 6 → i ≠ j →
      0 < det (refPoints i) (refPoints j) (refPoints 6)*
        det (refPoints i) (refPoints j) (refPoints 7) := by
    decide +kernel
  unfold anchor
  rw [det_cast,det_cast]
  exact_mod_cast check a b ha hb ab

private theorem coords_base (m a j : ℕ) (ha : a < 6) :
    Scale ((place j).1-(place a).1)
      ((anchor (pick m j)).1-(anchor (pick m a)).1) ∧
    Scale ((place j).2-(place a).2)
      ((anchor (pick m j)).2-(anchor (pick m a)).2) := by
  rw [place_base m a ha]
  by_cases hj : j < 6
  · rw [place_base m j hj]
    exact ⟨Scale.refl _, Scale.refl _⟩
  rw [place_tail j (by omega), pick_tail m j (by omega)]
  obtain ⟨hx, hy⟩ := fixed_coords _ (pick_base m a ha)
  have ex := scale_mix (param_nonneg j) (param_lt j) hx (j ≤ m)
  have ey := scale_mix (param_nonneg j) (param_lt j) hy (j ≤ m)
  dsimp only [twin, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  split <;> rename_i h <;> simp only [h, if_true, if_false] at ex ey
  all_goals
    constructor
    · convert ex using 1
      ring
    · convert ey using 1
      ring

private theorem scale_slope (m i j : ℕ) (h : rel i j) :
    Scale (slopeProduct (place i) (place j))
      (slopeProduct (anchor (pick m i)) (anchor (pick m j))) := by
  by_cases hi : i < 6
  · obtain ⟨hx,hy⟩ := coords_base m i j hi
    exact hx.mul hy
  have hj : j < 6 := by
    by_contra hj
    exact h.1 (Fin.ext (by simp [label, min_eq_right (not_lt.mp hi), min_eq_right (not_lt.mp hj)]))
  obtain ⟨hx,hy⟩ := coords_base m j i hj
  simpa only [slopeProduct, neg_sub] using hx.neg.mul hy.neg

private theorem det_twins (a : Point) (s t : ℝ) :
    det a (twin s) (twin t) = (t-s) * det a (anchor 6) (anchor 7) := by
  dsimp [det, twin, Prod.smul_fst, Prod.smul_snd]
  ring

private theorem det_fixed_pair (m i j k : ℕ) (hi : i < 6) (hj : j < 6) :
    Scale (det (place i) (place j) (place k))
      (det (anchor (pick m i)) (anchor (pick m j)) (anchor (pick m k))) := by
  rw [place_base m i hi, place_base m j hj]
  by_cases hk : k < 6
  · rw [place_base m k hk]
    exact Scale.refl _
  by_cases h : pick m i = pick m j
  · rw [h]; simp only [det,sub_self,zero_mul]; exact Scale.refl _
  have ok := fixed_dets _ _ (pick_base m i hi) (pick_base m j hj) h
  rw [place_tail k (by omega), pick_tail m k (by omega)]
  unfold twin
  rw [det_mix _ _ _ _ (sub_add_cancel 1 (param k))]
  have e := scale_mix (param_nonneg k) (param_lt k) ok (k ≤ m)
  split <;> rename_i hh <;> simpa only [hh, if_true, if_false] using e

private theorem det_two_tails (m i j k : ℕ) (hj : 6 ≤ j) (hk : 6 ≤ k)
    (inj : pick m j = pick m k → j = k) :
    Scale (det (place i) (place j) (place k))
      (det (place i) (anchor (pick m j)) (anchor (pick m k))) := by
  rw [place_tail j hj, place_tail k hk, det_twins, pick_tail m j hj, pick_tail m k hk]
  by_cases eq : j = k
  · subst k
    simp only [sub_self, zero_mul]
    have z : ∀ a b : Point, det a b b = 0 := by intro a b; dsimp [det]; ring
    rw [z]
    exact Scale.refl _
  have ne := mt inj eq
  simp only [pick, not_lt.mpr hj, not_lt.mpr hk, dite_false] at ne
  by_cases jm : j ≤ m <;> by_cases km : k ≤ m
  · exact (ne (by simp [jm, km])).elim
  · simp only [jm, km, if_true, if_false]
    exact ⟨_, sub_pos.mpr (param_mono (show j < k by omega)), rfl⟩
  · simp only [jm, km, if_true, if_false]
    rw [det_swap23 (place i) (anchor 6) (anchor 7)]
    exact ⟨_, sub_pos.mpr (param_mono (show k < j by omega)), by ring⟩
  · exact (ne (by simp [jm, km])).elim

private theorem det_fixed_first (m i j k : ℕ) (hi : i < 6)
    (inj : pick m j = pick m k → j = k) :
    Scale (det (place i) (place j) (place k))
      (det (anchor (pick m i)) (anchor (pick m j)) (anchor (pick m k))) := by
  by_cases hj : j < 6
  · exact det_fixed_pair m i j k hi hj
  by_cases hk : k < 6
  · rw [det_swap23 (place i) (place k) (place j),
        det_swap23 (anchor (pick m i)) (anchor (pick m k)) (anchor (pick m j))]
    exact (det_fixed_pair m i k j hi hk).neg
  have h := det_two_tails m i j k (not_lt.mp hj) (not_lt.mp hk) inj
  rw [place_base m i hi] at h ⊢
  exact h

private theorem fixed_end {i j : ℕ} (h : rel i j) : i < 6 ∨ j < 6 := by
  by_contra! h'
  exact h.1 (Fin.ext (by simp [label, min_eq_right h'.1, min_eq_right h'.2]))

private theorem det_scale (m i j k : ℕ) (h : rel i j)
    (ik : pick m i = pick m k → i = k) (jk : pick m j = pick m k → j = k) :
    Scale (det (place i) (place j) (place k))
      (det (anchor (pick m i)) (anchor (pick m j)) (anchor (pick m k))) := by
  rcases fixed_end h with hi|hj
  · exact det_fixed_first m i j k hi jk
  · rw [det_swap12 (place j) (place i) (place k),
        det_swap12 (anchor (pick m j)) (anchor (pick m i)) (anchor (pick m k))]
    exact (det_fixed_first m j i k hj ik).neg

private theorem label_pick (m i : ℕ) : label (pick m i).val = label i := by
  unfold pick label
  split_ifs <;> apply Fin.ext <;> simp <;> omega

private theorem project_edge (m i j : ℕ) (h : rel i j) :
    rel (pick m i).val (pick m j).val := by
  simpa only [rel, label_pick] using h

private theorem pick_val (m i : ℕ) :
    (pick m i).val = (if i < 6 then i else if i ≤ m then 6 else 7) := by
  unfold pick
  split_ifs <;> rfl

private theorem cross_inj {m i j k l : ℕ} (h : i < 6 ∨ j < 6) (g : k < 6 ∨ l < 6)
    (hm : m = min (max i j) (max k l)) (e : pick m i = pick m k) : i = k := by
  have val := congrArg Fin.val e
  rw [pick_val, pick_val] at val
  split_ifs at val <;> omega

private theorem symm_inj {i k : ℕ} {a b : Fin 8} (h : a = b → i = k) (e : b = a) :
    k = i := (h e.symm).symm

private theorem place_injective : Function.Injective place := by
  intro i j e
  have fixed : ∀ a b, a < 6 → place a = place b → a = b := by
    intro a b ha eq
    by_contra ne
    have pab : pick 0 a ≠ pick 0 b := by
      intro h
      have val := congrArg Fin.val h
      rw [pick_val, pick_val] at val
      split_ifs at val <;> omega
    have px : (anchor (pick 0 a)).1 ≠ (anchor (pick 0 b)).1 := by
      dsimp only [anchor, integral]
      exact_mod_cast ref_good.1 _ _ pab
    have h := (coords_base 0 a b ha).1.ne (sub_ne_zero.mpr px.symm)
    exact h (by rw [eq, sub_self])
  by_cases hi : i < 6
  · exact fixed i j hi e
  by_cases hj : j < 6
  · exact (fixed j i hj e.symm).symm
  rw [place_tail i (not_lt.mp hi), place_tail j (not_lt.mp hj)] at e
  have hx := congrArg Prod.fst e
  have e9 : (anchor 6).1 = -54404 := by
    dsimp only [anchor,integral]
    exact_mod_cast (show (refPoints 6).1 = -54404 from by decide +kernel)
  have e10 : (anchor 7).1 = -54810 := by
    dsimp only [anchor,integral]
    exact_mod_cast (show (refPoints 7).1 = -54810 from by decide +kernel)
  simp only [twin, Prod.fst_add, Prod.smul_fst, smul_eq_mul, e9, e10] at hx
  exact param_mono.injective (by linarith)

private theorem projected_slope {i j k l : ℕ} (m : ℕ) (ij : rel i j) (kl : rel k l)
    (s : sameSlopeSign (place i) (place j) (place k) (place l)) :
    0 < sl (refPoints (pick m i)) (refPoints (pick m j)) *
        sl (refPoints (pick m k)) (refPoints (pick m l)) := by
  have h := ((scale_slope m i j ij).mul (scale_slope m k l kl)).pos.mp s
  unfold anchor at h
  rw [sl_cast,sl_cast] at h
  exact_mod_cast h

private theorem placed_strict {i j : ℕ} (ij : rel i j) :
    slopeProduct (place i) (place j) ≠ 0 := by
  apply (scale_slope 0 i j ij).ne
  unfold anchor
  rw [sl_cast]
  exact_mod_cast ref_good.2.1 _ _ (project_edge 0 i j ij)

private theorem placed_clear {i j k : ℕ} (ij : rel i j) (ki : k ≠ i) (kj : k ≠ j) :
    place k ∉ openSegment ℝ (place i) (place j) := by
  let m := min (max i j) (max k 0)
  have ik : pick m i = pick m k → i = k :=
    cross_inj (fixed_end ij) (show k < 6 ∨ 0 < 6 from Or.inr (by decide)) rfl
  have jk : pick m j = pick m k → j = k :=
    cross_inj (fixed_end ij).symm (show k < 6 ∨ 0 < 6 from Or.inr (by decide))
      (by unfold m; rw [max_comm j i])
  intro inside
  refine (det_scale m i j k ij ik jk).ne ?_ (det_zero_on inside)
  unfold anchor
  rw [det_cast]
  exact_mod_cast ref_good.2.2.1 _ _ _ (project_edge m i j ij)
    (mt (symm_inj ik) ki) (mt (symm_inj jk) kj)

private theorem lift_side {m i j k l : ℕ} (ij : rel i j)
    (ik : pick m i = pick m k → i = k) (jk : pick m j = pick m k → j = k)
    (il : pick m i = pick m l → i = l) (jl : pick m j = pick m l → j = l)
    (side : oneSide
      (det (refPoints (pick m i)) (refPoints (pick m j)) (refPoints (pick m k)))
      (det (refPoints (pick m i)) (refPoints (pick m j)) (refPoints (pick m l)))) :
    Disjoint (openSegment ℝ (place i) (place j)) (openSegment ℝ (place k) (place l)) := by
  apply avoid
  apply (det_scale m i j k ij ik jk).side (det_scale m i j l ij il jl)
  unfold anchor
  rw [det_cast,det_cast]
  dsimp only [oneSide] at side ⊢
  exact_mod_cast side

private theorem placed_apart {i j k l : ℕ} (ij : rel i j) (kl : rel k l)
    (neq : i ≠ k ∨ j ≠ l) (rev : i ≠ l ∨ j ≠ k)
    (same : sameSlopeSign (place i) (place j) (place k) (place l)) :
    Disjoint (openSegment ℝ (place i) (place j)) (openSegment ℝ (place k) (place l)) := by
  let m := min (max i j) (max k l)
  have ik : pick m i = pick m k → i = k := cross_inj (fixed_end ij) (fixed_end kl) rfl
  have jk : pick m j = pick m k → j = k :=
    cross_inj (fixed_end ij).symm (fixed_end kl) (by unfold m; rw [max_comm j i])
  have il : pick m i = pick m l → i = l :=
    cross_inj (fixed_end ij) (fixed_end kl).symm (by unfold m; rw [max_comm l k])
  have jl : pick m j = pick m l → j = l :=
    cross_inj (fixed_end ij).symm (fixed_end kl).symm (by unfold m; rw [max_comm j i, max_comm l k])
  rcases ref_good.2.2.2.1 _ _ _ _ (project_edge m i j ij) (project_edge m k l kl)
    (neq.imp (mt ik) (mt jl)) (rev.imp (mt il) (mt jk)) (projected_slope m ij kl same) with h|h
  · exact lift_side ij ik jk il jl h
  · exact (lift_side kl (symm_inj ik) (symm_inj il) (symm_inj jk) (symm_inj jl) h).symm

private theorem placed_admissible (n : ℕ) :
    admissible (graph n) (fun i => place i.val) := by
  refine ⟨fun i j e => Fin.ext (place_injective e), ?_, ?_, ?_, ?_⟩
  · intro i j ij
    exact placed_strict ij
  · intro i j k ij ki kj
    exact placed_clear ij (mt Fin.ext ki) (mt Fin.ext kj)
  · intro i j k l ij kl ne nr
    exact placed_apart ij kl (ne.imp (mt Fin.ext) (mt Fin.ext)) (nr.imp (mt Fin.ext) (mt Fin.ext))
  · intro i j k ij jk ki t
    exact ref_good.2.2.2.2 _ _ _ (project_edge 0 _ _ ij) (project_edge 0 _ _ jk)
      (project_edge 0 _ _ ki) ⟨projected_slope 0 ij jk t.1, projected_slope 0 ij ki t.2⟩

theorem count (n : ℕ) (hn : 6 ≤ n) : (graph n).edgeSet.ncard = 4*n-13 := by
  rw [Set.ncard_eq_toFinset_card']
  change (graph n).edgeFinset.card = _
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [edge_step n hn,ih]
    omega

private def normal : Fin 6 → ℤ×ℤ := ![(2, -3), (-1, 1), (-3, 2), (-1, 0), (-1, -1), (1, -2)]

private theorem certificate :
    ∀ i : Fin 6, ((normal i).1 ≠ 0 ∨ (normal i).2 ≠ 0) ∧
      3*(normal i).1+2*(normal i).2 ≤ 0 ∧
      ∀ j : Fin 8, (normal i).1 * (refPoints j).1 + (normal i).2 * (refPoints j).2 ≤
        (normal i).1 * (refPoints (pick 0 i)).1 + (normal i).2 * (refPoints (pick 0 i)).2 := by
  decide +kernel

theorem onBorder (n : ℕ) (hn : 6 ≤ n) :
    6 ≤ (back (fun i : Fin n => place i.val)).card := by
  have full : 6 = (Finset.univ : Finset (Fin 6)).card := by simp
  rw [full]
  apply Finset.card_le_card_of_injOn (Fin.castLE hn) _ (Fin.castLE_injective hn).injOn
  intro i _
  apply mem_back.mpr
  let a := ((normal i).1:ℝ)
  let b := ((normal i).2:ℝ)
  obtain ⟨nz,neg,h⟩ := certificate i
  have bound (j : Fin 8) : a*(anchor j).1 + b*(anchor j).2 ≤
      a*(anchor (pick 0 i)).1 + b*(anchor (pick 0 i)).2 := by
    dsimp only [a,b,anchor,integral]
    exact_mod_cast h j
  refine ⟨a,b,by unfold a b; exact_mod_cast nz,by unfold a b; exact_mod_cast neg,?_⟩
  intro j
  dsimp only [Fin.val_castLE]
  rw [place_base 0 i i.isLt]
  by_cases small : j.val < 6
  · rw [place_base 0 j small]
    exact bound _
  rw [place_tail j (not_lt.mp small)]
  have lo := mul_le_mul_of_nonneg_left (bound 6) (sub_nonneg.mpr (param_lt j).le)
  have hi := mul_le_mul_of_nonneg_left (bound 7) (param_nonneg j)
  dsimp only [twin,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [lo,hi]

private theorem region (i : ℕ) :
    (place i).1+(place i).2 ≤ 161588 ∧
    -(3*161588) ≤ 2*(place i).1-3*(place i).2 ∧
    2*(place i).1-3*(place i).2 ≤ 2*161588 := by
  have check : ∀ j : Fin 8,
      (refPoints j).1+(refPoints j).2 ≤ 161588 ∧
      -(3*161588) ≤ 2*(refPoints j).1-3*(refPoints j).2 ∧
      2*(refPoints j).1-3*(refPoints j).2 ≤ 2*161588 := by decide +kernel
  have bound (j : Fin 8) :
      (anchor j).1+(anchor j).2 ≤ 161588 ∧
      -(3*161588) ≤ 2*(anchor j).1-3*(anchor j).2 ∧
      2*(anchor j).1-3*(anchor j).2 ≤ 2*161588 := by
    dsimp only [anchor,integral]
    exact_mod_cast check j
  by_cases small : i < 6
  · rw [place_base 0 i small]
    exact bound _
  rw [place_tail i (not_lt.mp small)]
  have l := sub_nonneg.mpr (param_lt i).le
  have h := param_nonneg i
  dsimp only [twin,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (bound 6).1 l,mul_le_mul_of_nonneg_left (bound 7).1 h]
  · linarith only [mul_le_mul_of_nonneg_left (bound 6).2.1 l,mul_le_mul_of_nonneg_left (bound 7).2.1 h]
  · linarith only [mul_le_mul_of_nonneg_left (bound 6).2.2 l,mul_le_mul_of_nonneg_left (bound 7).2.2 h]

theorem good (n : ℕ) (hn : 6 ≤ n) : Good n 6 := by
  refine ⟨graph n,fun i => place i.val,⟨0,by omega⟩,⟨1,by omega⟩,0,0,161588/5,
    ⟨placed_admissible n,?_,by norm_num,?_,?_,?_,?_⟩,onBorder n hn,?_⟩
  · change rel 0 1
    decide +kernel
  · change place 0 = _
    norm_num [place,anchor,integral,refPoints]
  · change place 1 = _
    norm_num [place,anchor,integral,refPoints]
  · intro i
    linarith [(region i.val).1]
  · intro i
    constructor <;> linarith [(region i.val).2.1,(region i.val).2.2]
  · rw [count n hn]
    omega

end Hull6

theorem possible (n b : ℕ) (hb : 5 ≤ b) (hn : b ≤ n) : Good n b := by
  induction b using Nat.strong_induction_on generalizing n with
  | h b ih =>
    by_cases h5 : b=5
    · subst b; exact Hull5.good n hn
    by_cases h6 : b=6
    · subst b; exact Hull6.good n hn
    have result := step (ih (b-2) (by omega) (n-2) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (show 2 ≤ n by omega),Nat.sub_add_cancel (show 2 ≤ b by omega)] at result

def counts (n b : ℕ) : Set ℕ :=
  {m | ∃ (H : SimpleGraph (Fin n)) (p : Fin n → Point),
    admissible H p ∧ (boundary p).card = b ∧ H.edgeSet.ncard = m}

def countsAtLeast (n b : ℕ) : Set ℕ :=
  {m | ∃ (H : SimpleGraph (Fin n)) (p : Fin n → Point),
    admissible H p ∧ b ≤ (boundary p).card ∧ H.edgeSet.ncard = m}

/-- Exact extremum when precisely b vertices lie on supporting lines. -/
theorem fixed_maximum (n b : ℕ) (hb : 5 ≤ b) (hn : b ≤ n) :
    IsGreatest (counts n b) ((8*n-3*b-8)/2) := by
  obtain ⟨H,q,i,j,x,y,z,F,a,e⟩ := possible n b hb hn
  have maxb := a.trans (Finset.card_le_card (back_subset q))
  have bound := coupled_boundary F.ok (by omega)
  refine ⟨⟨H,q,F.ok,by omega,by omega⟩,?_⟩
  rintro m ⟨J,f,ad,bord,rfl⟩
  have limit := coupled_boundary ad (by omega)
  omega

/-- The same extremum for at least b vertices on supporting lines. -/
theorem minimum_boundary_maximum (n b : ℕ) (hb : 5 ≤ b) (hn : b ≤ n) :
    IsGreatest (countsAtLeast n b) ((8*n-3*b-8)/2) := by
  obtain ⟨H,q,ok,eq,size⟩ := (fixed_maximum n b hb hn).1
  refine ⟨⟨H,q,ok,eq.ge,size⟩,?_⟩
  rintro m ⟨J,f,ad,bord,rfl⟩
  have limit := coupled_boundary ad (by omega)
  omega

end
end FixedBoundary
end Geometry
end VerticalSweep
