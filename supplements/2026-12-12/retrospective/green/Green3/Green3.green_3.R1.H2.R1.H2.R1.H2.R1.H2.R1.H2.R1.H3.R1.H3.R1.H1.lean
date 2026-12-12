import OMAReductions.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-! Discrete discrepancy estimates of Franchi–Gowers–Yip, section 4, arXiv:2607.06073.
Original Lean formalization by @Deldor14. -/
namespace GreenThreeDiscrepancy

open Finset

def window (T : Finset ℕ) (l w : ℕ) := T.filter (fun x => l ≤ x ∧ x < l+w)

def disc (T : Finset ℕ) (l w : ℕ) : ℤ := 2*((window T l w).card:ℤ) - w

private theorem card_split (T : Finset ℕ) (l p q : ℕ) :
    (window T l (p+q)).card = (window T l p).card + (window T (l+p) q).card := by
  classical
  have split : window T l (p+q) = window T l p ∪ window T (l+p) q := by
    ext x
    simp only [window,mem_filter,mem_union]
    constructor
    · rintro ⟨h,lo,hi⟩
      by_cases test : x < l+p
      · exact Or.inl ⟨h,lo,test⟩
      · exact Or.inr ⟨h,by omega,by omega⟩
    · rintro (⟨h,lo,hi⟩ | ⟨h,lo,hi⟩) <;> exact ⟨h,by omega,by omega⟩
  have dis : Disjoint (window T l p) (window T (l+p) q) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,hi⟩ := mem_filter.mp hx
    obtain ⟨_,lo,_⟩ := mem_filter.mp hy
    omega
  rw [split,card_union_of_disjoint dis]

private theorem paired (T : Finset ℕ) (h l w : ℕ)
    (noPair : ∀ x ∈ T, x+h ∉ T) :
    (window T l w).card + (window T (l+h) w).card ≤ w := by
  let A := (window T l w).image (·+h)
  let B := window T (l+h) w
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro z hz hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact noPair x (mem_filter.mp hx).1 (mem_filter.mp hb).1
  have sub : A ∪ B ⊆ Ico (l+h) (l+h+w) := by
    intro z hz
    rcases mem_union.mp hz with hA | hB
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
      obtain ⟨_,lo,hi⟩ := mem_filter.mp hx
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · exact mem_Ico.mpr (mem_filter.mp hB).2
  have b := card_le_card sub
  rw [card_union_of_disjoint dis,Nat.card_Ico] at b
  have c : A.card = (window T l w).card := card_image_of_injective _ (add_left_injective h)
  rw [c] at b
  dsimp [B] at b
  omega

theorem shorten {T : Finset ℕ} {h l n : ℕ} (pos : 0 < h) (long : h < n)
    (noPair : ∀ x ∈ T, x+h ∉ T) :
    ∃ l' n', l ≤ l' ∧ l'+n' ≤ l+n ∧ n' < n ∧ disc T l n ≤ disc T l' n' := by
  by_cases twice : 2*h ≤ n
  · let rest := n-(h+h)
    have len : n = (h+h)+rest := by dsimp [rest]; omega
    have first := card_split T l h h
    have splits := card_split T l (h+h) rest
    rw [←len] at splits
    have bound := paired T h l h noPair
    refine ⟨l+(h+h),rest,by omega,by omega,by omega,?_⟩
    unfold disc
    omega
  · let w := n-h
    let m := h-w
    have hp : 0 < w := by dsimp [w]; omega
    have hm : w+m = h := by dsimp [w,m]; omega
    have hn : n = h+w := by dsimp [w]; omega
    have left := card_split T l w m
    rw [hm] at left
    have right := card_split T l h w
    rw [←hn] at right
    have bound := paired T h l w noPair
    refine ⟨l+w,m,by omega,by omega,by omega,?_⟩
    unfold disc
    omega

theorem short_subinterval {T : Finset ℕ} {h : ℕ} (pos : 0 < h)
    (noPair : ∀ x ∈ T, x+h ∉ T) (l n : ℕ) :
    ∃ l' n', l ≤ l' ∧ l'+n' ≤ l+n ∧ n' ≤ h ∧ disc T l n ≤ disc T l' n' := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    by_cases short : n ≤ h
    · exact ⟨l,n,le_rfl,le_rfl,short,le_rfl⟩
    obtain ⟨s,m,low,high,lt,d⟩ := shorten pos (Nat.lt_of_not_ge short) noPair (l := l)
    obtain ⟨r,k,lo,hi,small,enough⟩ := ih m lt s
    exact ⟨r,k,low.trans lo,hi.trans high,small,d.trans enough⟩

private theorem disc_split (T : Finset ℕ) (l p q : ℕ) :
    disc T l (p+q) = disc T l p + disc T (l+p) q := by
  simp only [disc,card_split,Nat.cast_add]
  ring

/-- Maximum discrepancy among the half-open integer intervals in [0,U). -/
def Maximizes (T : Finset ℕ) (L w U : ℕ) : Prop :=
  L+w ≤ U ∧ ∀ s n : ℕ, s+n ≤ U → disc T s n ≤ disc T L w

theorem balanced_ends {T : Finset ℕ} {L w U : ℕ} (maximal : Maximizes T L w U)
    (k : ℕ) (kw : k ≤ w) : 0 ≤ disc T L k ∧ 0 ≤ disc T (L+(w-k)) k := by
  obtain ⟨inside,bound⟩ := maximal
  have e1 : k+(w-k)=w := by omega
  have e2 : w-k+k=w := by omega
  have e := disc_split T L k (w-k)
  have f := disc_split T L (w-k) k
  rw [e1] at e
  rw [e2] at f
  have b := bound (L+k) (w-k) (by omega)
  have c := bound L (w-k) (by omega)
  omega

private theorem mirror_pair {T : Finset ℕ} {l m n : ℕ}
    (forbid : ∀ x ∈ T, ∀ y ∈ T, x+y+1 ≠ l+m+n) :
    disc T l n + disc T m n ≤ 0 := by
  let f (x : ℕ) := l+m+n-1-x
  let A := (window T l n).image f
  let B := window T m n
  have inj : A.card = (window T l n).card := by
    apply card_image_of_injOn
    intro x hx y hy e
    obtain ⟨_,xl,xu⟩ := mem_filter.mp hx
    obtain ⟨_,yl,yu⟩ := mem_filter.mp hy
    dsimp [f] at e
    omega
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro z hz hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨xt,xl,xu⟩ := mem_filter.mp hx
    have yt := (mem_filter.mp hb).1
    apply forbid x xt _ yt
    dsimp [f]
    omega
  have sub : A ∪ B ⊆ Ico m (m+n) := by
    intro z hz
    rcases mem_union.mp hz with ha | hb
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨_,xl,xu⟩ := mem_filter.mp hx
      dsimp [f]
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · exact mem_Ico.mpr (mem_filter.mp hb).2
  have card := card_le_card sub
  rw [card_union_of_disjoint dis,inj,Nat.card_Ico] at card
  dsimp [B] at card
  unfold disc
  omega

/-- Discrete version of the left-endpoint condition in FGY Lemma 4.2.
At a point z with L+z in T, no suffix ending at z has positive discrepancy. -/
theorem suffix_nonpositive_of_sum {T : Finset ℕ} {L w U z : ℕ}
    (maximal : Maximizes T L w U) (endBound : z ≤ U) (anchor : L+z ∈ T)
    (sep : ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l)
    (s k : ℕ) (ends : s+k = z) : disc T s k ≤ 0 := by
  have avoid (q n : ℕ) (eq : q+n=z) : disc T L n + disc T q n ≤ 0 := by
    apply mirror_pair
    intro x hx y hy bad
    have h := sep x hx y hy _ anchor
    omega
  by_cases small : k ≤ w
  · have left := (balanced_ends maximal k small).1
    have pair := avoid s k ends
    omega
  · have len : k-w+w=k := by omega
    have split := disc_split T s (k-w) w
    rw [len] at split
    have first := maximal.2 s (k-w) (by omega)
    have last := avoid (s+(k-w)) w (by omega)
    omega

/-- Discrete version of the right-endpoint difference condition in FGY
Lemma 4.2. The argument also works when the difference itself is forbidden
without belonging to T. -/
theorem suffix_nonpositive_of_difference {T : Finset ℕ} {L w U z : ℕ}
    (maximal : Maximizes T L w U) (endBound : z ≤ U) (ordered : z ≤ L+w)
    (absent : ∀ x ∈ T, x+(L+w-z) ∉ T)
    (s k : ℕ) (ends : s+k=z) : disc T s k ≤ 0 := by
  let h := L+w-z
  have pair (q n : ℕ) : disc T q n + disc T (q+h) n ≤ 0 := by
    have b := paired T h q n absent
    unfold disc
    omega
  by_cases small : k ≤ w
  · have eq : s+h = L+(w-k) := by dsimp [h]; omega
    have b := pair s k
    rw [eq] at b
    have right := (balanced_ends maximal k small).2
    omega
  · have len : k-w+w=k := by omega
    have split := disc_split T s (k-w) w
    rw [len] at split
    have first := maximal.2 s (k-w) (by omega)
    have eq : s+(k-w)+h = L := by dsimp [h]; omega
    have last := pair (s+(k-w)) w
    rw [eq] at last
    omega

private theorem one_cell (T : Finset ℕ) (s : ℕ) :
    (window T s 1).card = if s ∈ T then 1 else 0 := by
  classical
  by_cases hs : s ∈ T
  · have eq : window T s 1 = {s} := by
      ext x
      simp only [window,mem_filter,mem_singleton]
      constructor
      · rintro ⟨_,l,r⟩; omega
      · rintro rfl; exact ⟨hs,le_rfl,by omega⟩
    simp [eq,hs]
  · have eq : window T s 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨xt,lo,hi⟩ := mem_filter.mp hx
      have e : x=s := by omega
      exact hs (e ▸ xt)
    simp [eq,hs]

theorem exists_short_maximum {T : Finset ℕ} {h : ℕ} (pos : 0 < h)
    (noPair : ∀ x ∈ T, x+h ∉ T) (U : ℕ) :
    ∃ L w, w ≤ h ∧ Maximizes T L w U := by
  classical
  let W := ((range (U+1)).product (range (U+1))).filter (fun x => x.1+x.2 ≤ U)
  have valid (l n : ℕ) (hn : l+n ≤ U) : (l,n) ∈ W :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,hn⟩
  obtain ⟨i,hi,best⟩ := exists_max_image W (fun x => disc T x.1 x.2)
    ⟨(0,0),valid 0 0 (by omega)⟩
  have inside := (mem_filter.mp hi).2
  obtain ⟨l,n,left,right,small,atLeast⟩ := short_subinterval pos noPair i.1 i.2
  exact ⟨l,n,small,right.trans inside,fun s k h => (best (s,k) (valid s k h)).trans atLeast⟩

theorem endpoints_mem {T : Finset ℕ} {L w U a : ℕ} (best : Maximizes T L w U)
    (ha : a ∈ T) (haU : a < U) : 0 < w ∧ L ∈ T ∧ L+w-1 ∈ T := by
  have occ := best.2 a 1 (by omega)
  unfold disc at occ
  rw [one_cell,if_pos ha] at occ
  have pos : 0 < w := by
    by_contra! z
    obtain rfl : w=0 := by omega
    have empty : window T L 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,lo,hi⟩ := mem_filter.mp hx
      omega
    norm_num [empty] at occ
  obtain ⟨left,right⟩ := balanced_ends best 1 pos
  unfold disc at left right
  rw [one_cell] at left right
  by_cases hl : L ∈ T
  · refine ⟨pos,hl,?_⟩
    by_contra miss
    have e : L+(w-1)=L+w-1 := by omega
    rw [e,if_neg miss] at right
    norm_num at right
  · rw [if_neg hl] at left
    norm_num at left

private theorem doubled_marked {T A : Finset ℕ} {L U : ℕ}
    (marks : ∀ x, L+x ∈ A → x ≤ U →
      x ∉ T ∧ ∀ t k, t+k=x → disc T t k ≤ 0)
    (s n : ℕ) (inside : s+n ≤ U)
    (goodEnd : ∀ t k : ℕ, t+k=s+n → disc T t k ≤ 0) :
    2*(window T s n).card + (window A (L+s) n).card ≤ n := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases empty : window A (L+s) n = ∅
    · have b := goodEnd s n rfl
      unfold disc at b
      rw [empty,card_empty]
      omega
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨xt,xl,xr⟩ := mem_filter.mp hx
    let k := x-(L+s)
    let m := n-k-1
    have eq : x = L+(s+k) := by dsimp [k]; omega
    have kn : k<n := by dsimp [k]; omega
    have endEq : k+(1+m)=n := by dsimp [m]; omega
    have hit : L+(s+k) ∈ A := eq ▸ xt
    obtain ⟨miss,reset⟩ := marks (s+k) hit (by omega)
    have first := ih k kn s (by omega) reset
    have second := ih m (by omega) (s+k+1) (by omega)
      (fun t len ends => goodEnd t len (by omega))
    have share (P : Finset ℕ) (z : ℕ) :
        (window P z n).card = (window P z k).card + (window P (z+k) 1).card +
          (window P (z+k+1) m).card := by
      have a := card_split P z k (1+m)
      have b := card_split P (z+k) 1 m
      rw [endEq,b] at a
      omega
    have low := share T s
    have high := share A (L+s)
    rw [one_cell,if_neg miss] at low
    have sumEq : L+s+k=L+(s+k) := by omega
    have sumEq' : L+(s+k)+1=L+(s+k+1) := by omega
    rw [one_cell,sumEq,sumEq',if_pos hit] at high
    omega

/-- A counting version of the zero endpoint-discrepancy case of FGY 4.3.
The original interval contributes twice its cardinality. An occupied
translated position splits the interval into two smaller instances. -/
theorem doubled_window {T : Finset ℕ} {L w U : ℕ}
    (best : Maximizes T L w U) (hL : L ∈ T)
    (sep : ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) (s n : ℕ)
    (inside : s+n ≤ U) (goodEnd : ∀ t k : ℕ, t+k=s+n → disc T t k ≤ 0) :
    2*(window T s n).card + (window T (L+s) n).card ≤ n := by
  apply doubled_marked _ s n inside goodEnd
  intro x hit bound
  refine ⟨?_,suffix_nonpositive_of_sum best bound hit sep⟩
  intro hx
  have h := sep L hL x hx (L+x) hit
  omega

private theorem window_zero (T : Finset ℕ) (n : ℕ) : window T 0 n = T.filter (· < n) := by
  ext x
  simp [window]

/-- At any occupied translate of the left endpoint of a maximizing interval,
a doubled prefix and the following translated window occupy at most z places. -/
theorem anchor_density {T : Finset ℕ} {L w U z : ℕ} (best : Maximizes T L w U)
    (hL : L ∈ T) (hz : z ≤ U) (hit : L+z ∈ T)
    (sep : ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) :
    2*(T.filter (· < z)).card + (T.filter (· < L+z)).card ≤ z+(T.filter (· < L)).card := by
  have both := doubled_window best hL sep 0 z (by omega)
    (fun t k e => suffix_nonpositive_of_sum best hz hit sep t k (by omega))
  have part := card_split T 0 L z
  simp only [Nat.zero_add,Nat.add_zero,window_zero] at both part
  omega

/-- If a maximizing interval starts at the minimum, the double-hit case of
the three-prefix bound follows from §4.3. The endpoint u supplies strictness. -/
theorem residual_of_maximum_at_minimum {T : Finset ℕ} {a u w : ℕ}
    (best : Maximizes T a w (u+2*a+1)) (ha : a ∈ T) (amin : ∀x∈T, a ≤ x)
    (hu : u ∈ T) (hU : u+2*a ∈ T)
    (sep : ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) :
    (T.filter (· < u)).card + (T.filter (· < u+a)).card +
      (T.filter (· < u+2*a)).card < u+a := by
  have apos : 0 < a := by have h := sep a ha a ha a ha; omega
  have e : a+(u+a)=u+2*a := by omega
  have density := anchor_density (z := u+a) best ha (by omega) (e.symm ▸ hU) sep
  rw [e] at density
  have empty : T.filter (· < a) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨xt,xa⟩ := mem_filter.mp hx
    exact (amin x xt).not_gt xa
  rw [empty,card_empty] at density
  have sub : insert u (T.filter (· < u)) ⊆ T.filter (· < u+a) := by
    intro x hx
    obtain rfl | hx := mem_insert.mp hx
    · exact mem_filter.mpr ⟨hu,by omega⟩
    · obtain ⟨xt,xu⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨xt,by omega⟩
  have strict := card_le_card sub
  rw [card_insert_of_notMem (by simp)] at strict
  omega

/-- The difference-set part of FGY 4.3, combined with sum-freeness, for
the prefix reflected about the right end of the maximizing interval. -/
theorem reflected_prefix {T : Finset ℕ} {L w U a : ℕ} (best : Maximizes T L w U)
    (ha : a ∈ T) (amin : ∀x∈T, a ≤ x) (endpoint : L+w-1 ∈ T)
    (two : 2*a≤L+w)
    (sep : ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) :
    3*(T.filter (· < L+w-a)).card ≤ L+w-2*a := by
  let n := L+w-2*a
  let f (x : ℕ) := L+w-1-x
  let P := window T a n
  let A := P.image f
  have apos : 0 < a := by have h := sep a ha a ha a ha; omega
  have len : a+n=L+w-a := by dsimp [n]; omega
  have bound : L+w ≤ U := best.1
  have Pcard : P = T.filter (· < L+w-a) := by
    ext x
    simp only [P,window,mem_filter,len]
    constructor
    · rintro ⟨xt,_,hi⟩; exact ⟨xt,hi⟩
    · rintro ⟨xt,hi⟩; exact ⟨xt,amin x xt,hi⟩
  have cardA : A.card = P.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    obtain ⟨_,xl,xh⟩ := mem_filter.mp hx
    obtain ⟨_,yl,yh⟩ := mem_filter.mp hy
    dsimp [f] at e
    omega
  have allA : window A a n = A := by
    ext x
    simp only [window,mem_filter,and_iff_left_iff_imp]
    intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨_,yl,yh⟩ := mem_filter.mp hy
    dsimp [f]
    exact ⟨by omega,by omega⟩
  have forbidden (h : ℕ) (hm : h ∈ T) (d : ℕ) (diff : h ≤ d ∧ d ≤ h+1) :
      ∀x∈T, x+d ∉ T := by
    intro x hx hit
    have b := sep x hx h hm (x+d) hit
    omega
  have last : ∀ t k, t+k=a+n → disc T t k ≤ 0 := by
    intro t k e
    apply suffix_nonpositive_of_difference best (by omega) (by omega) _ t k e
    apply forbidden a ha
    omega
  have total := doubled_marked (T := T) (A := A) (L := 0) (U := U)
    (by
      intro x mark hU
      rw [Nat.zero_add] at mark
      obtain ⟨y,hy,hxy⟩ := mem_image.mp mark
      obtain ⟨yt,yl,yh⟩ := mem_filter.mp hy
      dsimp [f] at hxy
      refine ⟨?_,suffix_nonpositive_of_difference best hU (by omega) (forbidden y yt _ (by omega))⟩
      intro xt
      have b := sep x xt y yt (L+w-1) endpoint
      omega) a n (by omega) last
  rw [Nat.zero_add,allA,cardA] at total
  change 2*P.card+P.card ≤ n at total
  rw [Pcard] at total
  omega

private theorem prefix_split (T : Finset ℕ) (l r : ℕ) (lr : l≤r) :
    (T.filter (· < r)).card = (T.filter (· < l)).card + (window T l (r-l)).card := by
  have h := card_split T 0 l (r-l)
  rw [show l+(r-l)=r by omega] at h
  simpa only [Nat.zero_add,window_zero] using h

private theorem prefix_growth (T : Finset ℕ) (l r : ℕ) (lr : l≤r) :
    (T.filter (· < r)).card ≤ (T.filter (· < l)).card + (r-l) := by
  have sub : window T l (r-l) ⊆ Ico l r := by
    intro x hx
    obtain ⟨_,lo,hi⟩ := mem_filter.mp hx
    exact mem_Ico.mpr ⟨lo,by omega⟩
  have h := card_le_card sub
  rw [Nat.card_Ico] at h
  have split := prefix_split T l r lr
  omega

/-- A discrepancy maximum reaching the central prefix settles the double-hit
case. The reflected prefix gives a third copy of the same count, as in FGY 4.7. -/
theorem residual_of_late_maximum {T : Finset ℕ} {a u L w : ℕ}
    (best : Maximizes T L w (u+2*a)) (ha : a ∈ T) (amin : ∀x∈T, a ≤ x)
    (hu : u ∈ T) (late : u+a ≤ L+w)
    (sep : ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) :
    (T.filter (· < u)).card + (T.filter (· < u+a)).card +
      (T.filter (· < u+2*a)).card < u+a := by
  let z := L+w-a
  have apos : 0<a := by have h := sep a ha a ha a ha; omega
  have au := amin u hu
  have inside := best.1
  have uz : u≤z := by dsimp [z]; omega
  have zx : z≤u+a := by dsimp [z]; omega
  have zU : z ≤ u+2*a := by omega
  have endpoint := (endpoints_mem best ha (by omega)).2.2
  have triple := reflected_prefix best ha amin endpoint (by omega) sep
  change 3*(T.filter (· < z)).card ≤ L+w-2*a at triple
  have forbidden : ∀x∈T, x+a ∉ T := by
    intro x hx ht
    have b := sep x hx a ha (x+a) ht
    omega
  have pairedCard := paired T a z a forbidden
  have both := card_split T z a a
  have cover : window T z (u+2*a-z) ⊆ window T z (a+a) := by
    intro x hx
    obtain ⟨xt,lo,hi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xt,lo,by omega⟩
  have covers := card_le_card cover
  have pU := prefix_split T z (u+2*a) zU
  have terminal : (T.filter (· < u+2*a)).card ≤ (T.filter (· < z)).card + a := by omega
  have centre := prefix_growth T z (u+a) zx
  by_cases h : u < z
  · have sub : insert u (T.filter (· < u)) ⊆ T.filter (· < z) := by
      intro x hx
      obtain rfl | hx := mem_insert.mp hx
      · exact mem_filter.mpr ⟨hu,h⟩
      · obtain ⟨xt,lo⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨xt,by omega⟩
    have strict := card_le_card sub
    rw [card_insert_of_notMem (by simp)] at strict
    dsimp [z] at *
    omega
  · have e : z=u := by omega
    have miss : u+a-1 ∉ T := by
      intro ht
      have b := sep u hu a ha (u+a-1) ht
      omega
    have eq : T.filter (· < u+a) = T.filter (· < u+a-1) := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨xt,lo⟩
        refine ⟨xt,?_⟩
        by_contra! no
        have b : x=u+a-1 := by omega
        exact miss (b ▸ xt)
      · rintro ⟨xt,lo⟩; exact ⟨xt,by omega⟩
    have growth := prefix_growth T z (u+a-1) (by omega)
    rw [← eq,e] at growth
    rw [e] at terminal triple
    dsimp [z] at e
    omega

/-- A maximizing interval cannot begin in the first two minimum-length
blocks of a counterexample. This is the discrete reflected count in FGY §4.6. -/
theorem residual_of_early_maximum {T : Finset ℕ} {a u L w : ℕ}
    (best : Maximizes T L w (u+2*a)) (ha : a ∈ T) (amin : ∀x∈T, a ≤ x)
    (hu : u ∈ T) (hU : u+2*a ∈ T) (far : 2*a≤u) (early : L≤2*a)
    (sep : ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) :
    (T.filter (· < u)).card + (T.filter (· < u+a)).card +
      (T.filter (· < u+2*a)).card < u+a := by
  let y := u+2*a-L
  have apos : 0<a := by have h := sep a ha a ha a ha; omega
  have occupied := (endpoints_mem best ha (by omega)).2.1
  have aL := amin L occupied
  have inside := best.1
  have before : L<2*a := by
    have h := sep a ha a ha L occupied
    omega
  have uy : u<y := by dsimp [y]; omega
  have yx : y≤u+a := by dsimp [y]; omega
  have Ly : L≤y := by omega
  have ydef : L+y = u+2*a := by dsimp [y]; omega
  have empty : T.filter (· < a) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨xt,lo⟩ := mem_filter.mp hx
    exact (amin x xt).not_gt lo
  have initial := prefix_split T a L aL
  rw [empty,card_empty,zero_add] at initial
  have pre := disc_split T a (L-a) w
  rw [show a+(L-a)=L by omega] at pre
  have extBound := best.2 a (L-a+w) (by omega)
  have balance : disc T a (L-a) ≤ 0 := by omega
  unfold disc at balance
  have free (x : ℕ) (hx : x ∈ T) : x+a ∉ T := by
    intro ht
    have e := sep x hx a ha (x+a) ht
    omega
  have p := paired T a L a free
  have pd := card_split T L a a
  have sub : window T L L ⊆ window T L (a+a) := by
    intro x hx
    obtain ⟨xt,lo,hi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xt,lo,by omega⟩
  have cap := card_le_card sub
  have cap' := prefix_split T L (L+L) (by omega)
  rw [show L+L-L=L by omega] at cap'
  have reflection := mirror_pair (T := T) (l := a) (m := y) (n := L-a)
    (by
      intro v hv q hq eq
      have e := sep v hv q hq (u+2*a) hU
      omega)
  unfold disc at reflection
  have reflected := prefix_split T y (u+a) yx
  rw [show u+a-y=L-a by omega] at reflected
  have main := doubled_window best occupied sep L (y-L) (by omega)
    (fun t k ends => suffix_nonpositive_of_sum best (z := y) (by omega) (ydef.symm ▸ hU) sep t k (by omega))
  have first := prefix_split T L y Ly
  have second := prefix_split T (L+L) (u+2*a) (by omega)
  rw [show u+2*a-(L+L)=y-L by omega] at second
  have sub' : insert u (T.filter (· < u)) ⊆ T.filter (· < y) := by
    intro x hx
    obtain rfl | hx := mem_insert.mp hx
    · exact mem_filter.mpr ⟨hu,uy⟩
    · obtain ⟨xt,lo⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨xt,by omega⟩
  have strict := card_le_card sub'
  rw [card_insert_of_notMem (by simp)] at strict
  omega


end GreenThreeDiscrepancy

open GreenThreeDiscrepancy Finset

theorem OMA.solution : OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  classical
  intro T a u ha hu hu2 wide ha2 amin sep
  by_cases sol : (T.filter (· < u)).card + (T.filter (· < u+a)).card +
      (T.filter (· < u+2*a)).card < u+a
  · exact Or.inl sol
  right
  have forbid (x : ℕ) (hx : x ∈ T) : x+(a-1) ∉ T := by
    intro hit
    have h := sep x hx a ha (x+(a-1)) hit
    omega
  obtain ⟨L,w,hwa,best⟩ := exists_short_maximum (by omega : 0 < a-1) forbid (u+2*a)
  obtain ⟨hw,hL,hR⟩ := endpoints_mem best ha (by omega)
  have hl : 2*a < L := by
    by_contra! early
    exact sol (residual_of_early_maximum best ha amin hu hu2 wide.le early sep)
  have hr : L+w < u+a := by
    by_contra! late
    exact sol (residual_of_late_maximum best ha amin hu late sep)
  refine ⟨L,w,hl,hr,hw,by omega,hL,hR,?_,?_,?_⟩
  · intro s n h
    have v := best.2 s n h
    unfold disc window at v
    omega
  · intro z hz hit
    exact anchor_density best hL hz hit sep
  · exact reflected_prefix best ha amin hR (by omega) sep
