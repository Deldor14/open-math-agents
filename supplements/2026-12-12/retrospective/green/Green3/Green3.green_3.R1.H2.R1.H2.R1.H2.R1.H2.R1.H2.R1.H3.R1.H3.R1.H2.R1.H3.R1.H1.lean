import OMAReductions.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1

/-! Original Lean formalization of Franchi–Gowers–Yip, arXiv:2607.06073.
The integer proofs use half-open windows and the two offsets from adding
unit cells. -/
namespace GreenFGY

open Finset
open scoped Pointwise

def count (A : Finset ℕ) (n : ℕ) := (A.filter (· < n)).card
def half (A : Finset ℕ) := A.image (2*·) ∪ A.image (fun i => 2*i+1)

theorem mem_half {A : Finset ℕ} {z : ℕ} :
    z ∈ half A ↔ ∃ x ∈ A, z=2*x ∨ z=2*x+1 := by
  simp only [half,mem_union,mem_image]
  constructor
  · rintro (⟨x,hx,h⟩ | ⟨x,hx,h⟩)
    · exact ⟨x,hx,Or.inl h.symm⟩
    · exact ⟨x,hx,Or.inr h.symm⟩
  · rintro ⟨x,hx,h | h⟩
    · exact Or.inl ⟨x,hx,h.symm⟩
    · exact Or.inr ⟨x,hx,h.symm⟩

private theorem half_count (A : Finset ℕ) (n e : ℕ) (he : e ≤ 1) :
    count (half A) (2*n+e) = count A (n+e) + count A n := by
  let P := (A.filter (· < n+e)).image (2*·)
  let Q := (A.filter (· < n)).image (fun i => 2*i+1)
  have eq : (half A).filter (· < 2*n+e) = P ∪ Q := by
    ext z
    simp only [mem_filter,mem_half,P,Q,mem_union,mem_image]
    constructor
    · rintro ⟨⟨x,hx,h | h⟩,hl⟩
      · exact Or.inl ⟨x,⟨hx,by omega⟩,h.symm⟩
      · exact Or.inr ⟨x,⟨hx,by omega⟩,h.symm⟩
    · rintro (⟨x,⟨hx,hl⟩,h⟩ | ⟨x,⟨hx,hl⟩,h⟩)
      · exact ⟨⟨x,hx,Or.inl h.symm⟩,by omega⟩
      · exact ⟨⟨x,hx,Or.inr h.symm⟩,by omega⟩
  have dis : Disjoint P Q := by
    apply disjoint_left.mpr
    intro z hz hq
    obtain ⟨x,_,h1⟩ := mem_image.mp hz
    obtain ⟨y,_,h2⟩ := mem_image.mp hq
    omega
  have cp : P.card = count A (n+e) := card_image_of_injective _ (by intro x y h; dsimp at h; omega)
  have cq : Q.card = count A n := card_image_of_injective _ (by intro x y h; dsimp at h; omega)
  unfold count
  rw [eq,card_union_of_disjoint dis,cp,cq]
  rfl

private theorem reflect_before (A B : Finset ℕ) {n q : ℕ} (hq : q ≤ n)
    (noAdd : ∀ x ∈ A, ∀ y ∈ B, x+y+1 ≠ n) :
    count A q + count B n ≤ q+count B (n-q) := by
  let P := A.filter (· < q)
  let U := B.filter (fun y => n-q ≤ y ∧ y < n)
  let Q := U.image (fun y => n-1-y)
  have dis : Disjoint P Q := by
    apply disjoint_left.mpr
    intro x hx hxQ
    obtain ⟨y,hy,he⟩ := mem_image.mp hxQ
    obtain ⟨hyB,yl,yr⟩ := mem_filter.mp hy
    exact noAdd x (mem_filter.mp hx).1 y hyB (by omega)
  have sub : P ∪ Q ⊆ range q := by
    intro x hx
    rcases mem_union.mp hx with hp | hQ
    · exact mem_range.mpr (mem_filter.mp hp).2
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hQ
      obtain ⟨_,yl,yr⟩ := mem_filter.mp hy
      exact mem_range.mpr (by omega)
  have cq : Q.card=U.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    have hxn := (mem_filter.mp hx).2.2
    have hyn := (mem_filter.mp hy).2.2
    change n-1-x=n-1-y at e
    omega
  have he : B.filter (· < n) = B.filter (· < n-q) ∪ U := by
    ext x
    simp only [U,mem_filter,mem_union]
    by_cases hx : x ∈ B
    · simp only [hx,true_and]
      omega
    · simp only [hx,false_and,false_or]
  have hd : Disjoint (B.filter (· < n-q)) U := by
    apply disjoint_left.mpr
    intro y ha hb
    exact (not_lt_of_ge (mem_filter.mp hb).2.1) (mem_filter.mp ha).2
  have hh := card_le_card sub
  rw [card_union_of_disjoint dis,card_range,cq] at hh
  change count A q + U.card ≤ q at hh
  have ef : count B n = count B (n-q)+U.card := by rw [count,he,card_union_of_disjoint hd]; rfl
  omega

/-- Two balanced prefixes, with the first ending at a height that bounds
all heights of the second, cover the entire second prefix after addition
of the two possible cell-endpoint offsets. -/
theorem prefix_sum_coverage (A B : Finset ℕ) {m N h : ℕ}
    (hA : ∀ i ≤ m, i ≤ 2*count A i) (peak : 2*count A m = m+h)
    (hB : ∀ i ≤ N, i ≤ 2*count B i ∧ 2*count B i ≤ i+h)
    (k : ℕ) (hk : k < N) : k ∈ (A+B)+range 2 := by
  by_contra missing
  have noAdd (x : ℕ) (hx : x ∈ half A) (y : ℕ) (hy : y ∈ half B) : x+y+1 ≠ 2*k+1 := by
    intro he
    obtain ⟨i,hi,e1⟩ := mem_half.mp hx
    obtain ⟨j,hj,e2⟩ := mem_half.mp hy
    have either : k=i+j ∨ k=i+j+1 := by omega
    have hsum := mem_add.mpr ⟨i,hi,j,hj,rfl⟩
    apply missing
    rcases either with eq | eq
    · exact mem_add.mpr ⟨i+j,hsum,0,by decide,by omega⟩
    · exact mem_add.mpr ⟨i+j,hsum,1,by decide,by omega⟩
  obtain ⟨b0,_⟩ := hB k (by omega)
  obtain ⟨b1,_⟩ := hB (k+1) (by omega)
  by_cases km : k < m
  · have hc := reflect_before (half A) (half B) (q:=2*k+1) (le_refl _) noAdd
    rw [Nat.sub_self,show count (half B) 0=0 by simp [count],add_zero,
      half_count A k 1 (by decide),half_count B k 1 (by decide)] at hc
    have a0 := hA k (by omega)
    have a1 := hA (k+1) (by omega)
    omega
  · let r := k-m
    have er : r+m=k := Nat.sub_add_cancel (by omega)
    obtain ⟨_,br0⟩ := hB r (by omega)
    obtain ⟨_,br1⟩ := hB (r+1) (by omega)
    have hc := reflect_before (half A) (half B) (q:=2*m) (by omega) noAdd
    have ea := half_count A m 0 (by decide)
    simp only [add_zero] at ea
    rw [ea,half_count B k 1 (by decide),show 2*k+1-2*m=2*r+1 by omega,
      half_count B r 1 (by decide)] at hc
    omega



open Finset
open scoped Pointwise

theorem count_zero (A : Finset ℕ) : count A 0 = 0 := by simp [count]

theorem count_succ (A : Finset ℕ) (j : ℕ) :
    count A (j+1) = count A j + if j ∈ A then 1 else 0 := by
  classical
  by_cases hit : j ∈ A
  · have eq : A.filter (· < j+1) = insert j (A.filter (· < j)) := by
      ext z
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨hz,hl⟩
        by_cases ze : z=j
        · exact Or.inl ze
        · exact Or.inr ⟨hz,by omega⟩
      · rintro (rfl|⟨hz,hl⟩)
        · exact ⟨hit,by omega⟩
        · exact ⟨hz,by omega⟩
    unfold count
    rw [eq,card_insert_of_notMem (by simp),if_pos hit]
  · have eq : A.filter (· < j+1) = A.filter (· < j) := by
      ext z
      simp only [mem_filter]
      constructor
      · rintro ⟨hz,hl⟩
        have zn : z ≠ j := fun e => hit (e ▸ hz)
        exact ⟨hz,by omega⟩
      · rintro ⟨hz,hl⟩
        exact ⟨hz,by omega⟩
    unfold count
    rw [eq,if_neg hit,Nat.add_zero]

/-- The initial balanced excursion in the path with rises on members and
falls on missing integers. The given height occurs at a prefix of length k. -/
structure Excursion (A : Finset ℕ) (m h : ℕ) : Prop where
  ends : 2*count A m = m
  gap : m ∉ A
  bounds : ∀ i ≤ m, i ≤ 2*count A i ∧ 2*count A i ≤ i+h
  peak : ∃ k ≤ m, 2*count A k = k+h

theorem exists_excursion (A : Finset ℕ) : ∃ m h, Excursion A m h := by
  classical
  have stop : ∃ j, 2*count A j < j := by
    refine ⟨2*A.card+1,?_⟩
    have c : count A (2*A.card+1) ≤ A.card := card_filter_le _ _
    omega
  let s := Nat.find stop
  have fail : 2*count A s < s := Nat.find_spec stop
  have init (i : ℕ) (hi : i < s) : i ≤ 2*count A i :=
    Nat.le_of_not_gt (Nat.find_min stop hi)
  have spos : 0 < s := by omega
  let m := s-1
  have ms : m+1=s := by dsimp [m]; omega
  have base := init m (by omega)
  have step := count_succ A m
  rw [ms] at step
  have gap : m ∉ A := by
    intro hit
    rw [if_pos hit] at step
    omega
  rw [if_neg gap] at step
  have ends : 2*count A m = m := by omega
  let levels := (range (m+1)).image (fun i => 2*count A i-i)
  have nz : levels.Nonempty := ⟨_,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩
  let h := levels.max' nz
  obtain ⟨k,hk,eq⟩ := mem_image.mp (max'_mem levels nz)
  have kl : k < m+1 := mem_range.mp hk
  have kb := init k (by omega)
  have top : 2*count A k-k=h := eq
  refine ⟨m,h,ends,gap,?_,k,by omega,by omega⟩
  intro i hi
  have ib := init i (by omega)
  have le : 2*count A i-i ≤ h := le_max' levels _ (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
  exact ⟨ib,by omega⟩

theorem excursion_nonempty {A : Finset ℕ} {m h : ℕ} (head : Excursion A m h)
    (begins : 0 ∈ A) : 0 < m ∧ 0 < h ∧ 0 < count A m := by
  have hm : 0 < m := by
    by_contra! hz
    exact head.gap (by simpa [show m=0 by omega] using begins)
  have one := count_succ A 0
  rw [count_zero,if_pos begins] at one
  have bound := (head.bounds 1 (by omega)).2
  have endBound := head.ends
  change count A 1 = 1 at one
  exact ⟨hm,by omega,by omega⟩

theorem excursion_sum_coverage (A B : Finset ℕ) {m n d e : ℕ}
    (left : Excursion A m d) (right : Excursion B n e) (le : e ≤ d) (k : ℕ) (hk : k<n) :
    k ∈ (A+B)+range 2 := by
  obtain ⟨x,hx,peak⟩ := left.peak
  refine prefix_sum_coverage A B (m:=x) (N:=n) (h:=d) (fun i hi => (left.bounds i (hi.trans hx)).1)
    peak (fun i hi => ?_) k hk
  obtain ⟨pos,neg⟩ := right.bounds i hi
  exact ⟨pos,by omega⟩



open Finset
open scoped Pointwise

def tail (A : Finset ℕ) (p : ℕ) := (A.filter (p ≤ ·)).image (·-p)

theorem mem_tail {A : Finset ℕ} {p x : ℕ} : x ∈ tail A p ↔ p+x ∈ A := by
  constructor
  · intro hit
    obtain ⟨y,hy,e⟩ := mem_image.mp hit
    obtain ⟨hy,lo⟩ := mem_filter.mp hy
    have eq : p+x=y := by change y-p=x at e; omega
    rwa [eq]
  · intro hit
    exact mem_image.mpr ⟨p+x,mem_filter.mpr ⟨hit,by omega⟩,by omega⟩

theorem tail_count (A : Finset ℕ) (p n : ℕ) :
    count (tail A p) n = (A.filter (fun x => p ≤ x ∧ x < p+n)).card := by
  let U := A.filter (fun x => p ≤ x ∧ x < p+n)
  have eq : (tail A p).filter (· < n) = U.image (·-p) := by
    ext x
    constructor
    · intro h
      obtain ⟨hx,lt⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨p+x,mem_filter.mpr ⟨mem_tail.mp hx,by omega,by omega⟩,by omega⟩
    · intro h
      obtain ⟨y,hy,e⟩ := mem_image.mp h
      obtain ⟨hit,lo,hi⟩ := mem_filter.mp hy
      change y-p=x at e
      exact mem_filter.mpr ⟨mem_tail.mpr (by rwa [show p+x=y by omega]),by omega⟩
  unfold count
  rw [eq]
  apply card_image_of_injOn
  intro x hx y hy he
  have xl := (mem_filter.mp hx).2.1
  have yl := (mem_filter.mp hy).2.1
  change x-p=y-p at he
  omega

/-- Every interval has discrepancy at most D. -/
def Capped (A : Finset ℕ) (D : ℕ) : Prop := ∀ p n, 2*count (tail A p) n ≤ n+D

theorem capped_mono {A B : Finset ℕ} {D : ℕ} (sub : A ⊆ B) (h : Capped B D) :
    Capped A D := by
  intro p n
  have z := h p n
  rw [tail_count] at z ⊢
  have k := card_le_card (filter_subset_filter (fun x : ℕ => p ≤ x ∧ x < p+n) sub)
  omega

theorem lift_sum {A B : Finset ℕ} {b k : ℕ} (h : k ∈ (A+tail B b)+range 2) :
    b+k ∈ (A+B)+range 2 := by
  obtain ⟨t,ht,e,he,eq⟩ := mem_add.mp h
  obtain ⟨i,hi,j,hj,et⟩ := mem_add.mp ht
  exact mem_add.mpr ⟨i+(b+j),mem_add.mpr ⟨i,hi,b+j,mem_tail.mp hj,rfl⟩,e,he,by omega⟩

theorem anchored_sum (A : Finset ℕ) {m D : ℕ}
    (balance : ∀ i ≤ m, i ≤ 2*count A i) (peak : 2*count A m=m+D)
    (B : Finset ℕ) (M : ℕ) (capped : Capped B D) (bounded : ∀ x ∈ B, x < M) :
    2*B.card ≤ (((A+B)+range 2).filter (· < M+D)).card := by
  classical
  induction hN : B.card using Nat.strong_induction_on generalizing B with
  | h N ih =>
    by_cases empty : B = ∅
    · have z : N=0 := by simpa [empty] using hN.symm
      simp [z]
    have ne := nonempty_iff_ne_empty.mpr empty
    let b := B.min' ne
    have hb : b ∈ B := min'_mem B ne
    have low (x : ℕ) (hx : x ∈ B) : b ≤ x := min'_le B x hx
    obtain ⟨n,e,head⟩ := exists_excursion (tail B b)
    have starts : 0 ∈ tail B b := mem_tail.mpr (by simpa using hb)
    obtain ⟨hn,_,hcount⟩ := excursion_nonempty head starts
    obtain ⟨k,_,hp⟩ := head.peak
    have cap := capped b k
    have hD : e ≤ D := by omega
    let U := B.filter (· < b+n)
    let V := B.filter (b+n ≤ ·)
    have cu : count (tail B b) n = U.card := by
      rw [tail_count]
      congr 1
      ext x
      simp only [U,mem_filter]
      exact ⟨fun ⟨hit,_,hi⟩ => ⟨hit,hi⟩,fun ⟨hit,hi⟩ => ⟨hit,low x hit,hi⟩⟩
    have partition : U.card+V.card=B.card := by
      have part := card_filter_add_card_filter_not (s:=B) (fun x => x < b+n)
      simpa only [U,V,not_lt] using part
    have less : V.card < N := by omega
    have sub : V ⊆ B := filter_subset _ _
    have other := ih V.card less V (capped_mono sub capped) (fun x hx => bounded x (sub hx)) rfl
    have bound_n : b+n ≤ M+D := by
      by_contra! large
      have src := capped b (M-b)
      have full : count (tail B b) (M-b)=count (tail B b) n := by
        unfold count
        congr 1
        ext x
        simp only [mem_filter,mem_tail]
        constructor
        · rintro ⟨hit,hi⟩
          exact ⟨hit,by omega⟩
        · rintro ⟨hit,hi⟩
          have h := bounded (b+x) hit
          exact ⟨hit,by omega⟩
      rw [full,head.ends] at src
      have bm := bounded b hb
      omega
    let S := ((A+V)+range 2).filter (· < M+D)
    let K := Ico b (b+n)
    have sep : Disjoint K S := by
      apply disjoint_left.mpr
      intro x hk hs
      have hi := (mem_Ico.mp hk).2
      obtain ⟨t,ht,z,_,he⟩ := mem_add.mp (mem_filter.mp hs).1
      obtain ⟨i,_,j,hj,eq⟩ := mem_add.mp ht
      have lo := (mem_filter.mp hj).2
      omega
    have all : K ∪ S ⊆ ((A+B)+range 2).filter (· < M+D) := by
      intro x hx
      rcases mem_union.mp hx with hk|hs
      · obtain ⟨lo,up⟩ := mem_Ico.mp hk
        have cov := prefix_sum_coverage A (tail B b) (N:=n) balance peak
          (fun i hi => ⟨(head.bounds i hi).1,(head.bounds i hi).2.trans (by omega)⟩)
          (x-b) (by omega)
        have lifted := lift_sum cov
        have eq : b+(x-b)=x := by omega
        exact mem_filter.mpr ⟨eq ▸ lifted,by omega⟩
      · obtain ⟨hit,lt⟩ := mem_filter.mp hs
        obtain ⟨t,ht,e,he,eq⟩ := mem_add.mp hit
        obtain ⟨i,hi,j,hj,et⟩ := mem_add.mp ht
        exact mem_filter.mpr ⟨mem_add.mpr ⟨t,mem_add.mpr ⟨i,hi,j,sub hj,et⟩,e,he,eq⟩,lt⟩
    have final := card_le_card all
    rw [card_union_of_disjoint sep] at final
    have ck : K.card=n := by simp [K]
    have endcard := head.ends
    change 2*V.card ≤ S.card at other
    omega



open Finset
open scoped Pointwise

theorem tail_zero (A : Finset ℕ) : tail A 0=A := by ext x; simp [mem_tail]
theorem tail_tail (A : Finset ℕ) (p j : ℕ) : tail (tail A p) j=tail A (p+j) := by
  ext x
  simp only [mem_tail,Nat.add_assoc]

theorem count_split (A : Finset ℕ) (p n : ℕ) :
    count A (p+n)=count A p+count (tail A p) n := by
  rw [tail_count]
  have split : A.filter (· < p+n) =
      A.filter (· < p) ∪ A.filter (fun x => p ≤ x ∧ x < p+n) := by
    ext x
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hit,hi⟩
      by_cases lo : x < p
      · exact Or.inl ⟨hit,lo⟩
      · exact Or.inr ⟨hit,by omega,hi⟩
    · rintro (⟨hit,lo⟩|⟨hit,lo,hi⟩) <;> exact ⟨hit,by omega⟩
  have dis : Disjoint (A.filter (· < p)) (A.filter (fun x => p ≤ x ∧ x < p+n)) := by
    apply disjoint_left.mpr
    intro x hl hr
    exact (not_lt_of_ge (mem_filter.mp hr).2.1) (mem_filter.mp hl).2
  unfold count
  rw [split,card_union_of_disjoint dis]

theorem cap_tail {A : Finset ℕ} {D : ℕ} (h : Capped A D) (j : ℕ) :
    Capped (tail A j) D := by
  intro p n
  rw [tail_tail]
  exact h _ _

def Reaches (A : Finset ℕ) (D : ℕ) : Prop :=
  ∃ p n, n+D ≤ 2*count (tail A p) n

theorem reaches_tail_after_excursion {A : Finset ℕ} {D m h : ℕ}
    (big : Reaches A D) (head : Excursion A m h) (small : h<D) : Reaches (tail A m) D := by
  obtain ⟨p,n,rise⟩ := big
  by_cases pm : m ≤ p
  · refine ⟨p-m,n,?_⟩
    rwa [tail_tail,show m+(p-m)=p by omega]
  have diff := count_split A p n
  have ppos := (head.bounds p (by omega)).1
  have behind : m ≤ p+n := by
    by_contra! early
    have cap := (head.bounds (p+n) early.le).2
    omega
  refine ⟨0,p+n-m,?_⟩
  rw [tail_zero]
  have diff' := count_split A m (p+n-m)
  rw [show m+(p+n-m)=p+n by omega] at diff'
  have endval := head.ends
  omega

theorem reaches_normalize {A : Finset ℕ} {D b : ℕ}
    (positive : 0<D) (big : Reaches A D) (lower : ∀ x ∈ A, b ≤ x) : Reaches (tail A b) D := by
  obtain ⟨p,n,rise⟩ := big
  by_cases pb : b ≤ p
  · refine ⟨p-b,n,?_⟩
    rwa [tail_tail,show b+(p-b)=p by omega]
  have zero (j : ℕ) (hj : j ≤ b) : count A j=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h1 := (mem_filter.mp hx).2
    have h2 := lower x (mem_filter.mp hx).1
    omega
  have d := count_split A p n
  have zp := zero p (by omega)
  have endpos : b ≤ p+n := by
    by_contra! prior
    have z := zero (p+n) prior.le
    omega
  refine ⟨0,p+n-b,?_⟩
  rw [tail_zero]
  have d' := count_split A b (p+n-b)
  rw [show b+(p+n-b)=p+n by omega] at d'
  have zb := zero b le_rfl
  omega

theorem tail_card (A : Finset ℕ) (b : ℕ) : (tail A b).card=(A.filter (b ≤ ·)).card := by
  apply card_image_of_injOn
  intro x hx y hy e
  have xl := (mem_filter.mp hx).2
  have yl := (mem_filter.mp hy).2
  change x-b=y-b at e
  omega

theorem normalize_card {A : Finset ℕ} {b : ℕ} (lower : ∀ x ∈ A,b ≤ x) : (tail A b).card=A.card := by
  rw [tail_card,filter_eq_self.mpr lower]

def reverse (A : Finset ℕ) (M : ℕ) := A.image (M-·)

theorem mem_reverse {A : Finset ℕ} {M x : ℕ} (bound : ∀ y ∈ A, y ≤ M) :
    x ∈ reverse A M ↔ x ≤ M ∧ M-x ∈ A := by
  constructor
  · intro hit
    obtain ⟨y,hy,e⟩ := mem_image.mp hit
    change M-y=x at e
    have lim := bound y hy
    exact ⟨by omega,by rwa [show M-x=y by omega]⟩
  · rintro ⟨lo,hit⟩
    exact mem_image.mpr ⟨M-x,hit,by omega⟩

theorem reverse_card {A : Finset ℕ} {M : ℕ} (bound : ∀ y ∈ A,y ≤ M) :
    (reverse A M).card=A.card := by
  apply card_image_of_injOn
  intro x hx y hy e
  have xl := bound x hx; have yl := bound y hy
  change M-x=M-y at e
  omega

theorem reverse_inv {A : Finset ℕ} {M : ℕ} (bound : ∀ y ∈ A,y ≤ M) :
    reverse (reverse A M) M=A := by
  have rhs (y : ℕ) (hy : y ∈ reverse A M) := (mem_reverse bound |>.mp hy).1
  ext x
  rw [mem_reverse rhs,mem_reverse bound]
  constructor
  · rintro ⟨lo,_,hit⟩
    rwa [show M-(M-x)=x by omega] at hit
  · intro hit
    have xl := bound x hit
    exact ⟨xl,by omega,by rwa [show M-(M-x)=x by omega]⟩

theorem reverse_prefix {A : Finset ℕ} {M : ℕ} (bound : ∀ y ∈ A,y ≤ M)
    {p n : ℕ} (inside : p+n ≤ M+1) :
    count (tail (reverse A M) p) n = count (tail A (M+1-(p+n))) n := by
  rw [tail_count,tail_count]
  let U := A.filter (fun x => M+1-(p+n) ≤ x ∧ x < M+1-(p+n)+n)
  have e : (reverse A M).filter (fun x => p ≤ x ∧ x < p+n) = reverse U M := by
    ext x
    rw [mem_filter,mem_reverse bound,mem_reverse (fun y hy => bound y (mem_filter.mp hy).1)]
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨lo,hit⟩,left,right⟩
      exact ⟨lo,hit,by omega,by omega⟩
    · rintro ⟨lo,hit,left,right⟩
      exact ⟨⟨lo,hit⟩,by omega,by omega⟩
  rw [e,reverse_card (fun y hy => bound y (mem_filter.mp hy).1)]

theorem count_clip {A : Finset ℕ} {M : ℕ} (bound : ∀ y ∈ A,y ≤ M) (p n : ℕ) :
    count (tail A p) n = count (tail A p) (min n (M+1-p)) := by
  rw [tail_count,tail_count]
  congr 1
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨hit,lo,hi⟩
    have max := bound x hit
    exact ⟨hit,lo,by omega⟩
  · rintro ⟨hit,lo,hi⟩
    exact ⟨hit,lo,by omega⟩

theorem cap_reverse {A : Finset ℕ} {M D : ℕ} (bound : ∀ y ∈ A,y ≤ M) (cap : Capped A D) :
    Capped (reverse A M) D := by
  have bound' (y : ℕ) (hy : y ∈ reverse A M) := (mem_reverse bound |>.mp hy).1
  intro p n
  rw [count_clip bound' p n]
  by_cases high : M+1<p
  · simp [show M+1-p=0 by omega,count_zero]
  rw [reverse_prefix bound (by omega)]
  have c := cap (M+1-(p+min n (M+1-p))) (min n (M+1-p))
  omega

theorem reaches_reverse {A : Finset ℕ} {M D : ℕ} (bound : ∀ y ∈ A,y ≤ M)
    (pos : 0<D) (big : Reaches A D) : Reaches (reverse A M) D := by
  obtain ⟨p,n,rise⟩ := big
  let w := min n (M+1-p)
  have orig := count_clip bound p n
  change count (tail A p) n = count (tail A p) w at orig
  have wpos : 0<w := by
    by_contra! hp
    have wz : w=0 := by omega
    rw [wz,count_zero] at orig
    omega
  have wl : p+w ≤ M+1 := by dsimp [w] at *; omega
  have wn : w ≤ n := min_le_left _ _
  refine ⟨M+1-(p+w),w,?_⟩
  rw [reverse_prefix bound (by omega),show M+1-(M+1-(p+w)+w)=p by omega]
  omega



open Finset
open scoped Pointwise

def sums (A B : Finset ℕ) := (A+B)+range 2

theorem mem_sums {A B : Finset ℕ} {t : ℕ} :
    t ∈ sums A B ↔ ∃ x ∈ A, ∃ y ∈ B, ∃ e ≤ 1,x+y+e=t := by
  constructor
  · intro hit
    obtain ⟨s,hs,e,he,rfl⟩ := mem_add.mp hit
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hs
    exact ⟨x,hx,y,hy,e,by have z := mem_range.mp he; omega,rfl⟩
  · rintro ⟨x,hx,y,hy,e,he,rfl⟩
    exact mem_add.mpr ⟨x+y,mem_add.mpr ⟨x,hx,y,hy,rfl⟩,e,mem_range.mpr (by omega),rfl⟩

theorem sums_comm (A B : Finset ℕ) : sums A B=sums B A := by unfold sums; rw [add_comm A B]

theorem normalize_sums {A B : Finset ℕ} {a b : ℕ} (loA : ∀x ∈ A,a ≤ x)
    (loB : ∀x ∈ B,b ≤ x) : (sums (tail A a) (tail B b)).card = (sums A B).card := by
  let U := sums (tail A a) (tail B b)
  have eq : U.image (fun x => a+b+x)=sums A B := by
    ext t
    constructor
    · intro h
      obtain ⟨z,hz,e⟩ := mem_image.mp h
      obtain ⟨x,hx,y,hy,k,hk,et⟩ := mem_sums.mp hz
      exact mem_sums.mpr ⟨a+x,mem_tail.mp hx,b+y,mem_tail.mp hy,k,hk,by omega⟩
    · intro h
      obtain ⟨x,hx,y,hy,k,hk,e⟩ := mem_sums.mp h
      have xl := loA x hx
      have yl := loB y hy
      exact mem_image.mpr ⟨x-a+(y-b)+k,mem_sums.mpr
        ⟨x-a,mem_tail.mpr (by rwa [show a+(x-a)=x by omega]),
         y-b,mem_tail.mpr (by rwa [show b+(y-b)=y by omega]),k,hk,rfl⟩,by omega⟩
  have card := card_image_of_injective U (add_right_injective (a+b))
  rwa [eq,eq_comm] at card

theorem sums_bound {A B : Finset ℕ} {M N : ℕ} (ha : ∀x ∈ A,x ≤ M) (hb : ∀y ∈ B,y ≤ N)
    {x : ℕ} (hx : x ∈ sums A B) : x ≤ M+N+1 := by
  obtain ⟨i,hi,j,hj,k,hk,e⟩ := mem_sums.mp hx
  have ai := ha i hi; have bj := hb j hj
  omega

theorem reverse_sums {A B : Finset ℕ} {M N : ℕ}
    (ha : ∀x ∈ A,x ≤ M) (hb : ∀y ∈ B,y ≤ N) :
    sums (reverse A M) (reverse B N)=reverse (sums A B) (M+N+1) := by
  ext t
  rw [mem_reverse (fun _ hx => sums_bound ha hb hx)]
  constructor
  · intro hit
    obtain ⟨i,hi,j,hj,e,he,eq⟩ := mem_sums.mp hit
    obtain ⟨il,ai⟩ := (mem_reverse ha).mp hi
    obtain ⟨jl,bj⟩ := (mem_reverse hb).mp hj
    exact ⟨by omega,mem_sums.mpr ⟨M-i,ai,N-j,bj,1-e,by omega,by omega⟩⟩
  · rintro ⟨tl,hit⟩
    obtain ⟨i,hi,j,hj,e,he,eq⟩ := mem_sums.mp hit
    have il := ha i hi
    have jl := hb j hj
    exact mem_sums.mpr ⟨M-i,mem_image.mpr ⟨i,hi,rfl⟩,N-j,mem_image.mpr ⟨j,hj,rfl⟩,
      1-e,by omega,by omega⟩

def Bound (A B : Finset ℕ) (D : ℕ) : Prop := 2*A.card+2*B.card ≤ (sums A B).card+2*D

theorem opposite_anchors {A B : Finset ℕ} {M N D m n : ℕ}
    (ha : ∀x ∈ A,x ≤ M) (hb : ∀y ∈ B,y ≤ N) (ca : Capped A D) (cb : Capped B D)
    (front : Excursion A m D) (back : Excursion (reverse B N) n D) : Bound A B D := by
  obtain ⟨k,km,pk⟩ := front.peak
  obtain ⟨j,jn,pj⟩ := back.peak
  let S := sums A B
  let P := S.filter (· < N+1+D)
  let Q := S.filter (fun x => N+1 ≤ x+D)
  have left : 2*B.card ≤ P.card := anchored_sum A (fun i hi => (front.bounds i (hi.trans km)).1)
    pk B (N+1) cb (fun x hx => Nat.lt_succ_of_le (hb x hx))
  have right := anchored_sum (reverse B N) (fun i hi => (back.bounds i (hi.trans jn)).1)
    pj (reverse A M) (M+1) (cap_reverse ha ca)
    (fun x hx => Nat.lt_succ_of_le ((mem_reverse ha).mp hx).1)
  change 2*(reverse A M).card ≤ ((sums (reverse B N) (reverse A M)).filter (· < M+1+D)).card at right
  rw [reverse_card ha,sums_comm,reverse_sums ha hb] at right
  have eq : (reverse (sums A B) (M+N+1)).filter (· < M+1+D) = reverse Q (M+N+1) := by
    ext x
    rw [mem_filter,mem_reverse (fun _ hx => sums_bound ha hb hx),
      mem_reverse (fun _ hx => sums_bound ha hb (mem_filter.mp hx).1)]
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨xl,hit⟩,hi⟩
      exact ⟨xl,hit,by omega⟩
    · rintro ⟨xl,hit,hi⟩
      exact ⟨⟨xl,hit⟩,by omega⟩
  rw [eq,reverse_card (fun _ hx => sums_bound ha hb (mem_filter.mp hx).1)] at right
  have overlap : P ∩ Q ⊆ Ico (N+1-D) (N+1+D) := by
    intro x hx
    obtain ⟨hp,hq⟩ := mem_inter.mp hx
    have hi := (mem_filter.mp hp).2; have lo := (mem_filter.mp hq).2
    exact mem_Ico.mpr ⟨by omega,hi⟩
  have cap := card_le_card overlap
  rw [Nat.card_Ico] at cap
  have join : P ∪ Q ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  change 2*A.card ≤ Q.card at right
  have upper := card_le_card join
  have sum := card_union_add_card_inter P Q
  change 2*A.card+2*B.card ≤ S.card+2*D
  omega

def Smaller (N D : ℕ) := ∀ A B : Finset ℕ, A.card+B.card < N → Capped A D → Capped B D →
  Reaches A D → Reaches B D → Bound A B D

theorem bound_comm (A B : Finset ℕ) (D : ℕ) : Bound A B D ↔ Bound B A D := by
  unfold Bound
  rw [sums_comm,add_comm (2*A.card) (2*B.card)]

theorem peel {A B : Finset ℕ} {m n e d D : ℕ}
    (_za : 0 ∈ A) (zb : 0 ∈ B) (a : Excursion A m e) (b : Excursion B n d) (fits : d ≤ e)
    (small : d<D) (ca : Capped A D) (cb : Capped B D) (pa : Reaches A D) (pb : Reaches B D)
    (ih : Smaller (A.card+B.card) D) : Bound A B D := by
  let V := B.filter (n ≤ ·)
  have pv : Reaches V D := by
    obtain ⟨p,w,h⟩ := reaches_tail_after_excursion pb b small
    rw [tail_tail] at h
    have eq : tail V (n+p)=tail B (n+p) := by
      ext x
      simp only [V,mem_tail,mem_filter]
      exact ⟨And.left,fun hit => ⟨hit,by omega⟩⟩
    exact ⟨n+p,w,by rwa [eq]⟩
  have part : count B n+V.card=B.card := by
    simpa only [count,V,not_lt] using card_filter_add_card_filter_not (s:=B) (fun x => x<n)
  have hn := (excursion_nonempty b zb).2.2
  have sub : V ⊆ B := filter_subset _ _
  have smallerResult := ih A V (by omega) ca (capped_mono sub cb) pa pv
  have sep : Disjoint (range n) (sums A V) := by
    apply disjoint_left.mpr
    intro x hx hit
    obtain ⟨i,_,j,hj,k,_,eq⟩ := mem_sums.mp hit
    have lo := (mem_filter.mp hj).2; have hi := mem_range.mp hx
    omega
  have all : range n ∪ sums A V ⊆ sums A B := by
    intro x hx
    rcases mem_union.mp hx with hr|hs
    · exact excursion_sum_coverage A B a b fits x (mem_range.mp hr)
    · obtain ⟨i,hi,j,hj,k,hk,eq⟩ := mem_sums.mp hs
      exact mem_sums.mpr ⟨i,hi,j,sub hj,k,hk,eq⟩
  have lower := card_le_card all
  rw [card_union_of_disjoint sep,card_range] at lower
  have ends := b.ends
  unfold Bound at smallerResult ⊢
  omega

theorem front_alternative {A B : Finset ℕ} {D : ℕ}
    (za : 0 ∈ A) (zb : 0 ∈ B) (ca : Capped A D) (cb : Capped B D)
    (pa : Reaches A D) (pb : Reaches B D) (ih : Smaller (A.card+B.card) D) :
    Bound A B D ∨ (∃ m, Excursion A m D) ∧ ∃ n, Excursion B n D := by
  obtain ⟨m,e,a⟩ := exists_excursion A
  obtain ⟨n,d,b⟩ := exists_excursion B
  obtain ⟨i,_,ha⟩ := a.peak
  obtain ⟨j,_,hb⟩ := b.peak
  have ea := ca 0 i; have eb := cb 0 j
  rw [tail_zero] at ea eb
  by_cases ds : d<D ∧ d≤e
  · exact Or.inl (peel za zb a b ds.2 ds.1 ca cb pa pb ih)
  by_cases es : e<D ∧ e≤d
  · have ih' : Smaller (B.card+A.card) D := by rwa [Nat.add_comm B.card A.card]
    exact Or.inl ((bound_comm A B D).mpr (peel zb za b a es.2 es.1 cb ca pb pa ih'))
  have eD : e=D := by omega
  have dD : d=D := by omega
  exact Or.inr ⟨⟨m,eD ▸ a⟩,n,dD ▸ b⟩

theorem normalized_double {A B : Finset ℕ} {D : ℕ}
    (pos : 0<D) (za : 0 ∈ A) (zb : 0 ∈ B) (ca : Capped A D) (cb : Capped B D)
    (pa : Reaches A D) (pb : Reaches B D) (ih : Smaller (A.card+B.card) D) : Bound A B D := by
  rcases front_alternative za zb ca cb pa pb ih with done|⟨⟨m,pa'⟩,_⟩
  · exact done
  let M := A.max' ⟨0,za⟩
  let N := B.max' ⟨0,zb⟩
  have ha (x : ℕ) (hx : x ∈ A) : x ≤ M := le_max' A x hx
  have hb (x : ℕ) (hx : x ∈ B) : x ≤ N := le_max' B x hx
  have ra : 0 ∈ reverse A M := (mem_reverse ha).mpr ⟨Nat.zero_le _,by simpa using max'_mem A ⟨0,za⟩⟩
  have rb : 0 ∈ reverse B N := (mem_reverse hb).mpr ⟨Nat.zero_le _,by simpa using max'_mem B ⟨0,zb⟩⟩
  have ih' : Smaller ((reverse A M).card+(reverse B N).card) D := by rwa [reverse_card ha,reverse_card hb]
  rcases front_alternative ra rb (cap_reverse ha ca) (cap_reverse hb cb)
    (reaches_reverse ha pos pa) (reaches_reverse hb pos pb) ih' with done|⟨_,⟨n,pb'⟩⟩
  · unfold Bound at done ⊢
    rwa [reverse_card ha,reverse_card hb,reverse_sums ha hb,reverse_card (fun _ hx => sums_bound ha hb hx)] at done
  · exact opposite_anchors ha hb ca cb pa' pb'

/-- Equal maximal discrepancies give a doubling estimate for the cell sumset. -/
theorem discrete_sumset {A B : Finset ℕ} {D : ℕ} (pos : 0<D)
    (ca : Capped A D) (cb : Capped B D) (pa : Reaches A D) (pb : Reaches B D) : Bound A B D := by
  classical
  induction hN : A.card+B.card using Nat.strong_induction_on generalizing A B with
  | h N ih =>
    have nonempty (S : Finset ℕ) (p : Reaches S D) : S.Nonempty := by
      by_contra! empty
      obtain ⟨j,w,h⟩ := p
      rw [empty] at h
      simp [tail,count] at h
      omega
    let a := A.min' (nonempty A pa)
    let b := B.min' (nonempty B pb)
    have a0 : 0 ∈ tail A a := mem_tail.mpr (by simpa using min'_mem A (nonempty A pa))
    have b0 : 0 ∈ tail B b := mem_tail.mpr (by simpa using min'_mem B (nonempty B pb))
    have loA (x : ℕ) (hx : x ∈ A) : a ≤ x := min'_le A x hx
    have loB (x : ℕ) (hx : x ∈ B) : b ≤ x := min'_le B x hx
    have ih' : Smaller ((tail A a).card+(tail B b).card) D := by
      rw [normalize_card loA,normalize_card loB,hN]
      intro T U sm ct cu pt pu
      exact ih _ sm ct cu pt pu rfl
    have res := normalized_double pos a0 b0 (cap_tail ca a) (cap_tail cb b)
      (reaches_normalize pos pa loA) (reaches_normalize pos pb loB) ih'
    unfold Bound at res ⊢
    rwa [normalize_card loA,normalize_card loB,normalize_sums loA loB] at res



open Finset
open scoped Pointwise

theorem interval_difference_packing {T : Finset ℕ} {a u : ℕ} (pos : ∀ x ∈ T,0 < x)
    (sep : ∀ i ∈ T,∀ j ∈ T,∀ l ∈ T,l+1 < i+j ∨ i+j+2 < l) :
    let P := T.filter (fun x => a ≤ x ∧ x<u+a)
    (sums P (reverse P (u+a))).card+2*count T u ≤ 2*u := by
  classical
  let M := u+a
  let P := T.filter (fun x => a ≤ x ∧ x<M)
  let R := T.filter (· < u)
  let S := sums P (reverse P M)
  let X := R.image (fun x => M+x)
  let Y := R.image (fun x => M+1-x)
  have bnd (x : ℕ) (hx : x ∈ P) : x ≤ M := (mem_filter.mp hx).2.2.le
  have cx : X.card=R.card := card_image_of_injective _ (add_right_injective M)
  have cy : Y.card=R.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    have xl := (mem_filter.mp hx).2
    have yl := (mem_filter.mp hy).2
    change M+1-x=M+1-y at e
    dsimp [M] at *
    omega
  have xy : Disjoint X Y := by
    apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨i,hi,e⟩ := mem_image.mp hx
    obtain ⟨j,hj,g⟩ := mem_image.mp hy
    have il := pos i (mem_filter.mp hi).1
    have jl := pos j (mem_filter.mp hj).1
    change M+i=z at e
    change M+1-j=z at g
    omega
  have pieces {z : ℕ} (h : z ∈ S) :
      ∃ i ∈ P, ∃ j ∈ P, ∃ e ≤ 1,z+j=M+i+e := by
    obtain ⟨i,hi,k,hk,e,he,eq⟩ := mem_sums.mp h
    obtain ⟨j,hj,hrev⟩ := mem_image.mp hk
    have jl := bnd j hj
    change M-j=k at hrev
    exact ⟨i,hi,j,hj,e,he,by omega⟩
  have free : Disjoint S (X ∪ Y) := by
    apply disjoint_left.mpr
    intro z hs bad
    obtain ⟨i,hi,j,hj,e,he,eq⟩ := pieces hs
    rcases mem_union.mp bad with x|y
    · obtain ⟨d,hd,ev⟩ := mem_image.mp x
      have v := sep j (mem_filter.mp hj).1 d (mem_filter.mp hd).1 i (mem_filter.mp hi).1
      change M+d=z at ev
      omega
    · obtain ⟨d,hd,ev⟩ := mem_image.mp y
      have v := sep i (mem_filter.mp hi).1 d (mem_filter.mp hd).1 j (mem_filter.mp hj).1
      have lim := (mem_filter.mp hd).2
      change M+1-d=z at ev
      dsimp [M] at *
      omega
  have sub : S ∪ (X ∪ Y) ⊆ Ico (a+1) (a+1+2*u) := by
    intro z hz
    rcases mem_union.mp hz with hs|rest
    · obtain ⟨i,hi,j,hj,e,he,eq⟩ := pieces hs
      have il := (mem_filter.mp hi).2.1; have jl := (mem_filter.mp hj).2.1
      have upper_i := (mem_filter.mp hi).2.2; have upper_j := (mem_filter.mp hj).2.2
      dsimp [M] at *
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    rcases mem_union.mp rest with h|h
    · obtain ⟨i,hi,eq⟩ := mem_image.mp h
      have il := pos i (mem_filter.mp hi).1
      have iu := (mem_filter.mp hi).2
      change M+i=z at eq
      dsimp [M] at eq
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · obtain ⟨i,hi,eq⟩ := mem_image.mp h
      have il := pos i (mem_filter.mp hi).1
      have iu := (mem_filter.mp hi).2
      change M+1-i=z at eq
      dsimp [M] at eq
      exact mem_Ico.mpr ⟨by omega,by omega⟩
  have card := card_le_card sub
  rw [card_union_of_disjoint free,card_union_of_disjoint xy,cx,cy,Nat.card_Ico] at card
  change S.card+2*R.card ≤ 2*u
  omega


theorem exact_cap {P : Finset ℕ} {D : ℕ} (ne : P.Nonempty) (bounded : Capped P D) :
    ∃ E : ℕ, 0<E ∧ E≤D ∧ Capped P E ∧ Reaches P E := by
  classical
  obtain ⟨z,hz⟩ := ne
  have sing : P.filter (fun x => z ≤ x ∧ x<z+1)={z} := by
    ext x
    simp only [mem_filter,mem_singleton]
    exact ⟨fun ⟨_,lo,hi⟩ => by omega,fun e => ⟨e ▸ hz,by omega,by omega⟩⟩
  have ct : count (tail P z) 1=1 := by rw [tail_count,sing,card_singleton]
  have bd := bounded z 1
  let heights := (range (D+1)).filter (Reaches P)
  have one : 1 ∈ heights := mem_filter.mpr ⟨mem_range.mpr (by omega),z,1,by omega⟩
  let E := heights.max' ⟨1,one⟩
  have top : E ∈ heights := max'_mem _ _
  have ge : 1 ≤ E := le_max' _ 1 one
  have limit := mem_range.mp (mem_filter.mp top).1
  refine ⟨E,ge,by omega,?_,(mem_filter.mp top).2⟩
  intro p n
  have ub := bounded p n
  let h := 2*count (tail P p) n-n
  by_contra! bad
  have rise : Reaches P h := ⟨p,n,by dsimp [h]; omega⟩
  have hl : h ≤ D := by dsimp [h]; omega
  have mem : h ∈ heights := mem_filter.mpr ⟨mem_range.mpr (by omega),rise⟩
  have contr : h ≤ E := le_max' _ h mem
  dsimp [h] at contr
  omega

/-- Any interval of length u captures at most half the positions left
after accounting for the low prefix, up to the global discrepancy D. -/
theorem window_difference_bound {T : Finset ℕ} {p u D : ℕ} (pos : ∀ x ∈ T,0 < x)
    (sep : ∀ i ∈ T,∀ j ∈ T,∀ l ∈ T,l+1 < i+j ∨ i+j+2 < l)
    (cap : Capped (T.filter (fun x => p ≤ x ∧ x<p+u)) D) :
    2*(T.filter (fun x => p ≤ x ∧ x<p+u)).card+count T u ≤ u+D := by
  let P := T.filter (fun x => p ≤ x ∧ x<p+u)
  by_cases ne : P.Nonempty
  · obtain ⟨E,hE,le,capE,point⟩ := exact_cap ne cap
    have bounded (x : ℕ) (hx : x ∈ P) : x ≤ u+p := by have e := (mem_filter.mp hx).2.2; omega
    have doub := discrete_sumset hE capE (cap_reverse bounded capE) point (reaches_reverse bounded hE point)
    unfold Bound at doub
    rw [reverse_card bounded] at doub
    have pack := interval_difference_packing (a:=p) (u:=u) pos sep
    rw [Nat.add_comm u p] at pack
    change (sums P (reverse P (p+u))).card+2*count T u ≤ 2*u at pack
    rw [Nat.add_comm p u] at pack
    change 2*P.card+count T u ≤ u+D
    omega
  · have nil : P=∅ := not_nonempty_iff_eq_empty.mp ne
    have sub : T.filter (· < u) ⊆ range u := fun _ hx => mem_range.mpr (mem_filter.mp hx).2
    have ct := card_le_card sub
    rw [card_range] at ct
    change 2*P.card+count T u ≤ u+D
    rw [nil,card_empty]
    change 2*0+(T.filter (· < u)).card ≤ u+D
    omega


end GreenFGY
open GreenFGY Finset

theorem OMA.solution : OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro T U D pos sep capped p q pq qU
  let P := T.filter (fun x => p≤x ∧ x<p+(q-p))
  have cap : Capped P D := by
    intro j n
    by_cases outside : U≤j
    · have nil : P.filter (fun x => j≤x ∧ x<j+n)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hit,lo,_⟩ := mem_filter.mp hx
        have up := (mem_filter.mp hit).2.2
        omega
      rw [tail_count,nil,card_empty]
      omega
    let k := min n (U-j)
    have inc : P.filter (fun x => j≤x ∧ x<j+n) ⊆ T.filter (fun x => j≤x ∧ x<j+k) := by
      intro x hx
      obtain ⟨hit,lo,hi⟩ := mem_filter.mp hx
      obtain ⟨xt,_,up⟩ := mem_filter.mp hit
      exact mem_filter.mpr ⟨xt,lo,by dsimp [k]; omega⟩
    have bd := capped j k (by dsimp [k]; omega)
    have h := card_le_card inc
    have kn : k≤n := min_le_left _ _
    rw [tail_count]
    omega
  have diff := window_difference_bound pos sep cap
  have split := count_split T p (q-p)
  rw [show p+(q-p)=q by omega,tail_count] at split
  change count T q=count T p+P.card at split
  change 2*P.card+count T (q-p) ≤ q-p+D at diff
  change 2*count T q+count T (q-p) ≤ q-p+D+2*count T p
  omega
