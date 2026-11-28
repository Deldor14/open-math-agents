import RothDefectDensity

open Finset Filter
open Erdos142DefectDensity Erdos142AllDefectContraction
namespace Erdos142DefectFrequency

/-- A mark records the existence of one exceptional maximum at this length. -/
def Marked (t : ℝ) (n : ℕ) : Prop :=
  ∃ h : ℕ, 0<h ∧ ((h-1:ℕ):ℝ)*rothNumberNat n ≤ t*n ∧
  ∃ A : Finset ℕ, A ⊆ range n ∧ A.card=rothNumberNat n ∧ Avoids A h

noncomputable def countGood (t : ℝ) (n : ℕ) : ℕ := by
  classical exact ((Ioc 0 n).filter (fun k => ¬ Marked t k)).card

private theorem two_copy (m : ℕ) : 2*rothNumberNat m ≤ rothNumberNat (3*m) := by
  classical
  obtain ⟨A,hA,size,free⟩ := rothNumberNat_spec m
  let B := A.image (fun a => 2*m+a)
  have fit {a : ℕ} (ha : a ∈ A) : a < m := mem_range.mp (hA ha)
  have unpack {a : ℕ} (h : a ∈ A ∪ B) : a ∈ A ∨ ∃ b ∈ A, 2*m+b=a := by
    rcases mem_union.mp h with ha|hb
    · exact Or.inl ha
    · exact Or.inr (mem_image.mp hb)
  have fr : ThreeAPFree (↑(A ∪ B) : Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro x hx y hy z hz eq
    rcases unpack hx with hx|⟨u,hu,rfl⟩ <;> rcases unpack hy with hy|⟨v,hv,rfl⟩ <;>
      rcases unpack hz with hz|⟨w,hw,rfl⟩
    all_goals first | exact threeAPFree_iff_eq_right.mp free hx hy hz eq | skip
    all_goals try have := fit hx
    all_goals try have := fit hy
    all_goals try have := fit hz
    all_goals try have := fit hu
    all_goals try have := fit hv
    all_goals try have := fit hw
    all_goals try have := threeAPFree_iff_eq_right.mp free hu hv hw
    all_goals omega
  apply fr.le_rothNumberNat
  · intro x hx
    rcases unpack hx with h|⟨u,hu,rfl⟩
    · have := fit h; omega
    · have := fit hu; omega
  · have dis : Disjoint A B := by
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨b,hb,eq⟩ := mem_image.mp hb
      have := fit ha; omega
    rw [card_union_of_disjoint dis]
    have bsize : B.card=A.card := card_image_of_injective _ (by intro a b h; dsimp at h; omega)
    omega

private theorem one_rank (n : ℕ) (h : 0<n) : 1 ≤ rothNumberNat n := by
  have fr : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  apply fr.le_rothNumberNat
  · intro a ha; simp only [mem_singleton] at ha; omega
  · simp

private theorem holes_length (a : ℕ) (xs : List ℕ) (ord : (a::xs).Pairwise (· < ·)) :
    holes a xs + xs.length + a = xs.getLastD a := by
  induction xs generalizing a with
  | nil => simp [holes]
  | cons b bs ih =>
    have ab := (List.pairwise_cons.mp ord).1 b (by simp)
    have old := ih b (List.pairwise_cons.mp ord).2
    have last : (b::bs).getLastD a=bs.getLastD b := by cases bs <;> rfl
    rw [last]; simp only [holes,List.length_cons]; omega

private theorem comp {t : ℝ} {a b : ℕ} (pa : 0<a) (ab : a≤b) (mb : Marked t b) :
    (a : ℝ)*(rothNumberNat b : ℝ)^2 ≤ (b : ℝ)*((rothNumberNat b : ℝ)+t)*rothNumberNat a := by
  obtain ⟨h,ph,lim,A,fit,sz,no⟩ := mb
  exact marked_comparison pa ab ph A fit no sz lim

theorem finite_count {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) {M b : ℕ}
    (pos : 0 < M) (mb : M < b) (bad : Marked t b) :
    let r : ℝ := rothNumberNat M
    let K : ℝ := M*(1-t)*r/(r+t)^2
    (K-1)*((rothNumberNat b : ℝ)-r) ≤ (countGood t b : ℝ)-countGood t M := by
  classical
  dsimp only
  let S := (Ioo M b).filter (Marked t)
  let pre := S.sort
  let xs := pre ++ [b]
  have read {x : ℕ} (h : x ∈ pre) : M<x ∧ x<b ∧ Marked t x := by
    have mem : x ∈ S := by simpa [pre] using h
    obtain ⟨hm,hb⟩ := mem_Ioo.mp (mem_filter.mp mem).1
    exact ⟨hm,hb,(mem_filter.mp mem).2⟩
  have marked {x : ℕ} (h : x ∈ xs) : M<x ∧ x≤b ∧ Marked t x := by
    rcases List.mem_append.mp h with hp|hp
    · have q := read hp; exact ⟨q.1,q.2.1.le,q.2.2⟩
    · simp only [List.mem_singleton] at hp; subst x; exact ⟨mb,le_rfl,bad⟩
  have ord : (M::xs).Pairwise (· < ·) := by
    apply List.pairwise_cons.mpr
    refine ⟨fun a ha => (marked ha).1,?_⟩
    apply List.pairwise_append.mpr
    exact ⟨S.sortedLT_sort.pairwise,by simp,by intro a ha x hx; exact (show a<x by
      simp only [List.mem_singleton] at hx; subst x; exact (read ha).2.1)⟩
  let r : ℝ := rothNumberNat M
  let K := (M:ℝ)*(1-t)*r/(r+t)^2
  have rpos : 0 < r := by dsimp [r]; exact_mod_cast (one_rank M pos)
  have chl := chain_bound rothNumberNat K M xs (by
    intro x hx y hy xy
    refine ⟨rothNumberNat.mono xy.le,?_⟩
    intro inc
    have mxy := List.mem_cons.mp hx
    have mx : M≤x := by rcases mxy with rfl|hx; exact le_rfl; exact (marked hx).1.le
    have u : 0 < (rothNumberNat x : ℝ) := by
      exact_mod_cast (one_rank x (by omega))
    have ru : r ≤ (rothNumberNat x : ℝ) := by dsimp [r]; exact_mod_cast rothNumberNat.mono mx
    have prev : (M : ℝ)*rothNumberNat x ≤ (x : ℝ)*(r+t) := by
      rcases List.mem_cons.mp hx with rfl|hx
      · dsimp [r]; nlinarith [mul_nonneg (Nat.cast_nonneg x (α:=ℝ)) ht.1]
      · have c := comp pos mx (marked hx).2.2
        change (M:ℝ)*(rothNumberNat x : ℝ)^2 ≤ (x:ℝ)*((rothNumberNat x:ℝ)+t)*r at c
        have rr := mul_nonneg (mul_nonneg (Nat.cast_nonneg x (α:=ℝ)) ht.1) (sub_nonneg.mpr ru)
        exact le_of_mul_le_mul_right (show (M:ℝ)*rothNumberNat x*(rothNumberNat x:ℝ) ≤ x*(r+t)*(rothNumberNat x:ℝ) by nlinarith only [c,rr]) u
    have di : (rothNumberNat x : ℝ)+1 ≤ rothNumberNat y := by exact_mod_cast inc
    exact gap_charge (Nat.cast_nonneg _) rpos ht ru (by linarith only [di])
      (Nat.cast_nonneg _) prev (comp (by omega) xy.le (marked hy).2.2)) ord
  have last : xs.getLastD M=b := by simp [xs]
  rw [last] at chl
  have count := holes_length M xs ord
  rw [last] at count
  have len : xs.length=S.card+1 := by simp [xs,pre]
  rw [len] at count
  let G := (Ioc M b).filter (fun k => ¬Marked t k)
  have all : (Ioc M b).card = S.card+1+G.card := by
    have ins : (Ioc M b).filter (Marked t) = insert b S := by
      ext k; simp only [mem_filter,mem_Ioc,mem_insert,S,mem_Ioo]
      constructor
      · rintro ⟨⟨hk,kb⟩,h⟩; rcases kb.eq_or_lt with eq|lt
        · exact Or.inl eq
        · exact Or.inr ⟨⟨hk,lt⟩,h⟩
      · rintro (rfl|⟨⟨hm,hb⟩,h⟩)
        · exact ⟨⟨mb,le_rfl⟩,bad⟩
        · exact ⟨⟨hm,hb.le⟩,h⟩
    have fresh : b ∉ S := by simp [S]
    have tot := card_filter_add_card_filter_not (s:=Ioc M b) (p:=Marked t)
    rw [ins,card_insert_of_notMem fresh] at tot
    exact tot.symm
  have split : countGood t b = countGood t M + G.card := by
    have join : Ioc 0 b = Ioc 0 M ∪ Ioc M b := by ext k; simp; omega
    unfold countGood
    rw [join,filter_union,card_union_of_disjoint]
    apply disjoint_left.mpr
    intro k h1 h2
    have := mem_Ioc.mp (mem_filter.mp h1).1
    have := mem_Ioc.mp (mem_filter.mp h2).1
    omega
  have same : holes M xs=G.card := by rw [Nat.card_Ioc] at all; omega
  rw [same] at chl
  dsimp [K,r] at chl
  exact chl.trans_eq (by exact_mod_cast (show (G.card:ℤ)=(countGood t b:ℤ)-(countGood t M:ℤ) by omega))

#print axioms finite_count
private theorem rank_pow (k : ℕ) : k+1 ≤ rothNumberNat (3^k) := by
  induction k with
  | zero => simpa using one_rank 1 (by decide)
  | succ k ih =>
    have cp := two_copy (3^k)
    rw [pow_succ, Nat.mul_comm (3^k) 3]; omega

private theorem next_good {t : ℝ} {n : ℕ} (pos : 0<n) (good : ¬Marked t n) :
    countGood t n = countGood t (n-1)+1 := by
  classical
  have ins : (Ioc 0 n).filter (fun k => ¬Marked t k) =
      insert n ((Ioc 0 (n-1)).filter (fun k => ¬Marked t k)) := by
    ext k; simp only [mem_filter,mem_Ioc,mem_insert]
    constructor
    · rintro ⟨⟨hk,kb⟩,h⟩; by_cases eq : k=n
      · exact Or.inl eq
      · exact Or.inr ⟨⟨hk,by omega⟩,h⟩
    · rintro (rfl|⟨⟨hk,kb⟩,h⟩)
      · exact ⟨⟨pos,le_rfl⟩,good⟩
      · exact ⟨⟨hk,by omega⟩,h⟩
  unfold countGood
  rw [ins,card_insert_of_notMem]
  intro h; have := (mem_Ioc.mp (mem_filter.mp h).1).2; omega

private theorem ratio_floor {r t e : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t ∧ t ≤ 1)
    (ep : 0 < e) (larger : 3 ≤ e*r) :
    (1-t-e)*(r+t)^2 ≤ (1-t)*r^2 := by
  have a : 0 ≤ (r+t)^2-r^2 := by
    nlinarith [mul_nonneg (show 0 ≤ r by linarith) ht.1, sq_nonneg t]
  have b : (r+t)^2-r^2 ≤ 3*r := by
    nlinarith [mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ 1-t by linarith [ht.2]),
      mul_nonneg ht.1 (show 0 ≤ 1-t by linarith [ht.2])]
  nlinarith [mul_nonneg ht.1 a,mul_nonneg ep.le a,
    mul_le_mul_of_nonneg_right larger (show 0 ≤ r by linarith)]

/-- For every slope below (1-t)/2 the good count stays above the
    corresponding line, up to one constant for all positive lengths. -/
theorem full_density {t s : ℝ} (ht : 0 ≤ t ∧ t < 1)
    (hs : 0 ≤ s ∧ s < (1-t)/2) :
    ∃ N : ℕ, ∀ n : ℕ, s*n-N ≤ countGood t n := by
  let e := (1-t-2*s)/4
  have ep : 0 < e := by dsimp [e]; linarith [hs.2]
  let c := 1-t-2*e
  have margin : 0 < c-2*s := by dsimp [c,e]; linarith [hs.2]
  obtain ⟨L,hL⟩ := exists_nat_gt (3/e)
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*s/(c-2*s))
  have small := rothNumberNat_isLittleO_id.bound (show 0 < e/4 by positivity)
  simp only [eventually_atTop,RCLike.norm_natCast] at small
  obtain ⟨n₀, hn₀⟩ := small
  obtain ⟨P,hP⟩ : ∃ P : ℕ, P=3^L := ⟨_,rfl⟩
  let N : ℕ := 3*(P+J+n₀+6)
  have pN : 0 < N := by simp only [N]; positivity
  refine ⟨N,lower_count (countGood t) (s:=s) (c:=c) ⟨hs.1,by linarith [hs.2,ht.1]⟩
    (by linarith only [margin]) N pN ?_ ?_⟩
  · have jn : J ≤ N/3 := by simp [N]; omega
    have cast : (J:ℝ) ≤ ((N/3:ℕ):ℝ) := by exact_mod_cast jn
    have jbound := (div_lt_iff₀ margin).mp hJ
    nlinarith [mul_nonneg margin.le (sub_nonneg.mpr cast)]
  · intro n hn
    by_cases bad : Marked t n
    swap
    · exact Or.inl (by rw [next_good (by omega) bad]; push_cast; rfl)
    right
    let M := n/3
    let r : ℝ := rothNumberNat M
    have lower : P ≤ M := by dsimp [M]; simp only [N] at hn; omega
    have lrank : (L:ℝ)+1 ≤ r := by
      dsimp [r]; exact_mod_cast (rank_pow L).trans (rothNumberNat.mono (hP ▸ lower))
    have rr : 1 ≤ r := by linarith [Nat.cast_nonneg L (α:=ℝ)]
    have hl := (div_lt_iff₀ ep).mp hL
    have three : 3 ≤ e*r := by nlinarith [mul_nonneg ep.le (sub_nonneg.mpr lrank)]
    have sm := hn₀ n (show n₀ ≤ n by simp only [N] at hn; omega)
    change (rothNumberNat n : ℝ) ≤ e/4*(n:ℝ) at sm
    have four : n ≤ 4*M := by dsimp [M]; simp only [N] at hn; omega
    have four' : (n:ℝ) ≤ 4*(M:ℝ) := by exact_mod_cast four
    have rank_small : (rothNumberNat n:ℝ) ≤ e*M := by
      nlinarith [mul_nonneg ep.le (sub_nonneg.mpr four')]
    have copies : 2*r ≤ (rothNumberNat n:ℝ) := by
      dsimp [r]; exact_mod_cast (two_copy M).trans (rothNumberNat.mono (by dsimp [M]; omega))
    have fin := finite_count ⟨ht.1,ht.2.le⟩ (M:=M) (by simp only [M,N] at *; omega)
      (show M<n by simp only [M,N] at *; omega) bad
    let K := (M:ℝ)*(1-t)*r/(r+t)^2
    change (K-1)*((rothNumberNat n:ℝ)-r) ≤ (countGood t n:ℝ)-countGood t M at fin
    have kp : 0 ≤ K := by dsimp [K]; exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith [ht.2])) (by linarith [rr])) (sq_nonneg _)
    have bot : 0 < (r+t)^2 := sq_pos_of_pos (by linarith [ht.1])
    have flo := ratio_floor rr ⟨ht.1,ht.2.le⟩ ep three
    have usefloor : (M:ℝ)*(1-t-e) ≤ K*r := by
      dsimp [K]; rw [div_mul_eq_mul_div,le_div_iff₀ bot]
      nlinarith only [mul_le_mul_of_nonneg_left flo (Nat.cast_nonneg M (α:=ℝ))]
    have kdiff := mul_nonneg kp (sub_nonneg.mpr copies)
    change (countGood t M:ℝ)+c*M ≤ countGood t n
    dsimp [c]; nlinarith

/-- Unmarked lengths simultaneously realize the actual prescribed defects;
    all three input sites in each witness are distinct. -/
theorem realizes {t : ℝ} {n : ℕ} (unmarked : ¬Marked t n) (A : Finset ℕ)
    (fit : A ⊆ range n) (free : ThreeAPFree (↑A : Set ℕ)) (opt : A.card=rothNumberNat n)
    {h : ℕ} (pos : 0<h) (lim : ((h-1:ℕ):ℝ)*rothNumberNat n ≤ t*n) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      |(a:ℤ)+c-2*b|=(h:ℤ) := by
  by_contra! no
  apply unmarked ⟨h,pos,lim,A,fit,opt,?_⟩
  intro a ha b hb c hc ab bc ac
  dsimp only
  have ht' : 0 ≤ (h:ℤ) := Int.natCast_nonneg _
  have neq := no a ha b hb c hc ab bc ac
  refine ⟨?_,?_,?_⟩
  · intro eq
    exact ac (threeAPFree_iff_eq_right.mp free ha hb hc (by omega))
  · intro eq; exact neq (by rw [eq,abs_of_nonneg ht'])
  · intro eq; exact neq (by rw [eq,abs_neg,abs_of_nonneg ht'])

#print axioms full_density
#print axioms realizes

def AllDefects (n H : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ range n → ThreeAPFree (↑A : Set ℕ) → A.card=rothNumberNat n →
  ∀ h : ℕ, 0<h → h≤H → ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ |(a:ℤ)+c-2*b|=(h:ℤ)

noncomputable def countAll (H : ℕ → ℕ) (N : ℕ) : ℕ := by
  classical exact ((Ioc 0 N).filter (fun n => AllDefects n (H n))).card

/-- Exact half-density formulation with a sub-mean-spacing cutoff. The
    assumption is the eventual epsilon bound for (H(n)-1)*R(n)/n. -/
theorem half_density (H : ℕ → ℕ)
    (small : ∀ t : ℝ, 0<t → ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      ((H n-1:ℕ):ℝ)*rothNumberNat n ≤ t*n)
    {s : ℝ} (hs : 0 ≤ s ∧ s < 1/2) :
    ∃ C : ℕ, ∀ N : ℕ, s*N-C ≤ countAll H N := by
  classical
  let t := (1-2*s)/2
  have tp : 0<t := by dsimp [t]; linarith [hs.2]
  obtain ⟨B,allowed⟩ := small t tp
  obtain ⟨C,base⟩ := full_density (t:=t) (s:=s)
    ⟨tp.le,by dsimp [t]; linarith [hs.1]⟩ ⟨hs.1,by dsimp [t]; linarith [hs.2]⟩
  refine ⟨C+B,?_⟩
  intro N
  let S := (Ioc 0 N).filter (fun n => ¬Marked t n)
  let T := (Ioc 0 N).filter (fun n => AllDefects n (H n))
  have inc : S ⊆ Ioc 0 B ∪ T := by
    intro n hn
    obtain ⟨rng,unmarked⟩ := mem_filter.mp hn
    by_cases early : n<B
    · exact mem_union_left _ (mem_Ioc.mpr ⟨(mem_Ioc.mp rng).1,early.le⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨rng,?_⟩
    intro A fit free opt h hp hb
    have smaller : ((h-1:ℕ):ℝ) ≤ ((H n-1:ℕ):ℝ) := by exact_mod_cast (show h-1 ≤ H n-1 by omega)
    exact realizes unmarked A fit free opt hp
      ((mul_le_mul_of_nonneg_right smaller (Nat.cast_nonneg _)).trans (allowed n (by omega)))
  have count := (card_le_card inc).trans (card_union_le _ _)
  rw [Nat.card_Ioc,Nat.sub_zero] at count
  change countGood t N ≤ B + countAll H N at count
  have realcount : (countGood t N:ℝ) ≤ B+(countAll H N:ℝ) := by exact_mod_cast count
  push_cast; linarith [base N]

#print axioms half_density

end Erdos142DefectFrequency
