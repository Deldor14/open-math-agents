import RothContactFlatWindows

open Finset Erdos142ContactCount
namespace Erdos142RecordPhase
noncomputable section

def coord (n : ℕ) : ℝ := n/height n
def boundaries (a x : ℝ) : ℤ := ⌊x⌋ + ⌊x-a⌋
def tent (a x : ℝ) : ℝ := min (Int.fract x) a - a*Int.fract x
def signal (a x : ℝ) : ℝ := (if Int.fract x < a then 1 else 0)-a
def potential (a : ℝ) (n : ℕ) : ℝ := height n*tent a (coord n)
noncomputable def sample (a : ℝ) (n : ℕ) : ℝ := by
  classical exact if Contact n then 0 else signal a (coord n)

private theorem rank_pos {n : ℕ} (hn : 0 < n) : (0:ℝ) < rothNumberNat n := by
  have f : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have h : 0 < rothNumberNat n := f.le_rothNumberNat {0} (by intro i hi; simp at hi; omega) (by simp)
  exact_mod_cast h

private theorem density (n : ℕ) : (n:ℝ)/rothNumberNat n ≤ height n := by
  cases n with
  | zero => simp [height]
  | succ n => exact le_max_right _ _

private theorem height_pos {n : ℕ} (hn : 0 < n) : 0 < height n :=
  (div_pos (by exact_mod_cast hn) (rank_pos hn)).trans_le (density n)

private theorem coord_hit {n : ℕ} (h : Contact n) : coord n=rothNumberNat n := by
  unfold coord
  rw [h.2]; field_simp [show (n:ℝ)≠0 by exact_mod_cast h.1.ne', (rank_pos h.1).ne']

private theorem height_same {n : ℕ} (h : ¬Contact (n+1)) : height (n+1)=height n := by
  rw [height,max_eq_left]
  by_contra! jump
  exact h ⟨by omega,max_eq_right jump.le⟩

/-- The rescaled length moves forward by at most one old inverse height. -/
theorem step {n : ℕ} (hn : 0 < n) :
    0 ≤ coord (n+1)-coord n ∧ (coord (n+1)-coord n)*height n ≤ 1 := by
  have p := height_pos hn
  have np := height_pos (show 0 < n+1 by omega)
  have increase : height n ≤ height (n+1) := le_max_left _ _
  have top : coord (n+1) ≤ ((n:ℝ)+1)/height n := by
    unfold coord; push_cast
    exact div_le_div_of_nonneg_left (by positivity) p increase
  have low : coord n ≤ coord (n+1) := by
    by_cases h : Contact (n+1)
    · rw [coord_hit h]
      have le := (div_le_iff₀ (rank_pos hn)).mp (density n)
      have mon : (rothNumberNat n:ℝ) ≤ rothNumberNat (n+1) := by exact_mod_cast rothNumberNat.mono (Nat.le_succ n)
      exact ((div_le_iff₀ p).mpr (by linarith only [le])).trans mon
    · unfold coord; rw [height_same h]; push_cast
      exact div_le_div_of_nonneg_right (by linarith) p.le
  refine ⟨sub_nonneg.mpr low,?_⟩
  have eq : coord n*height n=n := div_mul_cancel₀ _ p.ne'
  nlinarith only [(le_div_iff₀ p).mp top,eq]

private theorem tent_bounds {a x : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) :
    0 ≤ tent a x ∧ tent a x ≤ Int.fract x ∧ tent a x ≤ 1-Int.fract x := by
  let t := Int.fract x
  have t0 : 0 ≤ t := Int.fract_nonneg _
  have t1 : t ≤ 1 := (Int.fract_lt_one _).le
  change 0 ≤ min t a-a*t ∧ min t a-a*t ≤ t ∧ min t a-a*t ≤ 1-t
  have prod := mul_nonneg ha.1 t0
  have a1 := mul_nonneg (sub_nonneg.mpr ha.2) t0
  have a2 := mul_nonneg ha.1 (sub_nonneg.mpr t1)
  have both := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr t1)
  constructor
  · exact sub_nonneg.mpr (le_min (by linarith only [a1]) (by linarith only [a2]))
  exact ⟨by linarith only [min_le_left t a,prod],by linarith only [min_le_right t a,both]⟩

private theorem tent_lip {a x y : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (xy : x ≤ y) :
    |tent a y-tent a x| ≤ y-x := by
  have fm := Int.floor_mono xy
  have fx := Int.floor_add_fract x
  have fy := Int.floor_add_fract y
  by_cases same : ⌊x⌋=⌊y⌋
  · rw [same] at fx
    have dt : Int.fract y-Int.fract x=y-x := by linarith only [fx,fy]
    have ord : Int.fract x ≤ Int.fract y := by linarith only [dt,xy]
    have diff : min (Int.fract y) a-min (Int.fract x) a ≤ y-x := by
      by_cases end_ : Int.fract y ≤ a
      · rw [min_eq_left end_,min_eq_left (ord.trans end_),dt]
      · rw [min_eq_right (not_le.mp end_).le]
        rcases le_total (Int.fract x) a with l|l
        · rw [min_eq_left l]; linarith only [dt,not_le.mp end_]
        · rw [min_eq_right l]; linarith only [xy]
    have mn := min_le_min_right a ord
    have d0 := mul_nonneg ha.1 (sub_nonneg.mpr ord)
    have d1 := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ord)
    unfold tent; apply abs_le.mpr
    constructor <;> nlinarith only [dt,diff,mn,d0,d1]
  · have ints : (⌊x⌋:ℝ)+1 ≤ (⌊y⌋:ℝ) := by exact_mod_cast (show ⌊x⌋+1 ≤ ⌊y⌋ by omega)
    obtain ⟨x0,_,x1⟩ := tent_bounds (x:=x) ha
    obtain ⟨y0,y1,_⟩ := tent_bounds (x:=y) ha
    apply abs_le.mpr
    constructor <;> linarith only [ints,fx,fy,x0,x1,y0,y1,Int.fract_nonneg y,(Int.fract_lt_one x).le]

private theorem bound_mono {a x y : ℝ} (xy : x ≤ y) : boundaries a x ≤ boundaries a y :=
  add_le_add (Int.floor_mono xy) (Int.floor_mono (sub_le_sub_right xy a))

private theorem no_crossing {a x y : ℝ} (xy : x ≤ y)
    (same : boundaries a x=boundaries a y) :
    tent a y-tent a x=signal a y*(y-x) := by
  have f1 := Int.floor_mono xy
  have f2 := Int.floor_mono (sub_le_sub_right xy a)
  unfold boundaries at same
  have fx : ⌊x⌋=⌊y⌋ := by omega
  have fa : ⌊x-a⌋=⌊y-a⌋ := by omega
  have dx := Int.floor_add_fract x
  rw [fx] at dx
  have dy := Int.floor_add_fract y
  have ord : Int.fract x ≤ Int.fract y := by linarith only [dx,dy,xy]
  by_cases side : Int.fract y < a
  · have low := ord.trans_lt side
    simp only [tent,signal,if_pos side,min_eq_left side.le,min_eq_left low.le]
    nlinarith only [dx,dy,congrArg (fun z : ℝ => a*z) dx,congrArg (fun z : ℝ => a*z) dy]
  · have yy : (⌊y⌋:ℝ) ≤ y-a := by linarith only [dy,not_lt.mp side]
    have bound : ⌊y⌋ ≤ ⌊y-a⌋ := Int.le_floor.mpr yy
    rw [←fa] at bound
    have xx := Int.le_floor.mp bound
    have start : a ≤ Int.fract x := by linarith only [xx,dx]
    simp only [tent,signal,if_neg side,min_eq_right (not_lt.mp side),min_eq_right start]
    nlinarith only [dx,dy,congrArg (fun z : ℝ => a*z) dx,congrArg (fun z : ℝ => a*z) dy]

/-- On each step the signed sampling error telescopes, except when the
coordinate crosses an integer or an integer translated by the cutoff. -/
theorem step_discrepancy {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) {n : ℕ} (hn : 0 < n) :
    |sample a (n+1)-(potential a (n+1)-potential a n)| ≤
      2*((boundaries a (coord (n+1)):ℝ)-(boundaries a (coord n):ℝ)) := by
  classical
  let x := coord n
  let y := coord (n+1)
  have up := height_pos hn
  have ⟨inc,mesh⟩ := step hn
  change 0 ≤ y-x at inc
  change (y-x)*height n ≤ 1 at mesh
  have xy := sub_nonneg.mp inc
  have align : potential a (n+1)-potential a n=height n*(tent a y-tent a x) := by
    by_cases hit : Contact (n+1)
    · have zero : tent a y=0 := by dsimp [y,tent]; rw [coord_hit hit,Int.fract_natCast]; simp [min_eq_left ha.1]
      change height (n+1)*tent a y-height n*tent a x=_
      rw [zero]; ring
    · unfold potential; rw [height_same hit]; dsimp [x,y]; ring
  have size : |potential a (n+1)-potential a n| ≤ 1 := by
    rw [align,abs_mul,abs_of_pos up]
    nlinarith only [mul_le_mul_of_nonneg_left (tent_lip ha xy) up.le,mesh]
  by_cases same : boundaries a x=boundaries a y
  · have exactStep : sample a (n+1)=potential a (n+1)-potential a n := by
      rw [align,no_crossing xy same]
      by_cases hit : Contact (n+1)
      · have integer : y=(rothNumberNat (n+1):ℝ) := coord_hit hit
        have floorEq : ⌊x⌋=⌊y⌋ := by
          have p := Int.floor_mono xy
          have q := Int.floor_mono (sub_le_sub_right xy a)
          unfold boundaries at same; omega
        have eql : x=y := by
          have f := Int.floor_le x
          rw [floorEq,integer,Int.floor_natCast] at f
          push_cast at f
          linarith only [f,integer,xy]
        simp [sample,hit,eql]
      · have full : (y-x)*height n=1 := by
          dsimp [x,y,coord]; rw [height_same hit]; push_cast
          field_simp [up.ne']; ring
        simp only [sample,if_neg hit]; change signal a y=_
        nlinarith only [congrArg (fun z : ℝ => z*signal a y) full]
    change _ ≤ 2*((boundaries a y:ℝ)-(boundaries a x:ℝ))
    rw [exactStep,same]; simp
  · have jump : (boundaries a x:ℝ)+1 ≤ (boundaries a y:ℝ) := by
      exact_mod_cast (show boundaries a x+1 ≤ boundaries a y by have := bound_mono (a:=a) xy; omega)
    have sig : |sample a (n+1)| ≤ 1 := by
      by_cases hit : Contact (n+1)
      · simp [sample,hit]
      · simp only [sample,if_neg hit,signal]
        split <;> apply abs_le.mpr <;> constructor <;> linarith only [ha.1,ha.2]
    have bound := abs_sub (sample a (n+1)) (potential a (n+1)-potential a n)
    change _ ≤ 2*((boundaries a y:ℝ)-(boundaries a x:ℝ))
    linarith only [bound,sig,size,jump]

theorem window {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) {M B : ℕ} (hm : 0 < M) (mb : M ≤ B) :
    |(∑ n ∈ Ioc M B, sample a n) - (potential a B-potential a M)| ≤
      2*((boundaries a (coord B):ℝ)-(boundaries a (coord M):ℝ)) := by
  classical
  induction B,mb using Nat.le_induction with
  | base => simp
  | succ b le ih =>
    have setEq : Ioc M (b+1)=insert (b+1) (Ioc M b) := by ext x; simp; omega
    rw [setEq,sum_insert (by simp)]
    have step' := step_discrepancy ha (hm.trans_le le)
    have id : sample a (b+1)+(∑ n ∈ Ioc M b, sample a n)-(potential a (b+1)-potential a M) =
        (sample a (b+1)-(potential a (b+1)-potential a b))+
        ((∑ n ∈ Ioc M b, sample a n)-(potential a b-potential a M)) := by ring
    rw [id]
    linarith only [abs_add_le (sample a (b+1)-(potential a (b+1)-potential a b))
      ((∑ n ∈ Ioc M b, sample a n)-(potential a b-potential a M)),ih,step']


noncomputable def nonrecords (M B : ℕ) : ℕ := by
  classical exact ((Ioc M B).filter (fun n => ¬Contact n)).card

private theorem mono_coord {M B : ℕ} (hm : 0 < M) (mb : M ≤ B) : coord M ≤ coord B := by
  induction B,mb using Nat.le_induction with
  | base => exact le_rfl
  | succ b le ih => exact ih.trans (sub_nonneg.mp (step (hm.trans_le le)).1)

/-- Coordinate growth measures nonrecords. A record can contribute a positive
increment only when the integer floor increases. -/
theorem coordinate_count {M B : ℕ} (hm : 0 < M) (mb : M ≤ B) :
    (height M-1)*(coord B-coord M) ≤ nonrecords M B+1 := by
  classical
  have mon : Monotone height := monotone_nat_of_le_succ (fun _ => le_max_left _ _)
  have pay : height M*(coord B-coord M) ≤ (nonrecords M B:ℝ)+⌊coord B⌋-(⌊coord M⌋:ℝ) := by
    induction B,mb using Nat.le_induction with
    | base => simp [nonrecords]
    | succ b le ih =>
      have ⟨inc,mesh⟩ := step (hm.trans_le le)
      have cap : height M*(coord (b+1)-coord b) ≤ 1 := by
        nlinarith only [mesh,mul_le_mul_of_nonneg_right (mon le) inc]
      have fl := Int.floor_mono (sub_nonneg.mp inc)
      have fl' : (⌊coord b⌋:ℝ) ≤ (⌊coord (b+1)⌋:ℝ) := by exact_mod_cast fl
      have setEq : Ioc M (b+1)=insert (b+1) (Ioc M b) := by ext x; simp; omega
      by_cases hit : Contact (b+1)
      · have count : nonrecords M (b+1)=nonrecords M b := by simp [nonrecords,setEq,filter_insert,hit]
        rw [count]
        by_cases same : ⌊coord b⌋=⌊coord (b+1)⌋
        · have lo := Int.floor_le (coord b)
          rw [same,coord_hit hit,Int.floor_natCast] at lo
          push_cast at lo
          have eq : coord (b+1)=coord b := (coord_hit hit ▸ lo).antisymm (sub_nonneg.mp inc)
          rwa [eq]
        · have jump : (⌊coord b⌋:ℝ)+1 ≤ (⌊coord (b+1)⌋:ℝ) := by exact_mod_cast (show ⌊coord b⌋+1 ≤ ⌊coord (b+1)⌋ by omega)
          nlinarith only [ih,cap,jump]
      · have count : nonrecords M (b+1)=nonrecords M b+1 := by simp [nonrecords,setEq,filter_insert,hit]
        rw [count]; push_cast
        nlinarith only [ih,cap,fl']
  have end_ := Int.floor_le (coord B)
  have start := Int.lt_floor_add_one (coord M)
  nlinarith only [pay,end_,start]

/-- At a strict nonrecord, the fractional phase by itself certifies all
allowances below the distance to the next integer. -/
theorem phase_forces {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) (miss : ¬Contact n)
    (low : Int.fract (coord n) < 1-a) : ¬Erdos142DyadicContactGaps.Near a n := by
  let r : ℝ := rothNumberNat n
  let u := height n
  let v := coord n
  have hp : 0 < u := height_pos hn
  have eq : v*u=n := div_mul_cancel₀ _ hp.ne'
  have rank := rank_pos hn
  have lt : v < r := by
    apply (div_lt_iff₀ hp).mpr
    have rhs : (n:ℝ)/rothNumberNat n < height n := lt_of_le_of_ne (density n)
      (fun he => miss ⟨hn,he.symm⟩)
    have h := (div_lt_iff₀ rank).mp rhs
    change (n:ℝ) < r*u
    linarith only [h]
  have cut : ⌊v⌋ < (rothNumberNat n:ℤ) := Int.floor_lt.mpr (by exact_mod_cast lt : v < ((rothNumberNat n:ℤ):ℝ))
  have gap : (⌊v⌋:ℝ)+1 ≤ r := by dsimp [r]; exact_mod_cast (show ⌊v⌋+1 ≤ (rothNumberNat n:ℤ) by omega)
  change Int.fract v < 1-a at low
  have strict : a < r-v := by linarith only [gap,Int.floor_add_fract v,low]
  intro near
  have comp := (Erdos142ContactFlatWindows.near_iff ha hn).mp near
  change (u*r-n)*r ≤ a*n at comp
  have vp : 0 < v := div_pos (by exact_mod_cast hn) hp
  have main := (mul_lt_mul_of_pos_right strict (mul_pos vp hp)).trans_le
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lt.le hp.le) (sub_nonneg.mpr lt.le))
  rw [←eq] at comp
  nlinarith only [comp,main]

/-- Count defect certificates directly from the fraction of a phase cycle
traversed by the strict nonrecords of the window. -/
theorem defect_lower {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) {M B : ℕ} (hm : 0 < M) (mb : M ≤ B) :
    (1-a)*(nonrecords M B:ℝ)+potential (1-a) B-potential (1-a) M -
      2*((boundaries (1-a) (coord B):ℝ)-(boundaries (1-a) (coord M):ℝ))
      ≤ Erdos142DyadicContactGaps.certified a M B := by
  classical
  let c := 1-a
  let S := (Ioc M B).filter (fun n => ¬Contact n)
  let A := S.filter (fun n => Int.fract (coord n) < c)
  have sub : A ⊆ (Ioc M B).filter (fun n => ¬Erdos142DyadicContactGaps.Near a n) := by
    intro n hn
    obtain ⟨sn,lo⟩ := mem_filter.mp hn
    obtain ⟨win,miss⟩ := mem_filter.mp sn
    exact mem_filter.mpr ⟨win,phase_forces ha.1 (hm.trans (mem_Ioc.mp win).1) miss lo⟩
  have cnt : A.card ≤ Erdos142DyadicContactGaps.certified a M B := card_le_card sub
  have rewrite_sample : (∑ n ∈ Ioc M B, sample c n) = (A.card:ℝ)-c*(nonrecords M B:ℝ) := by
    have split : (∑ n ∈ Ioc M B, sample c n)=∑ n ∈ S, signal c (coord n) := by
      dsimp [S]; rw [sum_filter]; unfold sample; apply sum_congr rfl
      intro i _; by_cases h : Contact i <;> simp [h]
    rw [split]; unfold signal
    rw [sum_sub_distrib]
    change (∑ n ∈ S, (if Int.fract (coord n) < c then (1:ℝ) else 0))-(∑ _n ∈ S, c) = (A.card:ℝ)-c*S.card
    simp [A,mul_comm]
  have disc := window (a:=c) (by dsimp [c]; constructor <;> linarith only [ha.1,ha.2]) hm mb
  rw [rewrite_sample] at disc
  have count : (A.card:ℝ) ≤ Erdos142DyadicContactGaps.certified a M B := by exact_mod_cast cnt
  change c*_+potential c B-potential c M-2*((boundaries c (coord B):ℝ)-(boundaries c (coord M):ℝ)) ≤ _
  linarith only [(abs_le.mp disc).1,count]


private theorem tent_peak {c x : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) : tent c x ≤ c*(1-c) := by
  by_cases low : Int.fract x ≤ c
  · rw [tent,min_eq_left low]
    nlinarith only [mul_le_mul_of_nonneg_right low (sub_nonneg.mpr hc.2)]
  · rw [tent,min_eq_right (not_le.mp low).le]
    nlinarith only [mul_le_mul_of_nonneg_left (not_le.mp low).le hc.1]

private theorem boundary_upper (c x y : ℝ) :
    (boundaries c y:ℝ)-(boundaries c x:ℝ) ≤ 2*(y-x)+2 := by
  unfold boundaries; push_cast
  linarith only [Int.floor_le y,Int.floor_le (y-c),Int.lt_floor_add_one x,Int.lt_floor_add_one (x-c)]

/-- An arithmetic bit computed from the running record estimates the number
of nonrecords. The error is sublinear on prefixes of the actual Roth number. -/
noncomputable def upper_half (M B : ℕ) : ℕ :=
  ((Ioc M B).filter (fun n => (1:ℝ)/2 ≤ Int.fract (coord n))).card

theorem half_count {M B : ℕ} (hm : 0 < M) (mb : M ≤ B) :
    |2*(upper_half M B:ℝ)-(nonrecords M B:ℝ)| ≤
      height B/2+8*(coord B-coord M)+8 := by
  classical
  have ha : 0 ≤ (1:ℝ)/2 ∧ (1:ℝ)/2 ≤ 1 := by norm_num
  have sig (n : ℕ) (_win : n ∈ Ioc M B) :
      sample (1/2) n = (if ¬Contact n then (1:ℝ) else 0)/2 -
        (if 1/2 ≤ Int.fract (coord n) then 1 else 0) := by
    by_cases hit : Contact n
    · simp [sample,hit,coord_hit hit]
    · by_cases lo : Int.fract (coord n) < 1/2
      · simp only [sample,if_neg hit,signal,if_pos lo,if_neg (not_le.mpr lo),if_pos hit]; norm_num
      · simp only [sample,if_neg hit,signal,if_neg lo,if_pos (not_lt.mp lo),if_pos hit]; norm_num
  have sumEq : (∑ n ∈ Ioc M B, sample (1/2) n) =
      (nonrecords M B:ℝ)/2-upper_half M B := by
    rw [sum_congr rfl sig,sum_sub_distrib,←sum_div]
    simp only [nonrecords,upper_half,Finset.sum_boole]
  have disc := window ha hm mb
  rw [sumEq] at disc
  have peak (n : ℕ) (hn : 0 < n) : 0 ≤ potential (1/2) n ∧ potential (1/2) n ≤ height n/4 := by
    have low := (tent_bounds (x:=coord n) ha).1
    have high := tent_peak (x:=coord n) ha
    unfold potential
    exact ⟨mul_nonneg (height_pos hn).le low,by nlinarith only [mul_le_mul_of_nonneg_left high (height_pos hn).le]⟩
  have height_order : Monotone height := monotone_nat_of_le_succ (fun _ => le_max_left _ _)
  have pay := boundary_upper (1/2) (coord M) (coord B)
  obtain ⟨m0,m1⟩ := peak M hm
  obtain ⟨b0,b1⟩ := peak B (hm.trans_le mb)
  obtain ⟨left,right⟩ := abs_le.mp disc
  apply abs_le.mpr
  constructor <;> linarith only [left,right,pay,m0,m1,b0,b1,height_order mb]

/-- At a starting record the initial phase cost vanishes, even if the right
endpoint is not a record. The error depends on the number of nonrecords. -/
theorem record_start {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) {M B : ℕ} (hit : Contact M)
    (mb : M ≤ B) (large : 1 < height M) :
    (1-a)*(nonrecords M B:ℝ)-4*((nonrecords M B:ℝ)+1)/(height M-1)-4 ≤
      Erdos142DyadicContactGaps.certified a M B := by
  let c := 1-a
  have hc : 0 ≤ c ∧ c ≤ 1 := by dsimp [c]; constructor <;> linarith only [ha.1,ha.2]
  have start : potential c M=0 := by simp [potential,tent,coord_hit hit,min_eq_left hc.1]
  have finish : 0 ≤ potential c B := mul_nonneg (height_pos (hit.1.trans_le mb)).le (tent_bounds hc).1
  have count := defect_lower ha hit.1 mb
  change c*_+potential c B-potential c M-2*((boundaries c (coord B):ℝ)-(boundaries c (coord M):ℝ)) ≤ _ at count
  rw [start] at count
  have len : coord B-coord M ≤ ((nonrecords M B:ℝ)+1)/(height M-1) :=
    (le_div_iff₀ (sub_pos.mpr large)).mpr (by linarith only [coordinate_count hit.1 mb])
  change c*_ - _ -4 ≤ _
  rw [mul_div_assoc]
  linarith only [count,finish,len,boundary_upper c (coord M) (coord B)]

#print axioms half_count
#print axioms record_start
#print axioms coordinate_count
#print axioms phase_forces
#print axioms defect_lower
#print axioms step
#print axioms step_discrepancy
#print axioms window
end
end Erdos142RecordPhase
