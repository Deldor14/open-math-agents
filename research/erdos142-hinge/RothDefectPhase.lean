import RothRecordPhase
open Finset Erdos142ContactCount Erdos142RecordPhase
namespace Erdos142DefectPhase
noncomputable section

/-- Displacement in rank units and the correction from rank units to the
relative midpoint-defect threshold. -/
def offset (n : ℕ) : ℝ := ((rothNumberNat n:ℝ)-coord n)^2/coord n
def relative (n : ℕ) : ℝ := ((rothNumberNat n:ℝ)-coord n)/coord n
def threshold (n : ℕ) : ℝ := (height n*rothNumberNat n-n)*rothNumberNat n/n

private theorem coord_pos {n : ℕ} (hn : 0 < n) : 0 < coord n :=
  div_pos (by exact_mod_cast hn) (height_pos hn)

theorem identity {n : ℕ} (hn : 0 < n) :
    threshold n=rothNumberNat n-coord n+offset n := by
  let v := coord n
  let r : ℝ := rothNumberNat n
  have vp : 0 < v := coord_pos hn
  have up := height_pos hn
  have id : v*height n=n := div_mul_cancel₀ _ up.ne'
  change (height n*r-n)*r/n=r-v+(r-v)^2/v
  rw [←id]; field_simp [vp.ne',up.ne']; ring

private theorem relative_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ relative n := by
  have p := height_pos hn
  have rpos : 0 < (rothNumberNat n:ℝ) := by
    have f : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
    have h : 0 < rothNumberNat n := f.le_rothNumberNat {0} (by intro i hi; simp at hi; omega) (by simp)
    exact_mod_cast h
  have lower : (n:ℝ)/rothNumberNat n ≤ height n := by
    cases n with
    | zero => omega
    | succ i => exact le_max_right _ _
  have bound : coord n ≤ rothNumberNat n :=
    (div_le_iff₀ p).mpr (by linarith only [(div_le_iff₀ rpos).mp lower])
  exact div_nonneg (sub_nonneg.mpr bound) (coord_pos hn).le

/-- A relative density discrepancy bounded by E controls the total change of
the correction, even at rank jumps and across zeros. -/
theorem offset_step {n : ℕ} (hn : 0 < n) {E : ℝ} (a : relative n ≤ E)
    (b : relative (n+1) ≤ E) :
    |offset (n+1)-offset n| ≤ 2*E*((rothNumberNat (n+1):ℝ)-rothNumberNat n)+
      (2*E+E^2)*(coord (n+1)-coord n) := by
  let v := coord n
  let w := coord (n+1)
  let r : ℝ := rothNumberNat n
  let s : ℝ := rothNumberNat (n+1)
  let p := relative n
  let q := relative (n+1)
  have vp : 0 < v := coord_pos hn
  have wp : 0 < w := coord_pos (by omega)
  have vw : v ≤ w := sub_nonneg.mp (step hn).1
  have rs : r ≤ s := by dsimp [r,s]; exact_mod_cast rothNumberNat.mono (Nat.le_succ n)
  have pp : 0 ≤ p := relative_nonneg hn
  have qq : 0 ≤ q := relative_nonneg (by omega)
  change p ≤ E at a
  change q ≤ E at b
  have eq : offset (n+1)-offset n=(p+q)*(s-r)-(p+q+p*q)*(w-v) := by
    change (s-w)^2/w-(r-v)^2/v =
      ((r-v)/v+(s-w)/w)*(s-r)-((r-v)/v+(s-w)/w+((r-v)/v)*((s-w)/w))*(w-v)
    field_simp [vp.ne',wp.ne']; ring
  have e0 := pp.trans a
  have low : 0 ≤ p+q := add_nonneg pp qq
  have prod := mul_le_mul a b qq e0
  have big : p+q+p*q ≤ 2*E+E^2 := by nlinarith only [a,b,prod]
  have big0 := add_nonneg low (mul_nonneg pp qq)
  have max₁ := mul_le_mul_of_nonneg_right (show p+q ≤ 2*E by linarith only [a,b]) (sub_nonneg.mpr rs)
  have max₂ := mul_le_mul_of_nonneg_right big (sub_nonneg.mpr vw)
  rw [eq]
  change |(p+q)*(s-r)-(p+q+p*q)*(w-v)| ≤ 2*E*(s-r)+(2*E+E^2)*(w-v)
  apply abs_le.mpr
  constructor <;> linarith only [max₁,max₂,mul_nonneg low (sub_nonneg.mpr rs),mul_nonneg big0 (sub_nonneg.mpr vw)]

/-- Q(v,b) is the periodic primitive integrated over a path of length v
with translated endpoint b. These conditions suffice for the finite bound. -/
structure Primitive (f : ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (L : ℝ) : Prop where
  nonnegative : 0 ≤ L
  periodic : ∀ (x : ℝ) (r : ℕ), f (x+r)=f x
  integer : ∀ (r : ℕ) (b : ℝ), Q r b=0
  length_lip : ∀ (x y b : ℝ), x ≤ y → |Q y b-Q x b| ≤ y-x
  shift_lip : ∀ (x b c : ℝ), |Q x c-Q x b| ≤ 2*|c-b|
  local_error : ∀ (x y b : ℝ), x ≤ y →
    |(y-x)*f (b-y)-(Q y b-Q x b)| ≤ L*(y-x)^2

def wave (Q : ℝ → ℝ → ℝ) (n : ℕ) : ℝ := height n*Q (coord n) (offset n)
noncomputable def test (f : ℝ → ℝ) (n : ℕ) : ℝ := by
  classical exact if Contact n then 0 else f (threshold n)

private theorem local_bound {f Q L} (kernel : Primitive f Q L) {n : ℕ} (hn : 0 < n) :
    |test f (n+1)-(wave Q (n+1)-wave Q n)| ≤
      L/height n+((⌊coord (n+1)⌋:ℝ)-(⌊coord n⌋:ℝ))+
      2*height n*|offset (n+1)-offset n| := by
  classical
  let x := coord n
  let y := coord (n+1)
  let b := offset n
  let c := offset (n+1)
  let u := height n
  have up : 0 < u := height_pos hn
  have ⟨inc,mesh⟩ := step hn
  change 0 ≤ y-x at inc
  change (y-x)*u ≤ 1 at mesh
  have xy := sub_nonneg.mp inc
  have fl := Int.floor_mono xy
  have floors : (⌊x⌋:ℝ) ≤ (⌊y⌋:ℝ) := by exact_mod_cast fl
  have changeU : wave Q (n+1)-wave Q n = u*(Q y c-Q x b) := by
    by_cases hit : Contact (n+1)
    · have zero : Q y c=0 := by dsimp [y]; rw [coord_hit hit,kernel.integer]
      change height (n+1)*Q y c-u*Q x b=_
      rw [zero]; ring
    · unfold wave; rw [height_same hit]; dsimp [u,x,y,b,c]; ring
  rw [changeU]
  have moved := mul_le_mul_of_nonneg_left (kernel.shift_lip x b c) up.le
  have align : |u*(Q x c-Q x b)| ≤ 2*u*|c-b| := by
    rw [abs_mul,abs_of_pos up]; linarith only [moved]
  have split := abs_sub (test f (n+1)-u*(Q y c-Q x c)) (u*(Q x c-Q x b))
  have eq : test f (n+1)-u*(Q y c-Q x c)-u*(Q x c-Q x b)=test f (n+1)-u*(Q y c-Q x b) := by ring
  rw [eq] at split
  have main : |test f (n+1)-u*(Q y c-Q x c)| ≤ L/u+((⌊y⌋:ℝ)-(⌊x⌋:ℝ)) := by
    by_cases hit : Contact (n+1)
    · simp only [test,if_pos hit,zero_sub,abs_neg,abs_mul,abs_of_pos up]
      have control := mul_le_mul_of_nonneg_left (kernel.length_lip x y c xy) up.le
      by_cases same : ⌊x⌋=⌊y⌋
      · have integer : y=(rothNumberNat (n+1):ℝ) := coord_hit hit
        have lo := Int.floor_le x
        rw [same,integer,Int.floor_natCast] at lo
        push_cast at lo
        have zero : x=y := le_antisymm xy (by linarith only [integer,lo])
        simp [zero,div_nonneg kernel.nonnegative up.le]
      · have jump : (⌊x⌋:ℝ)+1 ≤ (⌊y⌋:ℝ) := by exact_mod_cast (show ⌊x⌋+1 ≤ ⌊y⌋ by omega)
        linarith only [control,mesh,jump,div_nonneg kernel.nonnegative up.le]
    · have whole : u*(y-x)=1 := by
        dsimp [x,y,u,coord]; rw [height_same hit]; push_cast
        field_simp [(height_pos hn).ne']; ring
      have one : y-x=1/u := (eq_div_iff up.ne').mpr (by linarith only [whole])
      have value : test f (n+1)=f (c-y) := by
        simp only [test,if_neg hit,identity (show 0 < n+1 by omega)]
        change f ((rothNumberNat (n+1):ℝ)-y+c)=_
        rw [show (rothNumberNat (n+1):ℝ)-y+c=c-y+rothNumberNat (n+1) by ring,kernel.periodic]
      rw [value]
      have price := mul_le_mul_of_nonneg_left (kernel.local_error x y c xy) up.le
      have id : u*((y-x)*f (c-y)-(Q y c-Q x c))=f (c-y)-u*(Q y c-Q x c) := by
        rw [mul_sub,←mul_assoc,whole,one_mul]
      have id2 : u*(L*(y-x)^2)=L/u := by rw [one]; field_simp [up.ne']
      rw [←abs_of_pos up,←abs_mul,id,abs_of_pos up,id2] at price
      linarith only [price,floors]
  change _ ≤ L/u+((⌊y⌋:ℝ)-(⌊x⌋:ℝ))+2*u*|c-b|
  linarith only [main,split,align]

/-- Every window has a finite bound in terms of its measured relative
discrepancy, rank increase and advance in the rescaled length. -/
theorem window {f Q L} (kernel : Primitive f Q L) {M B : ℕ} (hm : 0 < M) (mb : M ≤ B)
    {E : ℝ} (good : ∀ n, M ≤ n → n ≤ B → relative n ≤ E) :
    |(∑ n ∈ Ioc M B, test f n)-(wave Q B-wave Q M)| ≤
      L*((B:ℝ)-M)/height M+((⌊coord B⌋:ℝ)-(⌊coord M⌋:ℝ))+
      2*height B*(2*E*((rothNumberNat B:ℝ)-rothNumberNat M)+
        (2*E+E^2)*(coord B-coord M)) := by
  classical
  have mon : Monotone height := monotone_nat_of_le_succ (fun _ => le_max_left _ _)
  let T (b : ℕ) := 2*E*((rothNumberNat b:ℝ)-rothNumberNat M)+(2*E+E^2)*(coord b-coord M)
  have vp := height_pos hm
  have fixed (b : ℕ) (le : M ≤ b) (bb : b ≤ B) :
      |(∑ n ∈ Ioc M b, test f n)-(wave Q b-wave Q M)| ≤
        L*((b:ℝ)-M)/height M+((⌊coord b⌋:ℝ)-(⌊coord M⌋:ℝ))+2*height B*T b := by
    induction b,le using Nat.le_induction with
    | base => simp [T]
    | succ i mi ih =>
      have ib : i ≤ B := by omega
      have prev := ih ib
      have local_ := local_bound kernel (hm.trans_le mi)
      have price := offset_step (hm.trans_le mi) (good _ mi ib) (good _ (by omega) bb)
      have size : 2*height i*|offset (i+1)-offset i| ≤ 2*height B*(T (i+1)-T i) := by
        have rate : 2*height i ≤ 2*height B := by linarith only [mon ib]
        have part := mul_le_mul_of_nonneg_right rate (abs_nonneg (offset (i+1)-offset i))
        have end_ := mul_le_mul_of_nonneg_left price (show 0 ≤ 2*height B by linarith only [(height_pos (hm.trans_le mb)).le])
        dsimp [T]
        nlinarith only [part,end_]
      have rate := div_le_div_of_nonneg_left kernel.nonnegative vp (mon mi)
      have setEq : Ioc M (i+1)=insert (i+1) (Ioc M i) := by ext x; simp; omega
      rw [setEq,sum_insert (by simp)]
      have id : test f (i+1)+(∑ n ∈ Ioc M i, test f n)-(wave Q (i+1)-wave Q M)=
        (test f (i+1)-(wave Q (i+1)-wave Q i))+((∑ n ∈ Ioc M i, test f n)-(wave Q i-wave Q M)) := by ring
      rw [id]
      have cost := abs_add_le (test f (i+1)-(wave Q (i+1)-wave Q i))
        ((∑ n ∈ Ioc M i, test f n)-(wave Q i-wave Q M))
      have pay : L*((i+1:ℕ)- (M:ℝ))/height M=L*((i:ℝ)-M)/height M+L/height M := by push_cast; ring
      linarith only [cost,prev,local_,size,rate,pay]
  exact fixed B mb le_rfl

#print axioms identity
#print axioms offset_step
#print axioms window
end
end Erdos142DefectPhase
