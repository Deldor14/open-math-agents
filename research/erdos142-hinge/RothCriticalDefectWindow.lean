import RothCriticalRecordWindow

open Finset Erdos142DyadicContactGaps

namespace Erdos142CriticalDefectWindow

private theorem two {M : ℕ} (hm : 2 ≤ M) : 2 ≤ rothNumberNat M := by
  have fr : ThreeAPFree (↑({0,1} : Finset ℕ) : Set ℕ) := threeAPFree_iff_eq_right.mpr (by decide)
  apply fr.le_rothNumberNat _ _ (by decide)
  intro x hx; simp at hx; omega

/-- Slope estimate with a real allowance. H is the effective mean spacing at s. -/
private theorem effective {a H : ℝ} {s : ℕ} (near : Near a s)
    (rp : (0:ℝ) < rothNumberNat s) (eq : H*(rothNumberNat s:ℝ)^2=s*(rothNumberNat s+a))
    {i : ℕ} (hi : 0 < i) (le : i ≤ s) : (i:ℝ) ≤ H*rothNumberNat i := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos rp)
  calc
    (i:ℝ)*(rothNumberNat s:ℝ)^2 ≤ s*(rothNumberNat s+a)*rothNumberNat i := near i hi le
    _ = _ := by rw [←eq]; ring

/-- The first increase after a near-record retains the integer parity bonus. -/
theorem first_jump_unit {a H : ℝ} {s : ℕ} (hs : 2 ≤ s) (ha : 0 ≤ a ∧ a ≤ 1)
    (near : Near a s) (eq : H*(rothNumberNat s:ℝ)^2=s*(rothNumberNat s+a)) (hp : 0 < H) :
    ∃ t, s < t ∧ rothNumberNat (t-1)=rothNumberNat s ∧ rothNumberNat s < rothNumberNat t ∧
      2*(t:ℝ)+(2+((rothNumberNat s%2:ℕ):ℝ)-3*a)*H ≤ 3*s+4 := by
  classical
  let r := rothNumberNat s
  have large := two hs
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast large
  have rp : (0:ℝ) < r := by linarith
  have sp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  change H*(r:ℝ)^2=s*(r+a) at eq
  have sHr : (s:ℝ) ≤ H*r := effective near rp eq (by omega) le_rfl
  have Hr2 : H*r < 2*(s:ℝ) := by
    apply lt_of_mul_lt_mul_right (a:=(r:ℝ)) _ rp.le
    nlinarith only [eq,mul_pos sp (show 0 < (r:ℝ)-a by linarith [ha.2])]
  have Hr : H*r ≤ s+a*H := by
    apply le_of_mul_le_mul_right _ rp
    nlinarith only [eq,mul_le_mul_of_nonneg_left sHr ha.1]
  let u := r/2
  let v := r-1-u
  have uv : u+v+1=r := by dsimp [u,v]; omega
  have par : 2*u+r%2=r := by dsimp [u]; omega
  have vu : v ≤ u := by dsimp [v,u]; omega
  let cut (j : ℕ) := ⌊(j:ℝ)*H⌋₊+1
  have bounds (j : ℕ) (ju : j ≤ u) :
      j < rothNumberNat (cut j) ∧ (cut j:ℝ) ≤ (j:ℝ)*H+1 := by
    have jsmall : 2*(j:ℝ) ≤ r := by exact_mod_cast (show 2*j ≤ r by omega)
    have js : (j:ℝ)*H < s := by nlinarith only [Hr2,mul_le_mul_of_nonneg_right jsmall hp.le]
    have nonneg : 0 ≤ (j:ℝ)*H := by positivity
    have fits : cut j ≤ s := (Nat.floor_lt nonneg).mpr js
    have fromSlope := effective near rp eq (show 0 < cut j from Nat.zero_lt_succ _) fits
    have strict := Nat.lt_floor_add_one ((j:ℝ)*H)
    change (↑(⌊(j:ℝ)*H⌋₊+1):ℝ) ≤ H*rothNumberNat (cut j) at fromSlope
    push_cast at fromSlope
    have less : (j:ℝ)*H < (rothNumberNat (cut j):ℝ)*H := by linarith only [strict,fromSlope]
    refine ⟨by exact_mod_cast (lt_of_mul_lt_mul_right less hp.le),?_⟩
    dsimp [cut]; push_cast; linarith only [Nat.floor_le nonneg]
  have hi := bounds u le_rfl
  have lo := bounds v vu
  have order : cut v ≤ cut u := Nat.add_le_add_right
    (Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast vu) hp.le)) _
  let N := 2*cut u+cut v-1
  have len : N+1=2*cut u+cut v := by
    have : 0 < cut v := Nat.zero_lt_succ _
    dsimp [N]; omega
  have grow := Erdos142Growth.glue (cut u) (cut v) N (Nat.zero_lt_succ _) order len.ge
  have fresh : r < rothNumberNat N := by omega
  let ex : ∃ n, r < rothNumberNat n := ⟨N,fresh⟩
  let t := Nat.find ex
  have inc : r < rothNumberNat t := Nat.find_spec ex
  have st : s < t := by by_contra! h; exact (not_lt_of_ge (rothNumberNat.mono h)) inc
  have tN : (t:ℝ) ≤ N := by exact_mod_cast (Nat.find_min' ex fresh)
  have prev := le_antisymm (not_lt.mp (Nat.find_min ex (show t-1 < t by omega)))
    (rothNumberNat.mono (show s ≤ t-1 by omega))
  refine ⟨t,st,prev,inc,?_⟩
  have en : (N:ℝ)+1=2*(cut u:ℝ)+cut v := by exact_mod_cast len
  have eu : (u:ℝ)+v+1=r := by exact_mod_cast uv
  have ep : 2*(u:ℝ)+((r%2:ℕ):ℝ)=r := by exact_mod_cast par
  change 2*(t:ℝ)+(2+((r%2:ℕ):ℝ)-3*a)*H ≤ 3*s+4
  nlinarith only [tN,en,hi.2,lo.2,Hr,congrArg (fun z : ℝ => z*H) eu,
    congrArg (fun z : ℝ => z*H) ep]

theorem first_jump {a H : ℝ} {s : ℕ} (hs : 2 ≤ s) (ha : 0 ≤ a ∧ a ≤ 2/3)
    (near : Near a s) (eq : H*(rothNumberNat s:ℝ)^2=s*(rothNumberNat s+a)) (hp : 0 < H) :
    ∃ t, s < t ∧ rothNumberNat (t-1)=rothNumberNat s ∧ rothNumberNat s < rothNumberNat t ∧
      2*(t:ℝ)+(2+((rothNumberNat s%2:ℕ):ℝ)-3*a)*H ≤ 3*s+4 :=
  first_jump_unit hs ⟨ha.1,by linarith only [ha.2]⟩ near eq hp

/-- At every counted site each maximum set contains every admissible defect. -/
theorem jump_run {a : ℝ} {t j r : ℕ} (ha : 0 ≤ a ∧ a ≤ 1) (ht : 1 < t)
    (prev : rothNumberNat (t-1)=r) (inc : r < rothNumberNat t)
    (room : (j:ℝ)*r < (1-a)*((t-1:ℕ):ℝ)) :
    ∀ n ∈ Ioc (t-1) (t-1+j), ¬Near a n := by
  intro n hn near
  obtain ⟨left,right⟩ := mem_Ioc.mp hn
  let v : ℝ := rothNumberNat n
  let b : ℝ := (t-1:ℕ)
  have vr : (r:ℝ)+1 ≤ v := by
    dsimp [v]; exact_mod_cast (show r+1 ≤ rothNumberNat n from inc.trans_le (rothNumberNat.mono (show t ≤ n by omega)))
  have bn : (n:ℝ) ≤ b+j := by dsimp [b]; exact_mod_cast right
  have cmp := near (t-1) (by omega) left.le
  rw [prev] at cmp
  change b*v^2 ≤ (n:ℝ)*(v+a)*r at cmp
  change (j:ℝ)*r < (1-a)*b at room
  have bnpos : 0 ≤ b := by positivity
  have pos : 0 < v+a := by linarith only [vr,ha.1,Nat.cast_nonneg r (α:=ℝ)]
  have strict : (n:ℝ)*r < b*(v-a) := by
    nlinarith only [mul_le_mul_of_nonneg_right bn (Nat.cast_nonneg r (α:=ℝ)),room,
      mul_le_mul_of_nonneg_left vr bnpos]
  nlinarith only [cmp,mul_lt_mul_of_pos_right strict pos,mul_nonneg bnpos (sq_nonneg a)]

private theorem witnessed_run {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 2/3) {M s z j : ℕ}
    (hm : 3 ≤ M) (ms : M < s) (near : Near a s)
    (budget : (z:ℝ)*rothNumberNat M ≤ (2-3*a)*M) (small : 3*j < z) :
    ∃ t, s < t ∧ rothNumberNat (t-1)=rothNumberNat s ∧ 2*t+z ≤ 3*s+4 ∧ ∀ n ∈ Ioc (t-1) (t-1+j), ¬Near a n := by
  have large := two (show 2 ≤ M by omega)
  let r : ℝ := rothNumberNat s
  have r2 : (2:ℝ) ≤ r := by dsimp [r]; exact_mod_cast two (show 2 ≤ s by omega)
  have rp : 0 < r := by linarith
  have sp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  let H := s*(r+a)/r^2
  have eq : H*r^2=s*(r+a) := by dsimp [H]; field_simp [rp.ne']
  have hp : 0 < H := by dsimp [H]; exact div_pos (mul_pos sp (by linarith [ha.1])) (sq_pos_of_pos rp)
  have cmp := effective near rp eq (show 0 < M by omega) ms.le
  have frac : 0 ≤ 2-3*a := by linarith only [ha.2]
  have pay : (z:ℝ) ≤ (2-3*a)*H := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < rothNumberNat M by exact_mod_cast (show 0 < rothNumberNat M by omega))
    nlinarith only [budget,mul_le_mul_of_nonneg_left cmp frac]
  obtain ⟨t,st,prev,inc,limit⟩ := first_jump (by omega : 2 ≤ s) ha near eq hp
  have deadline : 2*t+z ≤ 3*s+4 := by
    have ar : 2*(t:ℝ)+z ≤ 3*s+4 := by
      nlinarith only [limit,pay,mul_nonneg (Nat.cast_nonneg (rothNumberNat s%2) (α:=ℝ)) hp.le]
    exact_mod_cast ar
  have room : (j:ℝ)*r < (1-a)*((t-1:ℕ):ℝ) := by
    have coef : 0 ≤ 2/3-a := by linarith only [ha.2]
    have jc : (j:ℝ) < (2/3-a)*H := by
      have jl : 3*(j:ℝ) < z := by exact_mod_cast small
      linarith only [pay,jl]
    have rh : r*H ≤ (s:ℝ)*(1+a) := by
      apply le_of_mul_le_mul_right _ rp
      have prod := mul_nonneg (mul_nonneg sp.le ha.1) (show (0:ℝ) ≤ r-1 by linarith only [r2])
      nlinarith only [prod,eq]
    have weight : (2/3-a)*(1+a) ≤ 1-a := by nlinarith only [sq_nonneg (a-1/3)]
    have relax := mul_le_mul_of_nonneg_left rh coef
    have sr : (s:ℝ) ≤ ((t-1:ℕ):ℝ) := by exact_mod_cast (show s ≤ t-1 by omega)
    nlinarith only [mul_lt_mul_of_pos_right jc rp,relax,
      mul_le_mul_of_nonneg_left weight sp.le,
      mul_le_mul_of_nonneg_left sr (show 0 ≤ 1-a by linarith only [ha.2])]
  exact ⟨t,st,prev,deadline,jump_run ⟨ha.1,by linarith only [ha.2]⟩ (by omega) prev inc room⟩

/-- Allow simultaneous midpoint defects up to a fraction of mean spacing, even
in a window trimmed below the critical dilation of three halves. -/
theorem critical {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 2/3) {M k d : ℕ} (hm : 3 ≤ M)
    (budget : (3*(k:ℝ)+2*d+4)*rothNumberNat M ≤ (2-3*a)*M) :
    k ≤ certified a M (3*M/2-d) := by
  let B := 3*M/2-d
  have large := two (show 2 ≤ M by omega)
  have short : M+k ≤ B := by
    have coeff : 0 ≤ 3*(k:ℝ)+2*d+4 := by positivity
    have lower := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ rothNumberNat M by exact_mod_cast large) coeff
    have ar : 3*(k:ℝ)+2*d+4 ≤ M := by
      nlinarith only [budget,lower,mul_nonneg ha.1 (Nat.cast_nonneg M (α:=ℝ))]
    have ai : 3*k+2*d+4 ≤ M := by exact_mod_cast ar
    dsimp [B]; omega
  apply Erdos142CriticalRecordWindow.first_then_run short
  intro s ms sk near h j sh jk
  have scaled : ((3*k+2*d+4:ℕ):ℝ)*rothNumberNat M ≤ (2-3*a)*M := by exact_mod_cast budget
  obtain ⟨t,st,_,deadline,run⟩ := witnessed_run ha hm ms near scaled (show 3*j < 3*k+2*d+4 by omega)
  exact ⟨t,st,by dsimp [B]; omega,run⟩

/-- A whole interval of consecutive certified sites inside the trimmed window. -/
theorem consecutive_with_rank {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 2/3) {M l d : ℕ} (hm : 3 ≤ M)
    (budget : (5*(l:ℝ)+2*d+2)*rothNumberNat M ≤ (2-3*a)*M) :
    ∃ x, M ≤ x ∧ x+l ≤ 3*M/2-d ∧ ∀ n ∈ Ioc x (x+l),
      ¬Near a n ∧ rothNumberNat n ≤ rothNumberNat M+2*rothNumberNat l := by
  classical
  have large := two (show 2 ≤ M by omega)
  have short : M+l ≤ 3*M/2-d := by
    have coeff : 0 ≤ 5*(l:ℝ)+2*d+2 := by positivity
    have lower := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ rothNumberNat M by exact_mod_cast large) coeff
    have ar : 5*(l:ℝ)+2*d+2 ≤ M := by
      nlinarith only [budget,lower,mul_nonneg ha.1 (Nat.cast_nonneg M (α:=ℝ))]
    have ai : 5*l+2*d+2 ≤ M := by exact_mod_cast ar
    omega
  have cap := rothNumberNat_add_le M l
  by_cases first : ∀ n ∈ Ioc M (M+l), ¬Near a n
  · refine ⟨M,le_rfl,short,fun n hn => ⟨first n hn,?_⟩⟩
    have := (rothNumberNat.mono (mem_Ioc.mp hn).2).trans cap
    omega
  push Not at first
  obtain ⟨s,win,near⟩ := first
  obtain ⟨ms,top⟩ := mem_Ioc.mp win
  have scaled : ((5*l+2*d+2:ℕ):ℝ)*rothNumberNat M ≤ (2-3*a)*M := by exact_mod_cast budget
  obtain ⟨t,st,prev,deadline,run⟩ := witnessed_run ha hm ms near scaled (show 3*l < 5*l+2*d+2 by omega)
  refine ⟨t-1,by omega,by omega,fun n hn => ⟨run n hn,?_⟩⟩
  have bound := (rothNumberNat.mono (mem_Ioc.mp hn).2).trans (rothNumberNat_add_le (t-1) l)
  have sup := (rothNumberNat.mono top).trans cap
  rw [prev] at bound
  omega

/-- A common window for every allowed defect and every maximizing set. -/
theorem rectangle {M l d h : ℕ} (hm : 3 ≤ M)
    (budget : (5*l+2*d+2)*rothNumberNat M+3*h*(rothNumberNat M+2*rothNumberNat l) ≤ 2*M) :
    ∃ x, M ≤ x ∧ x+l ≤ 3*M/2-d ∧ ∀ n ∈ Ioc x (x+l),
      ¬Erdos142ContactCount.Contact n ∧ Erdos142DefectFrequency.AllDefects n (h+1) := by
  let V : ℝ := rothNumberNat M+2*(rothNumberNat l:ℝ)
  let a : ℝ := h*V/M
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have av : a*M=h*V := div_mul_cancel₀ _ mp.ne'
  have ha : 0 ≤ a := by dsimp [a,V]; positivity
  have scalar : (5*(l:ℝ)+2*d+2)*rothNumberNat M+3*h*V ≤ 2*M := by
    dsimp [V]; exact_mod_cast budget
  have pos : 0 ≤ (5*(l:ℝ)+2*d+2)*rothNumberNat M := by positivity
  have small : a ≤ 2/3 := by
    apply le_of_mul_le_mul_right _ mp
    nlinarith only [scalar,pos,av]
  have pay : (5*(l:ℝ)+2*d+2)*rothNumberNat M ≤ (2-3*a)*M := by
    nlinarith only [scalar,av]
  obtain ⟨x,mx,right,all⟩ := consecutive_with_rank ⟨ha,small⟩ hm pay
  refine ⟨x,mx,right,?_⟩
  intro n hn
  obtain ⟨outside,rn⟩ := all n hn
  refine ⟨fun hit => outside (near_of_contact ha hit),?_⟩
  intro A fit free size j hj limit
  apply Erdos142DefectFrequency.realizes (fun missing => outside (near_of_missing missing)) A fit free size hj
  have less : ((j-1:ℕ):ℝ) ≤ h := by exact_mod_cast (show j-1 ≤ h by omega)
  have rr : (rothNumberNat n:ℝ) ≤ V := by dsimp [V]; exact_mod_cast rn
  have mn : (M:ℝ) ≤ n := by exact_mod_cast mx.trans (mem_Ioc.mp hn).1.le
  calc
    ((j-1:ℕ):ℝ)*rothNumberNat n ≤ h*V :=
      mul_le_mul less rr (Nat.cast_nonneg _ (α:=ℝ)) (Nat.cast_nonneg _ (α:=ℝ))
    _ = a*M := av.symm
    _ ≤ a*n := mul_le_mul_of_nonneg_left mn ha

#print axioms first_jump
#print axioms jump_run
#print axioms critical
#print axioms consecutive_with_rank
#print axioms rectangle
end Erdos142CriticalDefectWindow
