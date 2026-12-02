import RothLastContactGain

open Finset Erdos142DyadicContactGaps Erdos142ContactEndpoint

namespace Erdos142TwoRecordEndpoints

/-- Count both exterior intervals at their full lengths; only the interval
between the first and last near-record is charged by rank growth. -/
theorem ends (a : ℝ) {M B : ℕ} :
    certified a M B=B-M ∨ ∃ s b, M<s ∧ s≤b ∧ b≤B ∧ Near a s ∧ Near a b ∧
      (s-M-1)+certified a s b+(B-b) ≤ certified a M B := by
  classical
  let S := (Ioc M B).filter (Near a)
  by_cases ne : S.Nonempty
  · let s := S.min' ne
    let b := S.max' ne
    have hs : s ∈ S := min'_mem S ne
    have hb : b ∈ S := max'_mem S ne
    obtain ⟨sw,sn⟩ := mem_filter.mp hs
    obtain ⟨bw,bn⟩ := mem_filter.mp hb
    obtain ⟨ms,_⟩ := mem_Ioc.mp sw
    have sb : s ≤ b := min'_le S b hb
    have bb := (mem_Ioc.mp bw).2
    have low : certified a M (s-1)=s-M-1 := by
      unfold certified
      rw [filter_eq_self.mpr, Nat.card_Ioc]; omega
      intro i hi good
      obtain ⟨lo,top⟩ := mem_Ioc.mp hi
      have inside : i ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,by omega⟩,good⟩
      have : s ≤ i := min'_le S i inside
      omega
    have high : certified a b B=B-b := by
      unfold certified
      rw [filter_eq_self.mpr, Nat.card_Ioc]
      intro i hi good
      obtain ⟨lo,top⟩ := mem_Ioc.mp hi
      have inside : i ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,top⟩,good⟩
      exact lo.not_ge (le_max' S i inside)
    refine Or.inr ⟨s,b,ms,sb,bb,sn,bn,?_⟩
    rw [certified_split a (by omega : M ≤ s-1) (by omega : s-1 ≤ B),
        certified_split a (Nat.sub_le s 1) (sb.trans bb),certified_split a sb bb,low,high]
    omega
  · left
    unfold certified
    rw [filter_eq_self.mpr, Nat.card_Ioc]
    exact fun i hi good => ne ⟨i,mem_filter.mpr ⟨hi,good⟩⟩

/-- A slope valid at both the endpoint charge and the starting rank density. -/
noncomputable def coefficient (a : ℝ) (M : ℕ) : ℝ :=
  (1-a)*((rothNumberNat M:ℝ)/(rothNumberNat M+a))^3-(rothNumberNat M:ℝ)/M

private theorem estimates {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) {M s : ℕ}
    (hm : 0 < M) (hR : 0 < rothNumberNat M) (ms : M ≤ s) (near : Near a s) :
    let r : ℝ := rothNumberNat s
    let H : ℝ := s*(r+a)/r^2
    coefficient a M * H ≤ charge a s ∧
    coefficient a M * (1+a/(rothNumberNat M:ℝ)) ≤ 1 ∧
    (∀ i : ℕ, 0 < i → i ≤ s → (i:ℝ) ≤ H*rothNumberNat i) := by
  let r : ℝ := rothNumberNat s
  let u : ℝ := rothNumberNat M
  let H : ℝ := s*(r+a)/r^2
  have up : 0 < u := by dsimp [u]; exact_mod_cast hR
  have ur : u ≤ r := by dsimp [u,r]; exact_mod_cast rothNumberNat.mono ms
  have rp : 0 < r := up.trans_le ur
  have mp : (0:ℝ)<M := by exact_mod_cast hm
  have sp : (0:ℝ)<s := by exact_mod_cast hm.trans_le ms
  have ua : 0 < u+a := by linarith only [up,ha.1]
  have ra : 0 < r+a := by linarith only [rp,ha.1]
  have hp : 0 < H := div_pos (mul_pos sp ra) (sq_pos_of_pos rp)
  have slope (i : ℕ) (hi : 0 < i) (le : i ≤ s) : (i:ℝ) ≤ H*rothNumberNat i := by
    have cmp := near i hi le
    change (i:ℝ)*r^2 ≤ s*(r+a)*rothNumberNat i at cmp
    have id : H*r^2=(s:ℝ)*(r+a) := by dsimp [H]; field_simp [rp.ne']
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos rp)
    rw [←id] at cmp
    linarith only [cmp]
  have ratio : u/(u+a) ≤ r/(r+a) := by
    apply (div_le_div_iff₀ ua ra).mpr
    nlinarith only [mul_le_mul_of_nonneg_right ur ha.1]
  have small : u/(u+a) ≤ 1 := (div_le_one ua).mpr (by linarith only [ha.1])
  have pos := (div_pos up ua).le
  have cube : (u/(u+a))^3 ≤ u/(u+a) := by
    calc
      _ = (u/(u+a))*(u/(u+a))*(u/(u+a)) := by ring
      _ ≤ 1*1*(u/(u+a)) := mul_le_mul_of_nonneg_right (mul_le_mul small small pos zero_le_one) pos
      _ = _ := by ring
  have smallK : coefficient a M ≤ u/(u+a) := calc
    _ ≤ (1-a)*(u/(u+a))^3 := sub_le_self _ (div_nonneg up.le mp.le)
    _ ≤ 1*(u/(u+a))^3 := mul_le_mul_of_nonneg_right (by linarith only [ha.1]) (pow_nonneg pos 3)
    _ ≤ _ := by linarith only [cube]
  have slopeM : 1 ≤ (u/(M:ℝ))*H := by
    have le := slope M hm ms
    change (M:ℝ) ≤ H*u at le
    rw [div_mul_eq_mul_div, le_div_iff₀ mp]
    linarith only [le]
  have power := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos ratio 3) (sub_nonneg.mpr ha.2)) hp.le
  have id : (1-a)*(r/(r+a))^3*H-1=charge a s := by
    change _ = (s:ℝ)*(1-a)*r/(r+a)^2-1
    dsimp [H]; field_simp [rp.ne',ra.ne']
  refine ⟨?_,?_,slope⟩
  · rw [←id]
    change ((1-a)*(u/(u+a))^3-u/(M:ℝ))*H ≤ _
    linarith only [power,slopeM]
  · have eq : u/(u+a)*(1+a/u)=1 := by field_simp [up.ne',ua.ne']
    exact (mul_le_mul_of_nonneg_right smallK (show 0 ≤ 1+a/u by linarith only [div_nonneg ha.1 up.le])).trans eq.le

/-- If two balanced blocks fit at the far near-record, the slack on the left
and right pays for moving both endpoints. -/
theorem window {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) {M B : ℕ} (hm : 3 ≤ M)
    (mb : M ≤ B) (top : B ≤ 3*M) (posK : 0 ≤ coefficient a M) :
    coefficient a M * (2*(B:ℝ)/3-M-1-a*((M:ℝ)+1)/rothNumberNat M) ≤ certified a M B := by
  let K := coefficient a M
  let u : ℝ := rothNumberNat M
  have f : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have hr : 0 < rothNumberNat M := f.le_rothNumberNat {0} (by intro i h; simp at h; omega) (by simp)
  have up : 0 < u := by dsimp [u]; exact_mod_cast hr
  have K1 : K ≤ 1 := by
    have frac : u/(u+a) ≤ 1 := (div_le_one (by linarith only [up,ha.1])).mpr (by linarith only [ha.1])
    have nn : 0 ≤ u/(u+a) := div_nonneg up.le (by linarith only [up,ha.1])
    have power := pow_le_pow_left₀ nn frac 3
    have le := mul_le_mul_of_nonneg_right (show 1-a ≤ 1 by linarith only [ha.1]) (pow_nonneg nn 3)
    change (1-a)*(u/(u+a))^3-u/M ≤ 1
    linarith only [power,le,div_nonneg up.le (Nat.cast_nonneg M (α:=ℝ))]
  have cost : 0 ≤ a*((M:ℝ)+1)/u := div_nonneg (mul_nonneg ha.1 (by positivity)) up.le
  change K*(2*(B:ℝ)/3-M-1-a*((M:ℝ)+1)/u) ≤ _
  rcases ends a (M:=M) (B:=B) with full|⟨s,b,ms,sb,bb,ns,nb,exterior⟩
  · rw [full, Nat.cast_sub mb]
    have cap : 2*(B:ℝ)/3-M-1-a*((M:ℝ)+1)/u ≤ (B:ℝ)-M := by
      linarith only [cost,Nat.cast_nonneg B (α:=ℝ)]
    exact (mul_le_mul_of_nonneg_left cap posK).trans
      (by simpa using mul_le_mul_of_nonneg_right K1 (sub_nonneg.mpr (show (M:ℝ)≤B by exact_mod_cast mb)))
  let r : ℝ := rothNumberNat s
  let H : ℝ := s*(r+a)/r^2
  let X := (b+2)/3
  let Y := (b+1)/3
  have xs : X ≤ s := by dsimp [X]; omega
  have yx : Y ≤ X := by dsimp [Y,X]; omega
  have yp : 0 < Y := by dsimp [Y]; omega
  have glue := Erdos142Growth.glue X Y b yp yx (by dsimp [X,Y]; omega)
  obtain ⟨chargeK,leftCost,slope⟩ := estimates ha (by omega : 0<M) hr ms.le ns
  change K*H ≤ charge a s at chargeK
  change K*(1+a/u) ≤ 1 at leftCost
  have rlo : u ≤ r := by dsimp [u,r]; exact_mod_cast rothNumberNat.mono ms.le
  have rp : 0 < r := up.trans_le rlo
  have hp : 0 ≤ H := by dsimp [H]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [rp,ha.1])) (sq_nonneg _)
  have bx := slope X (yp.trans_le yx) xs
  have by' := slope Y yp (yx.trans xs)
  change (X:ℝ) ≤ H*rothNumberNat X at bx
  change (Y:ℝ) ≤ H*rothNumberNat Y at by'
  have concat : (rothNumberNat X:ℝ)+rothNumberNat Y ≤ rothNumberNat b := by exact_mod_cast glue
  have endRank : (X:ℝ)+Y ≤ H*rothNumberNat b := by
    nlinarith only [bx,by',mul_le_mul_of_nonneg_left concat hp]
  have delta : 0 ≤ (rothNumberNat b:ℝ)-r := by apply sub_nonneg.mpr; dsimp [r]; exact_mod_cast rothNumberNat.mono sb
  have paid := Erdos142LastContactGain.near_gain ha (by omega : 0<s) sb nb
  have mid : K*((X:ℝ)+Y-H*r) ≤ certified a s b := calc
    _ ≤ K*(H*((rothNumberNat b:ℝ)-r)) := mul_le_mul_of_nonneg_left (by nlinarith only [endRank]) posK
    _ = K*H*((rothNumberNat b:ℝ)-r) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right chargeK delta).trans paid
  have floorBound : 2*(b:ℝ) ≤ 3*((X:ℝ)+Y) := by
    exact_mod_cast (show 2*b ≤ 3*(X+Y) by dsimp [X,Y]; omega)
  have rel : H*r ≤ (s:ℝ)*(1+a/u) := by
    have id : H*r=(s:ℝ)*(1+a/r) := by dsimp [H]; field_simp [rp.ne']
    rw [id]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
    linarith only [div_le_div_of_nonneg_left ha.1 up rlo]
  let e : ℝ := (s-M-1:ℕ)
  let g : ℝ := (B-b:ℕ)
  have se : (s:ℝ)=M+e+1 := by dsimp [e]; exact_mod_cast (show s=M+(s-M-1)+1 by omega)
  have be : (B:ℝ)=b+g := by dsimp [g]; exact_mod_cast (show B=b+(B-b) by omega)
  have ext : e+(certified a s b:ℝ)+g ≤ certified a M B := by dsimp [e,g]; exact_mod_cast exterior
  have inner : 2*(B:ℝ)/3-M-1-a*((M:ℝ)+1)/u ≤
    (X:ℝ)+Y-H*r+e*(1+a/u)+2*g/3 := by
    rw [se] at rel
    rw [be]
    simp only [div_eq_mul_inv] at rel ⊢
    ring_nf at rel ⊢
    linarith only [rel,floorBound]
  have ep := mul_le_mul_of_nonneg_right leftCost (show 0 ≤ e by positivity)
  have gp := mul_le_mul_of_nonneg_right K1 (show 0 ≤ g by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left inner posK,mid,ext,ep,gp,show 0 ≤ g by positivity]


/-- Integer certificate for ordinary records, uniform down to a single-site
change in the right endpoint. -/
theorem ordinary {M B : ℕ} (hm : 3 ≤ M) (mb : M ≤ B) (top : B ≤ 3*M) :
    (M-rothNumberNat M)*(2*B) ≤ 3*M*certified 0 M B+(M-rothNumberNat M)*(3*M+3) := by
  let r : ℝ := rothNumberNat M
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0<M by omega)
  have f : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have hr : 0 < rothNumberNat M := f.le_rothNumberNat {0} (by intro i h; simp at h; omega) (by simp)
  have rp : 0 < r := by dsimp [r]; exact_mod_cast hr
  have rm := rothNumberNat_le M
  have rm' : r ≤ M := by dsimp [r]; exact_mod_cast rm
  have id : coefficient 0 M = 1-r/M := by
    change (1-0)*(r/(r+0))^3-r/M=_
    simp [rp.ne']
  have pos : 0 ≤ coefficient 0 M := by rw [id]; linarith only [(div_le_one mp).mpr rm']
  have main := window (a:=0) (by norm_num) hm mb top pos
  rw [id] at main
  simp only [zero_mul,zero_div,sub_zero] at main
  have weighted := mul_le_mul_of_nonneg_left main mp.le
  have eq : (M:ℝ)*(1-r/M)=M-r := by field_simp
  rw [←mul_assoc,eq] at weighted
  have result : ((M-rothNumberNat M:ℕ):ℝ)*(2*B) ≤
      3*(M:ℝ)*certified 0 M B+((M-rothNumberNat M:ℕ):ℝ)*(3*M+3) := by
    rw [Nat.cast_sub rm]
    change ((M:ℝ)-r)*(2*B) ≤ 3*M*(certified 0 M B:ℝ)+((M:ℝ)-r)*(3*M+3)
    linarith only [weighted]
  exact_mod_cast result

#print axioms ordinary
#print axioms ends
#print axioms window
end Erdos142TwoRecordEndpoints
