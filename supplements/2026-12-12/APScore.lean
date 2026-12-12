import APKernel

namespace ProgressionSieve
open Finset Nat
open SmoothWindow (H hs Hpos)

private theorem divCount (b X d : ℕ) :
    ((Icc (b+1) (b+X)).filter (fun n => d ∣ n)).card = (b+X)/d - b/d := by
  let S := fun y => (range (Nat.succ y)).filter (fun n => n ≠ 0 ∧ d ∣ n)
  have sub : S b ⊆ S (b+X) := by
    intro n hn
    obtain ⟨le,h⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp le; omega),h⟩
  have eq : (Icc (b+1) (b+X)).filter (fun n => d ∣ n) = S (b+X) \ S b := by
    ext n
    simp only [S,mem_filter,mem_Icc,mem_sdiff,mem_range]
    by_cases h : d ∣ n <;> simp [h] <;> grind
  rw [eq,card_sdiff_of_subset sub,Nat.card_multiples',Nat.card_multiples']

private theorem deviation (b X D : ℕ) (dp : 0 < D) :
    |(↑(((Icc (b+1) (b+X)).filter (fun n => D ∣ n)).card):ℝ) * D - X| ≤ D := by
  rw [divCount]
  have low := Nat.div_mul_le_self b D
  have high := Nat.div_mul_le_self (b+X) D
  have a : b < b/D*D+D := by
    have := Nat.mod_add_div b D; rw [mul_comm D] at this
    have := Nat.mod_lt b dp;omega
  have c : b+X < (b+X)/D*D+D := by
    have := Nat.mod_add_div (b+X) D; rw [mul_comm D] at this
    have := Nat.mod_lt (b+X) dp;omega
  have le : b/D ≤ (b+X)/D := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub le,sub_mul,← Nat.cast_mul,← Nat.cast_mul]
  rw [abs_le]
  constructor
  · have u : (X:ℝ) + ↑(b/D*D) ≤ (D:ℝ) + ↑((b+X)/D*D) := by
      exact_mod_cast (show X+b/D*D ≤ D+(b+X)/D*D by omega)
    linarith
  have u : (↑((b+X)/D*D):ℝ) ≤ D + ↑(b/D*D)+(X:ℝ) := by
    exact_mod_cast (show (b+X)/D*D ≤ D+b/D*D+X by omega)
  linarith


theorem deviationAP (A M X D : ℕ) (dp : 0 < D) (cp : D.Coprime M) :
    |(↑(((Icc 1 X).filter (fun n => D ∣ A+M*n)).card):ℝ)*D-X| ≤ D := by
  obtain ⟨v,hv,va⟩ := Nat.chineseRemainder cp.symm 0 A
  obtain ⟨s,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hv
  have div (n : ℕ) : D ∣ A+M*n ↔ D ∣ s+n := by
    have eq : M*(s+n) ≡ A+M*n [MOD D] := by
      rw [mul_add]
      exact va.add_right _
    constructor
    · intro h
      exact cp.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp (eq.trans
        (Nat.modEq_zero_iff_dvd.mpr h)))
    intro h
    exact Nat.modEq_zero_iff_dvd.mp (eq.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right h _)))
  have count : ((Icc 1 X).filter (fun n => D ∣ A+M*n)).card =
      ((Icc (s+1) (s+X)).filter (fun n => D ∣ n)).card := by
    apply card_bij (fun n _ => s+n)
    · intro n hn
      obtain ⟨le,h⟩ := mem_filter.mp hn
      obtain ⟨np,nx⟩ := mem_Icc.mp le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(div n).mp h⟩
    · intro n hn m hm eq
      exact Nat.add_left_cancel eq
    intro n hn
    obtain ⟨le,h⟩ := mem_filter.mp hn
    obtain ⟨np,nx⟩ := mem_Icc.mp le
    refine ⟨n-s,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(div _).mpr ?_⟩,by omega⟩
    rwa [Nat.add_sub_of_le (by omega : s ≤ n)]
  rw [count]
  exact deviation _ _ _ dp
noncomputable def term (M R d n : ℕ) := if d ∣ n then (d:ℝ)*w M R d else 0
noncomputable def score (M R n : ℕ) := ∑ d ∈ Icc 1 R, term M R d n

theorem scorePrime {M R n : ℕ} (hr : 0 < R) (pr : n.Prime) (le : R < n) :
    score M R n = copMass M R := by
  rw [score,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hr⟩)]
  · simp [term,normOne]
  intro d hd ne
  have not : ¬ d ∣ n := by
    intro h
    rcases (Nat.dvd_prime pr).mp h with h|h
    · exact ne h
    have := (mem_Icc.mp hd).2
    omega
  simp [term,not]

theorem cross (A M X R d e : ℕ) (dp : 0 < d) (ep : 0 < e) :
    ∑ n ∈ Icc 1 X, term M R d (A+M*n) * term M R e (A+M*n) ≤
      (X:ℝ) * ((↑(d.gcd e):ℝ)*w M R d*w M R e) + copMass M R^2 := by
  by_cases cd : d.Coprime M
  case neg =>
    simp [term,zero_weight M R d cd,sq_nonneg]
  by_cases ce : e.Coprime M
  case neg =>
    simp [term,zero_weight M R e ce,sq_nonneg]
  let L := d.lcm e
  have cp : L.Coprime M := (cd.mul_left ce).of_dvd_left
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  let C := ((Icc 1 X).filter (fun n => L ∣ A+M*n)).card
  have lp : 0 < L := Nat.lcm_pos dp ep
  have count : ∑ n ∈ Icc 1 X, term M R d (A+M*n) * term M R e (A+M*n) =
      (C:ℝ) * (((d:ℝ)*w M R d)*((e:ℝ)*w M R e)) := by
    change _ = (↑(((Icc 1 X).filter (fun n => L ∣ A+M*n)).card):ℝ) * _
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    apply sum_congr rfl
    intro n _
    simp only [term,L,Nat.lcm_dvd_iff]
    split_ifs <;> simp_all
  have de : (↑(d.gcd e):ℝ)*L=(d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
  have dev : |(C:ℝ)*L-X| ≤ L := deviationAP A M X L lp cp
  have dif : ((C:ℝ)*L-X)*(((d:ℝ)*w M R d)*((e:ℝ)*w M R e)) ≤ (L:ℝ) * copMass M R^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul dev
      (mul_le_mul (smallWeights M R d dp) (smallWeights M R e ep) (abs_nonneg _)
        (by rw [copMass]; exact sum_nonneg (fun _ _ => by positivity)))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Nat.cast_nonneg _)
  rw [count]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<L by exact_mod_cast lp)
  linarith only [dif,congrArg (fun z : ℝ => z*X*w M R d*w M R e) de]

theorem squareBound (A M X R : ℕ) :
    ∑ n ∈ Icc 1 X, score M R (A+M*n) ^ 2 ≤
      (X:ℝ) * copMass M R + (R:ℝ)^2*copMass M R^2 := by
  let T := Icc 1 X
  let S := Icc 1 R
  calc
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ n ∈ T, term M R d (A+M*n)*term M R e (A+M*n) := by
      simp only [score,pow_two]
      conv_lhs =>
        arg 2
        ext n
        rw [sum_mul]
        arg 2
        ext d
        rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
    _ ≤ ∑ d ∈ S, ∑ e ∈ S,
        ((X:ℝ) * ((↑(d.gcd e):ℝ)*w M R d*w M R e) + copMass M R^2) := by
      exact sum_le_sum (fun d hd => sum_le_sum (fun e he =>
        cross A M X R d e (mem_Icc.mp hd).1 (mem_Icc.mp he).1))
    _ = (X:ℝ) * (∑ d ∈ S, ∑ e ∈ S, (↑(d.gcd e):ℝ)*w M R d*w M R e) + (R:ℝ)^2*copMass M R^2 := by
      simp [S,sum_add_distrib,← mul_sum,pow_two,mul_assoc]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (mainTerm M R) (Nat.cast_nonneg _)) _

end ProgressionSieve
#print axioms ProgressionSieve.squareBound


namespace ProgressionSieve
open Finset Nat
open SmoothWindow (H hs Hpos)

theorem largePrimes (A M X R : ℕ) (mp : 0 < M) (hr : 0 < R) :
    (↑(((Icc 1 X).filter (fun n => R < A+M*n ∧ (A+M*n).Prime)).card):ℝ) ≤
      (X:ℝ) / copMass M R + (R:ℝ)^2 := by
  let T := Icc 1 X
  let Q := T.filter (fun n => R < A+M*n ∧ (A+M*n).Prime)
  have hp := copMass_pos mp hr
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<copMass M R^2 by positivity)
  calc
    _ = ∑ n ∈ Q, score M R (A+M*n) ^ 2 := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro n hn
      obtain ⟨_,gt,pr⟩ := mem_filter.mp hn
      rw [scorePrime hr pr gt]
    _ ≤ ∑ n ∈ T, score M R (A+M*n)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ (X:ℝ)*copMass M R+(R:ℝ)^2*copMass M R^2 := squareBound A M X R
    _ = _ := by field_simp

end ProgressionSieve
#print axioms ProgressionSieve.largePrimes

namespace ProgressionSieve
open Filter Finset Real Nat
open SmoothWindow (H Hpos hs)

def good (A M X : ℕ) := (Icc 0 X).filter (fun n => (A+M*n).Prime)

theorem bound (A M X R : ℕ) (mp : 0 < M) (rp : 0 < R) :
    (M.totient:ℝ)*(good A M X).card ≤
      (M:ℝ)*((X:ℝ)/H R+(R:ℝ)^2+R+1) := by
  let Q := (Icc 1 X).filter fun n => R < A+M*n ∧ (A+M*n).Prime
  have sub : good A M X ⊆ Q ∪ Icc 0 R := by
    intro n hn
    obtain ⟨le,pr⟩ := mem_filter.mp hn
    by_cases small : n ≤ R
    · exact mem_union.mpr (Or.inr (mem_Icc.mpr ⟨Nat.zero_le _,small⟩))
    have big : R < A+M*n :=
      (lt_of_not_ge small).trans_le ((Nat.le_mul_of_pos_left n mp).trans (Nat.le_add_left _ _))
    exact mem_union.mpr (Or.inl (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,(mem_Icc.mp le).2⟩,big,pr⟩))
  have card := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc,Nat.sub_zero] at card
  have bound : ((good A M X).card:ℝ) ≤ (X:ℝ)/copMass M R + (R:ℝ)^2 + (R+1:ℝ) := by
    exact le_trans (by exact_mod_cast card : ((good A M X).card:ℝ) ≤ (Q.card:ℝ)+(R+1:ℝ))
      (add_le_add_left (largePrimes A M X R mp rp) _)
  have tp := Nat.totient_pos.mpr mp
  have hc := Hpos rp
  have low := copMass_lower M R mp
  have main : (M.totient:ℝ)*((X:ℝ)/copMass M R) ≤ (M:ℝ)*((X:ℝ)/H R) := by
    calc
      _ ≤ (M.totient:ℝ)*((X:ℝ)/((M.totient:ℝ)/M*H R)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) low)
          (by positivity)
      _ = _ := by field_simp
  have phi : (M.totient:ℝ) ≤ M := by exact_mod_cast Nat.totient_le M
  have err := mul_le_mul_of_nonneg_right phi (by positivity : 0 ≤ (R:ℝ)^2+R+1)
  exact (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans (by linarith only [main,err])
private theorem analytic (X : ℕ) (u : 2 ≤ X) (ε : ℝ) (hp : 0 < ε)
    (a : ℝ) (ha : a=1/(2+ε/2))
    (small : Real.log X ≤ ε/6*(X:ℝ)^(1-2*a)) :
    ∃ R : ℕ, 0 < R ∧ ((X:ℝ) / H R + (R:ℝ)^2 + R + 1)*Real.log X ≤ (2+ε)*X := by
  let R := ⌊(X:ℝ)^a⌋₊
  have ap : 0 < a := by rw [ha]; positivity
  have xp : 1 < (X:ℝ) := by exact_mod_cast u
  have xp' : 0 < (X:ℝ) := by linarith
  have rp : 1 ≤ R := Nat.floor_pos.mpr (Real.one_le_rpow xp.le ap.le)
  have hc : 0 < H R := Hpos rp
  have lp : 0 < Real.log X := Real.log_pos xp
  have main : (X:ℝ)/H R*Real.log X ≤ (2+ε/2)*X := by
    have le := (Real.log_le_log (show (0:ℝ)<(X:ℝ)^a by positivity)
      (Nat.lt_floor_add_one ((X:ℝ)^a)).le)
    rw [Real.log_rpow xp'] at le
    have low : a*Real.log X ≤ H R := le.trans (by
      simpa only [H,R,Nat.cast_add,Nat.cast_one] using log_add_one_le_harmonic R)
    rw [ha,one_div,inv_mul_eq_div] at low
    have h := (div_le_iff₀ (by positivity)).mp low
    rw [div_mul_eq_mul_div,div_le_iff₀ hc]
    nlinarith only [mul_le_mul_of_nonneg_left h xp'.le]
  have upper : (R:ℝ)^2 + R + 1 ≤ 3*(X:ℝ)^(2*a) := by
    have ge : 1 ≤ (R:ℝ) := by exact_mod_cast rp
    have le : (R:ℝ) ≤ (X:ℝ)^a := Nat.floor_le (by positivity)
    rw [mul_comm (2:ℝ) a, Real.rpow_mul xp'.le,Real.rpow_two]
    nlinarith
  have err : ((R:ℝ)^2 + R + 1)*Real.log X ≤ ε/2*X := by
    apply (mul_le_mul upper small lp.le (by positivity)).trans
    have eq : (X:ℝ)^(2*a)*(X:ℝ)^(1-2*a) = X := by
      rw [← Real.rpow_add xp',show 2*a+(1-2*a)=1 by ring,Real.rpow_one]
    exact le_of_eq (by linarith only [congrArg (fun z : ℝ => z*ε) eq])
  exact ⟨R,rp,by linarith only [main,err]⟩


theorem uniform {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ A M : ℕ, 0 < M →
      (M.totient:ℝ)*(good A M X).card*Real.log X ≤ (2+ε)*M*X := by
  let a := 1/(2+ε/2)
  have ap : 0 < 1-2*a := by
    rw [sub_pos,show 2*a=2/(2+ε/2) by unfold a; ring]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have lim := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop ap).bound (show 0 < ε/6 by positivity))
  filter_upwards [lim,eventually_ge_atTop 2] with X small u
  have xp : 1 < (X:ℝ) := by exact_mod_cast u
  have lp := Real.log_pos xp
  simp only [Real.norm_eq_abs,abs_of_pos lp,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] at small
  obtain ⟨R,rp,est⟩ := analytic X u ε hp a rfl small
  intro A M mp
  apply (mul_le_mul_of_nonneg_right (bound A M X R mp rp) lp.le).trans
  linarith only [mul_le_mul_of_nonneg_left est (Nat.cast_nonneg M)]

def shifts (a M T c : ℕ) := (Icc 1 T).filter fun n => n ≡ a [MOD M] ∧ (n+c).Prime

theorem shift_le (a M T c : ℕ) :
    (shifts a M T c).card ≤ (good (a%M+c) M (T/M)).card := by
  have eq (n : ℕ) (hn : n ∈ shifts a M T c) : a%M + M*(n/M) = n := by
    have e : n%M=a%M := (mem_filter.mp hn).2.1
    rw [← e,Nat.mod_add_div]
  apply card_le_card_of_injOn (fun n => n/M)
  · intro n hn
    obtain ⟨le,_,pr⟩ := mem_filter.mp hn
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.zero_le _,Nat.div_le_div_right (mem_Icc.mp le).2⟩,?_⟩
    rw [add_right_comm,eq n hn]
    exact pr
  intro n hn j hj he
  change n/M=j/M at he
  have e := eq n hn
  rw [he,eq j hj] at e
  exact e.symm

theorem brun {ε : ℝ} (hp : 0 < ε) :
    ∃ B : ℕ, ∀ a M T c : ℕ, 0 < M → B ≤ T/M →
      (M.totient:ℝ)*(shifts a M T c).card*Real.log (T/M:ℕ) ≤ (2+ε)*T := by
  obtain ⟨B,h⟩ := eventually_atTop.1 (uniform hp)
  refine ⟨max B 2,?_⟩
  intro a M T c mp high
  have ll := Real.log_nonneg (show (1 : ℝ) ≤ ((T / M : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ T/M by omega))
  have upper := h (T/M) (by omega) (a%M+c) M mp
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (shift_le a M T c)) (Nat.cast_nonneg _)) ll)
  apply upper.trans
  rw [mul_assoc,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_div_le T M)) (by positivity)

end ProgressionSieve
#print axioms ProgressionSieve.brun
