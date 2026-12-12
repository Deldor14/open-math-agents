import SieveKernel

namespace IntervalSieve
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

noncomputable def term (R d n : ℕ) := if d ∣ n then (d:ℝ)*w R d else 0
noncomputable def score (R n : ℕ) := ∑ d ∈ Icc 1 R, term R d n

theorem scorePrime {R n : ℕ} (hr : 0 < R) (pr : n.Prime) (le : R < n) :
    score R n = H R := by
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

theorem cross (b X R d e : ℕ) (dp : 0 < d) (ep : 0 < e) :
    ∑ n ∈ Icc (b+1) (b+X), term R d n * term R e n ≤
      (X:ℝ) * ((↑(d.gcd e):ℝ)*w R d*w R e) + H R^2 := by
  let L := d.lcm e
  let C := ((Icc (b+1) (b+X)).filter (fun n => L ∣ n)).card
  have lp : 0 < L := Nat.lcm_pos dp ep
  have count : ∑ n ∈ Icc (b+1) (b+X), term R d n * term R e n =
      (C:ℝ) * (((d:ℝ)*w R d)*((e:ℝ)*w R e)) := by
    change _ = (↑(((Icc (b+1) (b+X)).filter (fun n => L ∣ n)).card):ℝ) * _
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    apply sum_congr rfl
    intro n _
    simp only [term,L,Nat.lcm_dvd_iff]
    split_ifs <;> simp_all
  have de : (↑(d.gcd e):ℝ)*L=(d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
  have dev : |(C:ℝ)*L-X| ≤ L := deviation b X L lp
  have dif : ((C:ℝ)*L-X)*(((d:ℝ)*w R d)*((e:ℝ)*w R e)) ≤ (L:ℝ) * H R^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul dev
      (mul_le_mul (smallWeights R d dp) (smallWeights R e ep) (abs_nonneg _)
        (by rw [hs]; exact sum_nonneg (fun _ _ => by positivity)))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Nat.cast_nonneg _)
  rw [count]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<L by exact_mod_cast lp)
  linarith only [dif,congrArg (fun z : ℝ => z*X*w R d*w R e) de]

theorem squareBound (b X R : ℕ) :
    ∑ n ∈ Icc (b+1) (b+X), score R n ^ 2 ≤
      (X:ℝ) * H R + (R:ℝ)^2*H R^2 := by
  let T := Icc (b+1) (b+X)
  let S := Icc 1 R
  calc
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ n ∈ T, term R d n*term R e n := by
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
        ((X:ℝ) * ((↑(d.gcd e):ℝ)*w R d*w R e) + H R^2) := by
      exact sum_le_sum (fun d hd => sum_le_sum (fun e he =>
        cross b X R d e (mem_Icc.mp hd).1 (mem_Icc.mp he).1))
    _ = (X:ℝ) * (∑ d ∈ S, ∑ e ∈ S, (↑(d.gcd e):ℝ)*w R d*w R e) + (R:ℝ)^2*H R^2 := by
      simp [S,sum_add_distrib,← mul_sum,pow_two,mul_assoc]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (mainTerm R) (Nat.cast_nonneg _)) _

end IntervalSieve
#print axioms IntervalSieve.squareBound


namespace IntervalSieve
open Finset Nat
open SmoothWindow (H hs Hpos)

theorem largePrimes (b X R : ℕ) (hr : 0 < R) :
    (↑(((Icc (b+1) (b+X)).filter (fun n => R < n ∧ n.Prime)).card):ℝ) ≤
      (X:ℝ) / H R + (R:ℝ)^2 := by
  let T := Icc (b+1) (b+X)
  let A := T.filter (fun n => R < n ∧ n.Prime)
  have hp := Hpos hr
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<H R^2 by positivity)
  calc
    _ = ∑ n ∈ A, score R n ^ 2 := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro n hn
      obtain ⟨_,gt,pr⟩ := mem_filter.mp hn
      rw [scorePrime hr pr gt]
    _ ≤ ∑ n ∈ T, score R n^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ (X:ℝ)*H R+(R:ℝ)^2*H R^2 := squareBound b X R
    _ = _ := by field_simp

theorem singleShift (b X R c : ℕ) (hr : 0 < R) :
    (↑(((Icc (b+1) (b+X)).filter (fun n => (n+c).Prime)).card):ℝ) ≤
      (X:ℝ) / H R + (R:ℝ)^2 + R := by
  let T := Icc (b+1) (b+X)
  let A := (Icc (b+c+1) (b+c+X)).filter (fun n => R < n ∧ n.Prime)
  have le : (T.filter (fun n => (n+c).Prime)).card ≤ (A ∪ Icc 1 R).card := by
    apply Finset.card_le_card_of_injOn (fun n => n+c)
    · intro n hn
      obtain ⟨mem,pr⟩ := mem_filter.mp hn
      obtain ⟨lo,hi⟩ := mem_Icc.mp mem
      change n+c ∈ A ∪ Icc 1 R
      by_cases gt : R < n+c
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,gt,pr⟩))
      exact mem_union.mpr (Or.inr (mem_Icc.mpr ⟨by omega,by omega⟩))
    exact fun _ _ _ _ e => Nat.add_right_cancel e
  have est := le.trans (card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at est
  exact (show (↑((T.filter (fun n => (n+c).Prime)).card):ℝ) ≤ (A.card:ℝ)+R by
    exact_mod_cast est).trans (add_le_add_left (largePrimes (b+c) X R hr) _)

def successful (s : ℕ → ℕ) (b X K : ℕ) :=
  (Icc 1 K).biUnion (fun k => (Icc (b+1) (b+X)).filter (fun n => (n+s k).Prime))

theorem anySequence (s : ℕ → ℕ) (b X K R : ℕ) (hr : 0 < R) :
    (↑((successful s b X K).card):ℝ) ≤
      (K:ℝ)*((X:ℝ) / H R + (R:ℝ)^2 + R) := by
  let f := fun k => (Icc (b+1) (b+X)).filter (fun n => (n+s k).Prime)
  calc
    _ ≤ ∑ k ∈ Icc 1 K, ((f k).card:ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s:=Icc 1 K) (t:=f))
    _ ≤ ∑ _k ∈ Icc 1 K, ((X:ℝ) / H R + (R:ℝ)^2 + R) :=
      sum_le_sum (fun k _ => singleShift b X R (s k) hr)
    _ = _ := by simp; ring

end IntervalSieve
#print axioms IntervalSieve.anySequence


namespace IntervalSieve
open Finset Nat Filter Real
open SmoothWindow (H hs Hpos)

private theorem analytic (X : ℕ) (u : 2 ≤ X) (ε : ℝ) (hp : 0 < ε)
    (a : ℝ) (ha : a=1/(2+ε/2))
    (small : Real.log X ≤ ε/4*(X:ℝ)^(1-2*a)) :
    ∃ R : ℕ, 0 < R ∧ ((X:ℝ) / H R + (R:ℝ)^2 + R)*Real.log X ≤ (2+ε)*X := by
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
  have upper : (R:ℝ)^2 + R ≤ 2*(X:ℝ)^(2*a) := by
    have ge : 1 ≤ (R:ℝ) := by exact_mod_cast rp
    have le : (R:ℝ) ≤ (X:ℝ)^a := Nat.floor_le (by positivity)
    rw [mul_comm (2:ℝ) a, Real.rpow_mul xp'.le,Real.rpow_two]
    nlinarith
  have err : ((R:ℝ)^2 + R)*Real.log X ≤ ε/2*X := by
    apply (mul_le_mul upper small lp.le (by positivity)).trans
    have eq : (X:ℝ)^(2*a)*(X:ℝ)^(1-2*a) = X := by
      rw [← Real.rpow_add xp',show 2*a+(1-2*a)=1 by ring,Real.rpow_one]
    exact le_of_eq (by linarith only [congrArg (fun z : ℝ => z*ε) eq])
  exact ⟨R,rp,by linarith only [main,err]⟩

/-- Uniform in the start of the interval, the offsets, and the number of tests. -/
theorem uniform {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (s : ℕ → ℕ) (b K : ℕ),
      (↑((successful s b X K).card):ℝ)*Real.log X ≤ (2+ε)*K*X := by
  let a := 1/(2+ε/2)
  have ap : 0 < 1-2*a := by
    rw [sub_pos,show 2*a=2/(2+ε/2) by unfold a; ring]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have lim := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop ap).bound (show 0 < ε/4 by positivity))
  filter_upwards [lim,eventually_ge_atTop 2] with X small u
  have xp : 1 < (X:ℝ) := by exact_mod_cast u
  have lp := Real.log_pos xp
  simp only [Real.norm_eq_abs,abs_of_pos lp,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] at small
  obtain ⟨R,rp,est⟩ := analytic X u ε hp a rfl small
  intro s b K
  apply (mul_le_mul_of_nonneg_right (anySequence s b X K R rp) lp.le).trans
  linarith only [mul_le_mul_of_nonneg_left est (Nat.cast_nonneg K)]

end IntervalSieve
#print axioms IntervalSieve.uniform
