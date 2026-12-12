import SmoothBound

namespace CoverCRT
open Finset Nat
open SmoothWindow (H hs Hpos)

private theorem shift_le (m x : ℕ) (hm : 0 < m) :
    ((range m).filter fun a => (a+x).Coprime m).card ≤ m.totient := by
  rw [Nat.totient_eq_card_coprime]
  apply Finset.card_le_card_of_injOn (fun a => (a+x)%m)
  · intro a ha
    obtain ⟨_,c⟩ := mem_filter.mp ha
    have eq : (a+x)%m ≡ a+x [MOD m] := by simp [Nat.ModEq]
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), Nat.coprime_comm.mpr (eq.gcd_eq.trans c)⟩
  · intro a ha b hb eq
    have e : a+x ≡ b+x [MOD m] := eq
    exact (e.add_right_cancel' x).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)

def left (D : Finset ℕ) (m a : ℕ) := D.filter (fun x => (a+x).Coprime m)

private theorem few (D : Finset ℕ) (m : ℕ) (hm : 0 < m) :
    ∃ a : ℕ, m*(left D m a).card ≤ D.card*m.totient := by
  have bound : ∑ a ∈ range m, (left D m a).card ≤ D.card*m.totient := by
    calc
      _ = ∑ x ∈ D, ((range m).filter fun a => (a+x).Coprime m).card := by
        have count (f : ℕ → Prop) [DecidablePred f] (u : Finset ℕ) :
            (u.filter f).card = ∑ i ∈ u, if f i then 1 else 0 := by
          simpa only [Nat.cast_id] using Finset.natCast_card_filter (R:=ℕ) f u
        simp only [left,count]
        rw [sum_comm]
      _ ≤ ∑ _x ∈ D, m.totient := sum_le_sum (fun x _ => shift_le m x hm)
      _ = _ := by simp
  by_contra! h
  have c := sum_lt_sum_of_nonempty (show (range m).Nonempty from ⟨0,mem_range.mpr hm⟩)
    (fun a _ => h a)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at c
  exact c.not_ge (Nat.mul_le_mul_left m bound)

theorem fewSmooth (D : Finset ℕ) (N : ℕ) (hn : 0 < N) :
    ∃ a : ℕ, (65/48*H N - 97/48) * (↑((left D ((N.factorial^4)^2) a).card):ℝ) ≤ D.card := by
  let M := (N.factorial^4)^2
  have pm : 0 < M := pow_pos (pow_pos (factorial_pos N) _) _
  obtain ⟨a,ok⟩ := few D M pm
  have pos : 0 < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr pm
  refine ⟨a,?_⟩
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc,mul_comm _ (D.card:ℝ)]
  calc
    _ ≤ (M:ℝ)*(↑((left D M a).card):ℝ) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (SmoothWindow.fourth N hn) pos.le).trans
        (SmoothWindow.density N)) (by positivity)
    _ ≤ (D.card:ℝ)*M.totient := by exact_mod_cast ok

private theorem extend (U : Finset ℕ) (Z : ℕ) (P : Finset ℕ) (a m : ℕ)
    (pm : 0 < m) (large : U.card ≤ P.card)
    (ok : ∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ m.Coprime p) :
    ∃ b M : ℕ, 0 < M ∧ m ∣ M ∧ M ≤ m*Z^U.card ∧
      ∀ n : ℕ, n ≡ b [MOD M] → n ≡ a [MOD m] ∧ ∀ x ∈ U, ¬ (n+x).Coprime M := by
  induction U using Finset.induction_on generalizing a m P with
  | empty => exact ⟨a,m,pm,dvd_refl _,by simp,fun _ e => ⟨e,by simp⟩⟩
  | @insert x U hx ih =>
    rw [card_insert_of_notMem hx] at large ⊢
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨pr,le,cp⟩ := ok p hp
    obtain ⟨c,ca,cm⟩ := Nat.chineseRemainder cp a (p-x%p)
    have more : U.card ≤ (P.erase p).card := by
      rw [card_erase_of_mem hp]
      omega
    have remain (q : ℕ) (hq : q ∈ P.erase p) : q.Prime ∧ q ≤ Z ∧ (m*p).Coprime q := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hq
      obtain ⟨qp,lq,cq⟩ := ok q mem
      exact ⟨qp,lq,Nat.coprime_mul_iff_left.mpr ⟨cq,(Nat.coprime_primes pr qp).mpr ne.symm⟩⟩
    obtain ⟨b,M,hM,dv,sz,good⟩ := ih (P.erase p) c (m*p) (Nat.mul_pos pm pr.pos) more remain
    refine ⟨b,M,hM,(dvd_mul_right m p).trans dv,?_,?_⟩
    · rw [pow_succ',← mul_assoc]
      exact sz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m le))
    intro n e
    obtain ⟨nc,old⟩ := good n e
    refine ⟨(nc.of_dvd (dvd_mul_right m p)).trans ca,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · have h := ((nc.of_dvd (dvd_mul_left p m)).trans cm).add_right y
      have z : p ∣ p-y%p+y := by
        have r := Nat.mod_lt y pr.pos
        have e := Nat.mod_add_div y p
        exact ⟨y/p+1,by rw [mul_add,mul_one];omega⟩
      exact Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p,pr,(h.dvd_iff (dvd_refl _)).mpr z,(dvd_mul_left p m).trans dv⟩
    exact old y hy

theorem cover (D : Finset ℕ) (N Z : ℕ) (hn : 0 < N)
    (enough : N+D.card ≤ Z.primeCounting) :
    ∃ a M r : ℕ, 0 < M ∧ M ≤ (N.factorial^4)^2*Z^r ∧
      (65/48*H N - 97/48)*(r:ℝ) ≤ D.card ∧
      ∀ n : ℕ, n ≡ a [MOD M] → ∀ x ∈ D, ¬ (n+x).Coprime M := by
  let m := (N.factorial^4)^2
  have pm : 0 < m := pow_pos (pow_pos (factorial_pos N) _) _
  obtain ⟨a,small⟩ := fewSmooth D N hn
  let P := Z.primesLE \ Icc 1 N
  have sz : (left D m a).card ≤ P.card := by
    apply (card_filter_le _ _).trans
    have le := le_card_sdiff (Icc 1 N) Z.primesLE
    rw [Nat.primesLE_card_eq_primeCounting,Nat.card_Icc,Nat.add_sub_cancel] at le
    unfold P
    omega
  have ok (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ Z ∧ m.Coprime p := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp mem
    refine ⟨pr,le,(pr.coprime_iff_not_dvd.mpr ?_).symm⟩
    intro d
    have dvd : p ∣ N.factorial^4 := pr.dvd_of_dvd_pow d
    exact out (mem_Icc.mpr ⟨pr.pos,pr.dvd_factorial.mp (pr.dvd_of_dvd_pow dvd)⟩)
  obtain ⟨b,M,pos,dv,up,g⟩ := extend (left D m a) Z P a m pm sz ok
  refine ⟨b,M,(left D m a).card,pos,up,small,?_⟩
  intro n e x hx cp
  obtain ⟨na,all⟩ := g n e
  have first := cp.coprime_dvd_right dv
  exact all x (mem_filter.mpr ⟨hx,(na.symm.add_right x).gcd_eq.trans first⟩) cp

theorem witness (D : Finset ℕ) (b X a M : ℕ) (hm : 0 < M) (small : 3*M ≤ X)
    (all : ∀ n : ℕ, n ≡ a [MOD M] → ∀ x ∈ D, ¬ (n+x).Coprime M) :
    ∃ n : ℕ, b < n ∧ n ≤ b+X ∧ ∀ x ∈ D, ¬ (n+x).Prime := by
  let n := M*(b/M)+2*M+a%M
  have e := Nat.mod_add_div b M
  have l := Nat.mod_lt b hm
  have u := Nat.mod_lt a hm
  have mod : n ≡ a [MOD M] := by simp [Nat.ModEq,n,Nat.add_mod]
  have high : b < n ∧ n ≤ b+X ∧ M < n := by unfold n;omega
  refine ⟨n,high.1,high.2.1,?_⟩
  intro x hx pr
  exact all n mod x hx (pr.coprime_iff_not_dvd.mpr (fun f => (Nat.le_of_dvd hm f).not_gt (by omega)))

end CoverCRT
#print axioms CoverCRT.cover
#print axioms CoverCRT.witness
namespace CoverCRT
open Filter Real
open SmoothWindow (H hs Hpos)

theorem smallLog {b A : ℝ} (hb : 0 < b) (ha : 0 < A) :
    ∀ᶠ u : ℝ in atTop, Real.log u ≤ A*u^b := by
  filter_upwards [(isLittleO_log_rpow_atTop hb).bound ha,eventually_gt_atTop 1] with u sm big
  simpa only [Real.norm_eq_abs,abs_of_pos (Real.log_pos big),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ u) b)] using sm

theorem reserve {b c : ℝ} (hb : 1 < b) (hc : 0 < c) :
    ∀ᶠ u : ℝ in atTop, (1+c)*u ≤ (↑(Nat.primeCounting ⌊u^b⌋₊):ℝ) := by
  have two := Real.log_pos (by norm_num : (1:ℝ)<2)
  have bp : 0 < b := by linarith
  have den : 0 < (2+c)*b := by positivity
  filter_upwards [smallLog (sub_pos.mpr hb) (show 0 < (Real.log 2/2)/((2+c)*b) by positivity),
    eventually_gt_atTop 1,eventually_ge_atTop ((Real.log 2+Real.log 3)/(Real.log 2/2))]
    with u sm high big
  have up : 0 < u := by linarith
  have yh : u ≤ u^b := by simpa using Real.rpow_le_rpow_of_exponent_le high.le hb.le
  have yl := high.trans_le yh
  have ly := Real.log_pos high
  have bound : (2+c)*b*Real.log u*u ≤ Real.log 2/2*u^b := by
    have le := (le_div_iff₀ den).mp (show Real.log u ≤ (Real.log 2/2)*u^(b-1)/((2+c)*b) by
      convert sm using 1;ring)
    have m := mul_le_mul_of_nonneg_right le up.le
    rw [mul_assoc (Real.log 2/2),← Real.rpow_add_one up.ne',sub_add_cancel] at m
    linarith only [m]
  have constant : Real.log 2 + Real.log 3 ≤ Real.log 2/2*u^b := by
    have := (div_le_iff₀ (by positivity : 0 < Real.log 2/2)).mp big
    linarith only [this,mul_le_mul_of_nonneg_left yh (by positivity : 0 ≤ Real.log 2/2)]
  have l3 : Real.log (u^b+2) ≤ Real.log 3 + b*Real.log u := by
    rw [← Real.log_rpow up,← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  apply le_trans _ (Chebyshev.pi_ge' yl)
  apply (le_div_iff₀ (Real.log_pos yl)).mpr
  rw [Real.log_rpow up]
  linarith only [bound,constant,l3,mul_le_mul_of_nonneg_left high.le (mul_pos bp ly).le]

theorem initial {a E : ℝ} (ha : a < 1) (he : 0 < E) :
    ∀ᶠ u : ℝ in atTop, Real.log 3 + 8*u^a*Real.log u ≤ E*u := by
  filter_upwards [smallLog (sub_pos.mpr ha) (show 0 < E/16 by positivity),
    eventually_gt_atTop 1,eventually_ge_atTop (Real.log 3/(E/2))] with u sm big high
  have up : 0 < u := by linarith
  have c := (div_le_iff₀ (by positivity : 0 < E/2)).mp high
  have eq : u^a*u^(1-a)=u := by rw [← Real.rpow_add up,show a+(1-a)=1 by ring,Real.rpow_one]
  have step : 8*u^a*Real.log u ≤ E/2*u := by
    apply (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ 8*u^a)).trans
    exact le_of_eq (by linarith only [congrArg (fun z : ℝ => E*z) eq])
  linarith

theorem harmonicCost {a d : ℝ} (ha : 0 < a) (hd : d < 65/48*a) :
    ∀ᶠ u : ℝ in atTop, d*Real.log u ≤ 65/48*H ⌊u^a⌋₊ - 97/48 := by
  filter_upwards [eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop ((97/48)/(65/48*a-d)))] with u big high
  have up : 0 < u := by linarith
  have le := Real.log_le_log (show (0:ℝ)<u^a by positivity) (Nat.lt_floor_add_one (u^a)).le
  rw [Real.log_rpow up] at le
  have next : Real.log (↑⌊u^a⌋₊+1) ≤ H ⌊u^a⌋₊ := by
    simpa only [H,Nat.cast_add,Nat.cast_one] using log_add_one_le_harmonic ⌊u^a⌋₊
  linarith only [le,next,(div_le_iff₀ (sub_pos.mpr hd)).mp high]

end CoverCRT
