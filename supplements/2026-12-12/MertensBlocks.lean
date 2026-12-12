import MertensLimit
import CoverMechanism

namespace MertensBlocks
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
    ∃ a : ℕ, (Primorial.E N 0) * (↑((left D ((N.factorial^4)^2) a).card):ℝ) ≤ D.card := by
  let M := (N.factorial^4)^2
  have pm : 0 < M := pow_pos (pow_pos (factorial_pos N) _) _
  obtain ⟨a,ok⟩ := few D M pm
  have pos : 0 < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr pm
  refine ⟨a,?_⟩
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc,mul_comm _ (D.card:ℝ)]
  calc
    _ ≤ (M:ℝ)*(↑((left D M a).card):ℝ) :=
      mul_le_mul_of_nonneg_right (Primorial.ratio N).le (by positivity)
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
      (Primorial.E N 0)*(r:ℝ) ≤ D.card ∧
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


open CoverCRT (reserve initial witness)
open Filter Real

private theorem modsize {u a b : ℝ} (up : 1 < u) (ap : 0 < a) (al : a < 1)
    (bp : 1 < b) (M r : ℕ) (pm : 0 < M)
    (bound : M ≤ (⌊u^a⌋₊.factorial^4)^2 * ⌊u^b⌋₊^r) :
    Real.log M ≤ 8*u^a*Real.log u + (r:ℝ)*(b*Real.log u) := by
  let N := ⌊u^a⌋₊
  let Z := ⌊u^b⌋₊
  have pos : 0 < u := by linarith
  have lp := Real.log_pos up
  have np : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow up.le ap.le)
  have zp : 0 < Z := Nat.floor_pos.mpr (Real.one_le_rpow up.le (by linarith))
  have small : (N:ℝ) ≤ u^a := Nat.floor_le (by positivity)
  have top : (N:ℝ) ≤ u :=
    small.trans (by simpa using Real.rpow_le_rpow_of_exponent_le up.le al.le)
  have z : Real.log Z ≤ b*Real.log u := by
    rw [← Real.log_rpow pos]
    exact Real.log_le_log (by positivity) (Nat.floor_le (by positivity))
  have fac : Real.log N.factorial ≤ u^a*Real.log u := by
    have le : (N.factorial:ℝ) ≤ u^N := by
      exact (show (N.factorial:ℝ) ≤ (N:ℝ)^N by exact_mod_cast Nat.factorial_le_pow N).trans
        (pow_le_pow_left₀ (by positivity) top _)
    have h := Real.log_le_log (show (0:ℝ)<N.factorial by exact_mod_cast factorial_pos N) le
    rw [Real.log_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right small lp.le)
  have ok : (M:ℝ) ≤ ((N.factorial:ℝ)^4)^2*(Z:ℝ)^r := by exact_mod_cast bound
  have fp := factorial_pos N
  apply (Real.log_le_log (by positivity) ok).trans
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  norm_num
  linarith only [fac,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg r)]

theorem coverLength {c : ℝ} (cp : 0 < c) (lt : c < Real.exp Real.eulerMascheroniConstant) :
    ∀ᶠ X : ℕ in atTop, ∀ (D : Finset ℕ), (D.card:ℝ) ≤ c*Real.log X →
      ∀ y : ℕ, ∃ n : ℕ, y < n ∧ n ≤ y+X ∧ ∀ x ∈ D, ¬ (n+x).Prime := by
  obtain ⟨G,cg,gamma⟩ := exists_between lt
  have gp := cp.trans cg
  obtain ⟨d,cd,dh⟩ := exists_between cg
  have dp := cp.trans cd
  obtain ⟨a,da,al⟩ := exists_between (show d/G < (1:ℝ) from (div_lt_one gp).mpr dh)
  have ap : 0 < a := lt_trans (by positivity) da
  have ad : d < G*a := by linarith only [(div_lt_iff₀ gp).mp da]
  obtain ⟨b,bp,bd⟩ := exists_between ((one_lt_div cp).mpr cd)
  have bc := (lt_div_iff₀ cp).mp bd
  have ep : 0 < 1-b*c/d := sub_pos.mpr ((div_lt_one dp).mpr bc)
  have tend : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun u : ℝ => ⌊u^a⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop ap)
  filter_upwards [tend.eventually (eventually_gt_atTop 1),tend.eventually (reserve bp cp),
    tend.eventually (initial al ep),tend.eventually (lim.eventually (Primorial.eventual gamma)),eventually_ge_atTop 2]
    with X big many first cost xp
  intro D sz y
  let u := Real.log X
  let N := ⌊u^a⌋₊
  let Z := ⌊u^b⌋₊
  have up : 1 < u := big
  have pos : 0 < u := by linarith
  have np : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow up.le ap.le)
  have top : (N:ℝ) ≤ u := (Nat.floor_le (show 0 ≤ u^a by positivity)).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le up.le al.le)
  have key : d*Real.log u ≤ Primorial.E N 0 := by
    apply le_trans _ cost
    have le := Real.log_le_log (show (0:ℝ) < u^a by positivity) (Nat.lt_floor_add_one (u^a)).le
    rw [Real.log_rpow pos] at le
    simp only [Nat.cast_add,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_right ad.le (Real.log_pos up).le).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left le gp.le)
  have enough : N+D.card ≤ Z.primeCounting := by
    have step : (N:ℝ)+(D.card:ℝ) ≤ (1+c)*u := by
      change (D.card:ℝ) ≤ c*u at sz
      linarith only [top,sz]
    have e : (N:ℝ)+(D.card:ℝ) ≤ (Z.primeCounting:ℝ) := step.trans many
    exact_mod_cast e
  obtain ⟨a₀,M,r,pm,bound,rem,good⟩ := cover D N Z np enough
  apply witness D y X a₀ M pm _ good
  have upper := modsize (a:=a) (b:=b) up ap al bp M r pm bound
  have second : (r:ℝ)*(b*Real.log u) ≤ b*c/d*u := by
    have small : d*Real.log u*(r:ℝ) ≤ c*u :=
      ((mul_le_mul_of_nonneg_right key (Nat.cast_nonneg r)).trans rem).trans sz
    rw [div_mul_eq_mul_div,le_div_iff₀ dp]
    linarith only [mul_le_mul_of_nonneg_left small (show 0 ≤ b by linarith)]
  have log : Real.log ((3:ℝ)*M) ≤ Real.log X := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    change Real.log 3 + Real.log M ≤ u
    change Real.log 3 + 8*u^a*Real.log u ≤ (1-b*c/d)*u at first
    linarith only [first,upper,second]
  have e := (Real.log_le_log_iff (by positivity) (by positivity)).mp log
  exact_mod_cast e

theorem longBlocks {c : ℝ} (cp : 0 < c) (lt : c < Real.exp Real.eulerMascheroniConstant) :
    ∀ᶠ X : ℕ in atTop, ∀ b K L : ℕ, (K:ℝ)*L ≤ c*Real.log X →
      ∃ n : ℕ, b < n ∧ n ≤ b+X ∧ ∀ h < L, ∀ k, 1 ≤ k → k ≤ K →
        ¬ (n+h+SafeWindows.S k).Prime := by
  filter_upwards [coverLength cp lt] with X result
  intro b K L cap
  let D := (Icc 1 K ×ˢ range L).image (fun x => x.2+SafeWindows.S x.1)
  have bd : D.card ≤ K*L := by
    apply card_image_le.trans
    simp
  obtain ⟨n,lo,hi,no⟩ := result D ((show (D.card:ℝ) ≤ (K:ℝ)*L by exact_mod_cast bd).trans cap) b
  refine ⟨n,lo,hi,?_⟩
  intro h hh k lk uk
  rw [add_assoc]
  exact no _ (mem_image.mpr ⟨(k,h),mem_product.mpr ⟨mem_Icc.mpr ⟨lk,uk⟩,mem_range.mpr hh⟩,rfl⟩)

end MertensBlocks
#print axioms MertensBlocks.coverLength
#print axioms MertensBlocks.longBlocks
