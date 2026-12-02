import RothContactDilations

open Finset Erdos142DyadicContactGaps Erdos142ContactDilations
namespace Erdos142ShiftedContactGain

/-- Count a buffered endpoint gain, allowing the left witness to precede
the actual interval under study. The loss is at most that left shift. -/
theorem shifted {a : ℝ} {X M Y B : ℕ} (ha : 0≤a ∧ a≤1) (hx : 0<X)
    (xm : X≤M) (mb : M≤B) (xy : X≤Y) (yb : Y≤B) (pos : 0≤charge a X) :
    min ((B-Y:ℕ):ℝ) (charge a X*((rothNumberNat Y:ℝ)-rothNumberNat X)) ≤
      certified a M B+((M-X:ℕ):ℝ) := by
  classical
  have incl : (Ioc X B).filter (fun n => ¬Near a n) ⊆
      (Ioc M B).filter (fun n => ¬Near a n) ∪ Ioc X M := by
    intro n hn
    obtain ⟨win,test⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ioc.mp win
    by_cases small : n≤M
    · exact mem_union_right _ (mem_Ioc.mpr ⟨lo,small⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hi⟩,test⟩)
  have size := (card_le_card incl).trans (card_union_le _ _)
  rw [Nat.card_Ioc] at size
  change certified a X B ≤ certified a M B+(M-X) at size
  apply le_trans _ (show (certified a X B:ℝ) ≤ certified a M B+((M-X:ℕ):ℝ) by exact_mod_cast size)
  obtain ⟨g,fg,good,charged⟩ := tail_charge ha hx (xm.trans mb)
  by_cases far : B-Y≤g
  · exact (min_le_left _ _).trans (by exact_mod_cast far.trans good)
  · have rank : (rothNumberNat Y:ℝ) ≤ rothNumberNat (B-g) := by
      exact_mod_cast rothNumberNat.mono (show Y≤B-g by omega)
    apply (min_le_right _ _).trans
    nlinarith only [mul_le_mul_of_nonneg_left rank pos,charged,Nat.cast_nonneg g (α:=ℝ)]

theorem shifted_gain {q X M Y B l : ℕ} (hq : 0<q) (hx : 0<X)
    (xm : X≤M) (mb : M≤B) (xy : X≤Y) (yb : Y≤B) (rank : 1≤rothNumberNat X)
    (sparse : 4*rothNumberNat X≤X) (gain : (q+1)*rothNumberNat X ≤ q*rothNumberNat Y)
    (left : 2*q*(M-X+l) ≤ X) (right : M-X+l ≤ B-Y) :
    l ≤ certified (1/16) M B := by
  let P := charge (1/16) X
  have half : (X:ℝ) ≤ 2*P*rothNumberNat X := charge_half rank sparse
  have rp : (0:ℝ)<rothNumberNat X := by exact_mod_cast (show 0<rothNumberNat X by omega)
  have pp : 0≤P := by
    by_contra! h
    nlinarith only [half,mul_neg_of_neg_of_pos h rp,Nat.cast_nonneg X (α:=ℝ)]
  have step : ((q:ℝ)+1)*rothNumberNat X ≤ q*rothNumberNat Y := by exact_mod_cast gain
  have small : 2*(q:ℝ)*(((M-X:ℕ):ℝ)+l) ≤ X := by exact_mod_cast left
  have cq : 0<2*(q:ℝ) := by positivity
  have enough : ((M-X:ℕ):ℝ)+l ≤ P*((rothNumberNat Y:ℝ)-rothNumberNat X) := by
    apply le_of_mul_le_mul_left _ cq
    nlinarith only [mul_le_mul_of_nonneg_left step pp,half,small]
  have z := shifted (a:=1/16) (by norm_num) hx xm mb xy yb pp
  have fit : ((M-X:ℕ):ℝ)+l ≤ ((B-Y:ℕ):ℝ) := by exact_mod_cast right
  have bound := (le_min fit enough).trans z
  exact_mod_cast (show (l:ℝ) ≤ certified (1/16) M B by linarith only [bound])

/-- A common dilation at least 3/2 permits a two-l shift to buy three-l
of buffer at the right boundary. The cost is linear in q. -/
theorem fixed_floor {u v q M l : ℕ} (hv : 0<v) (ratio : 3*v≤2*u) (hq : 0<q)
    (room : (6*q+2)*l ≤ M) (hx : 0<M-2*l)
    (rank : 1≤rothNumberNat (M-2*l)) (sparse : 4*rothNumberNat (M-2*l) ≤ M-2*l)
    (gain : (q+1)*rothNumberNat (M-2*l) ≤ q*rothNumberNat (u*(M-2*l)/v)) :
    l ≤ certified (1/16) M (u*M/v) := by
  let X := M-2*l
  have cut : X+2*l=M := by dsimp [X]; omega
  have uv : v≤u := by omega
  have expand (t : ℕ) : t≤u*t/v := (Nat.le_div_iff_mul_le hv).mpr
    (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right t uv)
  have extra : 3*l≤u*(2*l)/v := (Nat.le_div_iff_mul_le hv).mpr
    (by nlinarith only [Nat.mul_le_mul_right l ratio])
  have sum : (u*X)/v+(u*(2*l))/v ≤ (u*X+u*(2*l))/v := Nat.div_add_div_le_add_div
  have len : u*X + u*(2*l) = u*M := by rw [← Nat.mul_add,cut]
  rw [len] at sum
  have xM : M-X=2*l := by omega
  have lim : 2*q*(M-X+l) ≤ X := by
    rw [xM]; nlinarith only [room,cut]
  exact shifted_gain hq hx (by omega : X≤M) (expand M) (expand X)
    (by omega) rank sparse gain lim (by omega)

open Erdos142TunedNumeric in
theorem tuned {n l : ℕ} (room : (6*D+2)*l ≤ n) (hn : A ≤ n-2*l)
    (rank : 1≤rothNumberNat (n-2*l)) (sparse : 4*rothNumberNat (n-2*l)≤n-2*l) :
    l ≤ certified (1/16) n ((B+1)*n/A) := by
  have a : 0<A := by decide +kernel
  exact fixed_floor a (by decide +kernel : 3*A≤2*(B+1)) (by decide +kernel : 0<D)
    room (by omega) rank sparse (Erdos142TunedRoth.nearby_floor_growth _ hn)


/-- A fixed rational lower estimate on the asymptotic price per rank
increment. Both size hypotheses are eventual by Roth and two-copy gluing. -/
theorem charge_milli {n : ℕ} (rank : 1000≤rothNumberNat n) (sparse : 10000*rothNumberNat n≤n) :
    937*(n:ℝ) ≤ 1000*charge (1/16) n*rothNumberNat n := by
  let r : ℝ := rothNumberNat n
  have hr : 1000≤r := by dsimp [r]; exact_mod_cast rank
  have sr : 10000*r≤n := by dsimp [r]; exact_mod_cast sparse
  have den : 0<(r+1/16)^2 := sq_pos_of_pos (by linarith)
  have sq := mul_self_le_mul_self (show (0:ℝ)≤r+1/16 by linarith)
    (show r+1/16≤(16001/16000:ℝ)*r by linarith)
  have cmp : (9371/10000:ℝ)*n*(r+1/16)^2 ≤ n*(1-1/16)*r*r := by
    nlinarith only [mul_le_mul_of_nonneg_left sq (show 0≤(9371/10000:ℝ)*n by positivity),
      mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) (sq_nonneg r)]
  have frac : (9371/10000:ℝ)*n ≤ n*(1-1/16)*r/(r+1/16)^2*r := by
    rw [div_mul_eq_mul_div (n*(1-1/16)*r) _ r]
    exact (le_div_iff₀ den).mpr cmp
  change 937*(n:ℝ) ≤ 1000*((n:ℝ)*(1-1/16)*r/(r+1/16)^2-1)*r
  linarith only [frac,sr]

private theorem at_shift {X M Y B q l : ℕ} (hx : 0<X) (xm : X≤M) (mb : M≤B)
    (xy : X≤Y) (yb : Y≤B) (hq : 0<q) (rank : 1000≤rothNumberNat X)
    (sparse : 10000*rothNumberNat X≤X) (gain : (q+1)*rothNumberNat X ≤ q*rothNumberNat Y)
    (budget : 1000*q*(M-X+l) ≤ 937*X) (space : M-X+l ≤ B-Y) :
    l≤certified (1/16) M B := by
  let P := charge (1/16) X
  have price := charge_milli rank sparse
  change 937*(X:ℝ) ≤ 1000*P*rothNumberNat X at price
  have rp : (0:ℝ) < rothNumberNat X := by exact_mod_cast (show 0<rothNumberNat X by omega)
  have pp : 0≤P := by
    by_contra! h
    nlinarith only [price,mul_neg_of_neg_of_pos h rp,Nat.cast_nonneg X (α:=ℝ)]
  have gain' : ((q:ℝ)+1)*rothNumberNat X ≤ q*rothNumberNat Y := by exact_mod_cast gain
  have cost : 1000*(q:ℝ)*(((M-X:ℕ):ℝ)+l) ≤ 937*X := by exact_mod_cast budget
  have enough : ((M-X:ℕ):ℝ)+l ≤ P*((rothNumberNat Y:ℝ)-rothNumberNat X) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<1000*q by positivity)
    nlinarith only [price,cost,mul_le_mul_of_nonneg_left gain' pp]
  have z := shifted (a:=1/16) (by norm_num) hx xm mb xy yb pp
  have fit : ((M-X:ℕ):ℝ)+l ≤ ((B-Y:ℕ):ℝ) := by exact_mod_cast space
  have bound := (le_min fit enough).trans z
  exact_mod_cast (show (l:ℝ)≤certified (1/16) M B by linarith only [bound])

theorem five_thirds {M : ℕ} (big : 682000≤M)
    (rank : 1000≤rothNumberNat (3*(M/3-(M+681)/682)))
    (sparse : 10000*rothNumberNat (3*(M/3-(M+681)/682))≤3*(M/3-(M+681)/682)) :
    M ≤ 341*certified (1/16) M (5*M/3) := by
  let l := (M+681)/682
  let k := M/3-l
  have grow := Erdos142ScaleSteps.five_thirds k
  have got : 2*l ≤ certified (1/16) M (5*M/3) := by
    apply at_shift (X:=3*k) (Y:=5*k) (q:=127) _ _ _ _ _ (by decide) rank sparse grow
    all_goals dsimp [l,k] at *; omega
  dsimp [l] at got
  omega

theorem dyadic {M : ℕ} (big : 1000≤M)
    (rank : 1000≤rothNumberNat (M-(M+13)/14))
    (sparse : 10000*rothNumberNat (M-(M+13)/14) ≤ M-(M+13)/14) :
    M ≤ 14*certified (1/16) M (2*M) := by
  let l := (M+13)/14
  let X := M-l
  have grow := Erdos142Growth.doubling X (by dsimp [l,X]; omega)
  have got : l ≤ certified (1/16) M (2*M) := by
    apply at_shift (X:=X) (Y:=2*X) (q:=6) _ _ _ _ _ (by decide) rank sparse grow
    all_goals dsimp [X,l] at *; omega
  dsimp [l] at got
  omega


open Asymptotics Filter Erdos142TunedNumeric in
theorem eventual_three_windows : ∃ t : ℕ, ∀ n ≥ t,
    n ≤ 14*certified (1/16) n (2*n) ∧ n ≤ 341*certified (1/16) n (5*n/3) ∧
    n/(6*D+2) ≤ certified (1/16) n ((B+1)*n/A) := by
  have roth := rothNumberNat_isLittleO_id
  simp only [isLittleO_iff, eventually_atTop, RCLike.norm_natCast] at roth
  obtain ⟨t,ht⟩ := roth (show (0:ℝ)<1/10000 by norm_num)
  let t₀ := max (max t A) (3^10)
  have size (i : ℕ) (large : t₀ ≤ i) : 1000≤rothNumberNat i ∧ 10000*rothNumberNat i ≤ i := by
    have little := ht i (((le_max_left t A).trans (le_max_left _ _)).trans large)
    have sr : 10000*(rothNumberNat i:ℝ) ≤ i := by linarith only [little]
    have free : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
    have pos : 1 ≤ rothNumberNat 1 := free.le_rothNumberNat {0} (by decide) (by decide)
    have base := ternary 10 1
    have mono := rothNumberNat.mono ((le_max_right (max t A) (3^10)).trans large)
    norm_num at base mono
    exact ⟨by omega,by exact_mod_cast sr⟩
  refine ⟨4*t₀+682000,?_⟩
  intro n hn
  obtain ⟨d₁,d₂⟩ := size (n-(n+13)/14) (by omega)
  obtain ⟨f₁,f₂⟩ := size (3*(n/3-(n+681)/682)) (by omega)
  let l := n/(6*D+2)
  have room : (6*D+2)*l ≤ n := by simpa [l,Nat.mul_comm] using Nat.div_mul_le_self n (6*D+2)
  have four : 4*l≤n := (Nat.mul_le_mul_right l (by decide +kernel : 4≤6*D+2)).trans room
  have above : t₀≤n-2*l := by omega
  obtain ⟨g₁,g₂⟩ := size (n-2*l) above
  have apos : A≤t₀ := (le_max_right t A).trans (le_max_left _ _)
  exact ⟨dyadic (by omega) d₁ d₂,five_thirds (by omega) f₁ f₂,
    tuned (l:=l) room (apos.trans above) (show 1≤rothNumberNat (n-2*l) by omega) (show 4*rothNumberNat (n-2*l) ≤ n-2*l by omega)⟩

end Erdos142ShiftedContactGain
#print axioms Erdos142ShiftedContactGain.shifted
#print axioms Erdos142ShiftedContactGain.shifted_gain
#print axioms Erdos142ShiftedContactGain.fixed_floor
#print axioms Erdos142ShiftedContactGain.tuned
#print axioms Erdos142ShiftedContactGain.charge_milli
#print axioms Erdos142ShiftedContactGain.five_thirds
#print axioms Erdos142ShiftedContactGain.dyadic
#print axioms Erdos142ShiftedContactGain.eventual_three_windows
