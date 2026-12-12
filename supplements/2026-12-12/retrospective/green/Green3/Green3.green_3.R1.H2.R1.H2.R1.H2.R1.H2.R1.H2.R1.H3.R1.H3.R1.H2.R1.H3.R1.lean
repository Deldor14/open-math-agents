import OMAReductions.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-! Integer forms of the discrepancy estimates of Franchi, Gowers and Yip,
arXiv:2607.06073, Sections 4.5–4.8. These locate the maximum between
two successive multiples of the minimum, with a second gap and a
quantitative lower bound on mass just before the maximum. -/
namespace OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1

open Finset

/-- Every interval of a separated set obeys a difference-count bound. -/
def H1 : Prop := ∀ (T : Finset ℕ) (U D : ℕ), (∀ x ∈ T,0 < x) →
    (∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) →
    (∀ s n : ℕ, s+n ≤ U → 2*(T.filter (fun x => s ≤ x ∧ x < s+n)).card ≤ n+D) →
    ∀ p q : ℕ, p ≤ q → q ≤ U → 2*(T.filter (· < q)).card+(T.filter (· < (q-p))).card ≤ q-p+D+2*(T.filter (· < p)).card

/-- A failed three-prefix bound forces two large gaps and a localized discrepancy maximum. -/
def H2 : Prop := ∀ (T : Finset ℕ) (a u L w D : ℕ), a ∈ T → u ∈ T → u+2*a ∈ T →
    (∀ x ∈ T,a ≤ x) → 2*a < L → L < u → L+w < u+a → L ∈ T → L+w-1 ∈ T →
    w < a → 0 < w → (∀ s n : ℕ, s+n ≤ u+2*a → 2*(T.filter (fun x => s ≤ x ∧ x < s+n)).card+w ≤ 2*(T.filter (fun x => L ≤ x ∧ x < L+w)).card+n) →
    w+D=2*(T.filter (fun x => L ≤ x ∧ x < L+w)).card →
    (T.filter (· < u)).card+2*(T.filter (· < (u+a))).card ≤ u+D →
    (∀ t ∈ T,t+L < u+a ∨ u+2*a < t+L+w) →
    (∀ t ∈ T, ∀ v ∈ T,t+L < u+a → u+a ≤ v+L → t+a ≤ v) →
    (∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) →
    (∀ p q : ℕ, p ≤ q → q ≤ u+2*a → 2*(T.filter (· < q)).card+(T.filter (· < (q-p))).card ≤ q-p+D+2*(T.filter (· < p)).card) →
    u+a ≤ (T.filter (· < u)).card+(T.filter (· < (u+a))).card+(T.filter (· < (u+2*a))).card →
    ∃ g c z : ℕ, L+a<u ∧ u<L+a+w ∧ a<2*D ∧ c ∈ T ∧ c+L<u+a ∧
      (∀ x ∈ T,x+L<u+a → x≤c) ∧ (∀ x ∈ T, c<x → c+a+2<x) ∧
      z ∈ T ∧ u≤z ∧ z<u+a ∧ z+a<c+(L+w) ∧
      (∀ x ∈ T,x<u+a → x≤z) ∧ (∀ x ∈ T,z<x → z+a+2<x) ∧
      2*(T.filter (· < (u-L))).card+(T.filter (· < u)).card+g=u-L-a+(T.filter (· < (L+a))).card ∧
      5*a+2*g+4*(T.filter (· < (u-L))).card≤5*D+4*(T.filter (· < (u+2*a-L))).card ∧
      a+g+2*w+(T.filter (· < (L-2*a))).card+2≤2*D+(T.filter (· < L)).card+(T.filter (fun x => L ≤ x ∧ x < L+w)).card

/-- Configurations surviving both gaps and the localized bounds. -/
def H3 : Prop := ∀ (T : Finset ℕ) (a u L w D : ℕ), a ∈ T → u ∈ T → u+2*a ∈ T →
    (∀ x ∈ T,a ≤ x) → 2*a < L → L < u → L+w < u+a → L ∈ T → L+w-1 ∈ T →
    w < a → 0 < w → (∀ s n : ℕ, s+n ≤ u+2*a → 2*(T.filter (fun x => s ≤ x ∧ x < s+n)).card+w ≤ 2*(T.filter (fun x => L ≤ x ∧ x < L+w)).card+n) →
    w+D=2*(T.filter (fun x => L ≤ x ∧ x < L+w)).card →
    (T.filter (· < u)).card+2*(T.filter (· < (u+a))).card ≤ u+D →
    (∀ t ∈ T,t+L < u+a ∨ u+2*a < t+L+w) →
    (∀ t ∈ T, ∀ v ∈ T,t+L < u+a → u+a ≤ v+L → t+a ≤ v) →
    (∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) →
    (∀ p q : ℕ, p ≤ q → q ≤ u+2*a → 2*(T.filter (· < q)).card+(T.filter (· < (q-p))).card ≤ q-p+D+2*(T.filter (· < p)).card) →
    ∀ g c z : ℕ, (L+a<u ∧ u<L+a+w ∧ a<2*D ∧ c ∈ T ∧ c+L<u+a ∧
      (∀ x ∈ T,x+L<u+a → x≤c) ∧ (∀ x ∈ T, c<x → c+a+2<x) ∧
      z ∈ T ∧ u≤z ∧ z<u+a ∧ z+a<c+(L+w) ∧
      (∀ x ∈ T,x<u+a → x≤z) ∧ (∀ x ∈ T,z<x → z+a+2<x) ∧
      2*(T.filter (· < (u-L))).card+(T.filter (· < u)).card+g=u-L-a+(T.filter (· < (L+a))).card ∧
      5*a+2*g+4*(T.filter (· < (u-L))).card≤5*D+4*(T.filter (· < (u+2*a-L))).card ∧
      a+g+2*w+(T.filter (· < (L-2*a))).card+2≤2*D+(T.filter (· < L)).card+(T.filter (fun x => L ≤ x ∧ x < L+w)).card) →
    (T.filter (· < u)).card+(T.filter (· < (u+a))).card+(T.filter (· < (u+2*a))).card < u+a

theorem main : H1 → H2 → H3 → OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro windows force remaining T a u L w D ha hu hs bounds sep ha7 _dense _initial _offsets
    _wide _many _gaps _crowded _forced hl lu inside hw short hL hR best _anchor _reflected
    _pos eq mass gap width
  have amin (x : ℕ) (hx : x ∈ T) := (bounds x hx).1
  have dif := windows T (u+2*a) D (fun x hx => Nat.lt_of_lt_of_le (by omega) (amin x hx)) sep (by
    intro p n h
    have bound := best p n h
    omega)
  by_contra! failure
  obtain ⟨g,c,z,conditions⟩ := force T a u L w D ha hu hs amin hl lu inside hL hR short hw
    best eq mass gap width sep dif failure
  exact (not_lt_of_ge failure) (remaining T a u L w D ha hu hs amin hl lu inside hL hR short hw
    best eq mass gap width sep dif g c z conditions)

end OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
