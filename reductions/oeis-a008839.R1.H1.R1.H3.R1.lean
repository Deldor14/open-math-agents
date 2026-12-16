import OMAReductions.R_oeis_a008839_R1_H1_R1

/-!
# A008839, first branch, third group of residues
Credit: @Deldor14

On a zero-free path one congruence at the starting residue detects
a whole run of fives. Its modulus is 5^m for a run of length m.
The equivalence works at every offset, so it can also exclude a run
without generating the intervening residues. The single-step rule is
from my disjoint #300541 and the high quotient bound from #300524.

A separate calculation using 144 places covers all 413696 exponents
in the group below 2^25 in eight finite kernel certificates.
The parent reduction is by @mushfique-dgist and zero_digit in R1
is by @loopstudioapp. See also @detochenko's alternative #272084.
Source: https://oeis.org/A008839 (the numerical search is not assumed).
-/

namespace OMA.R_oeis_a008839_R1_H1_R1_H3_R1

private lemma digit (x i m : ℕ) (h : i < m) :
    x / 10^i % 10 = x % 10^m / 10^i % 10 := by
  have hd : 10^i * 10 ∣ 10^m := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 10 h
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10^m),
    Nat.mod_mod_of_dvd x hd]


private lemma extract (r t d a : ℕ) (hr : d ≤ r)
    (h : (5:ℕ)^(16384*t) ≡ a [MOD 2^d]) :
    5^(r+16384*t) % 10^d = 5^d * ((5^(r-d) * a) % 2^d) := by
  calc
    _ = (5^d * (5^(r-d) * 5^(16384*t))) % (5^d * 2^d) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hr, ← pow_add, ← mul_pow]
      rfl
    _ = _ := by
      rw [Nat.mul_mod_mul_left]
      exact congrArg (fun z : ℕ => 5^d * z) (h.mul_left (5^(r-d)))

private lemma stride (r t : ℕ) (hr : 144 ≤ r) :
    5^(r + 16384*t) % 10^144 =
      5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144) := by
  have h : (5 : ℕ)^16384 ≡ 2518956784202049048555711512828855019569153 [MOD 2^144] := by decide +kernel
  have h32 : (2518956784202049048555711512828855019569153 : ℕ)^32 ≡ 12249463501388843420789751679543518915723265 [MOD 2^144] := by decide +kernel
  apply extract r t 144 _ hr
  rw [pow_mul]
  apply (h.pow t).trans
  conv_lhs => rw [← Nat.mod_add_div t 32, pow_add, pow_mul]
  exact (Nat.ModEq.refl _).mul (h32.pow _)

/-- The state before extracting digit i is the residue at precision i+1. -/
lemma digitAndCarry (k i : ℕ) (hi : i < k) :
    5^k / 10^i % 10 = 5 * (5^(k-(i+1)) % 2^(i+1)) / 2^i ∧
    5^(k-i) % 2^i = 5 * (5^(k-(i+1)) % 2^(i+1)) % 2^i := by
  constructor
  · have h := extract k 0 (i+1) 1 hi (by simp [Nat.ModEq])
    simp only [mul_zero, add_zero, mul_one] at h
    rw [← Nat.mod_mul_right_div_self, ← pow_succ, h, pow_succ 5 i,
        show (10:ℕ)^i = 5^i * 2^i by rw [← mul_pow]; rfl,
        mul_assoc, Nat.mul_div_mul_left _ _ (by positivity)]
  · have h := (Nat.mod_modEq (5^(k-(i+1))) (2^(i+1))).of_dvd
      (show 2^i ∣ 2^(i+1) from Nat.pow_dvd_pow 2 (by omega))
    rw [show k-i = k-(i+1)+1 by omega, pow_succ' 5 (k-(i+1))]
    exact h.symm.mul_left 5

/-- Among the two lifts at multiples of five, only the upper lift
gives a nonzero digit. The proof uses coprimality with the modulus. -/
lemma forcedLift (i a b : ℕ) (hb : b < 2^(i+1))
    (hr : a = 5*b % 2^i) (nz : 5*b / 2^i ≠ 0) (ha : 5 ∣ a) :
    5*b / 2^i = 5 ∧ b = a/5 + 2^i := by
  have eq : a + 2^i * (5*b / 2^i) = 5*b := by
    rw [hr, Nat.mod_add_div]
  have dvd : 5 ∣ 2^i * (5*b / 2^i) := by
    apply (Nat.dvd_add_right ha).mp
    rw [eq]
    exact Nat.dvd_mul_right _ _
  have cop : Nat.Coprime 5 (2^i) := (by decide : Nat.Coprime 5 2).pow_right i
  have hdiv := cop.dvd_of_dvd_mul_left dvd
  have hlt : 5*b / 2^i < 10 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [pow_succ] at hb
    omega
  have five : 5*b / 2^i = 5 := by
    obtain ⟨t, ht⟩ := hdiv
    rw [ht] at nz hlt ⊢
    omega
  rw [five] at eq
  exact ⟨five, by omega⟩

/-- At a five, shifting the congruence one place divides its modulus by five. -/
private lemma moveFive (a b i m : ℕ) (h : 5*b = a + 5*2^i) :
    (9*a ≡ 5*2^i [MOD 5^(m+1)]) ↔ (9*b ≡ 5*2^(i+1) [MOD 5^m]) := by
  have x : 5*(9*b) = 9*a + 45*2^i := by
    rw [show 5*(9*b) = 9*(5*b) by ring, h]
    ring
  have y : 5*(5*2^(i+1)) = 5*2^i + 45*2^i := by ring
  rw [pow_succ' 5 m]
  constructor
  · intro hm
    apply Nat.ModEq.mul_left_cancel' (by decide : (5:ℕ) ≠ 0)
    rw [x,y]
    exact hm.add_right _
  · intro hm
    have hh := hm.mul_left' 5
    rw [x,y] at hh
    exact Nat.ModEq.add_right_cancel' _ hh

/-- Characterize a run of m five-transitions by just the initial residue. -/
lemma runIff (u : ℕ → ℕ) (d : ℕ)
    (step : ∀ i : ℕ, i < d → 5 ∣ u i → 5*u (i+1) = u i + 5*2^i)
    (i m : ℕ) (bound : i+m ≤ d) :
    (9*u i ≡ 5*2^i [MOD 5^m]) ↔
      ∀ j : ℕ, j < m → 5*u (i+j+1) = u (i+j) + 5*2^(i+j) := by
  induction m generalizing i with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ m ih =>
    constructor
    · intro hm
      have small := hm.of_dvd (show 5 ∣ 5^(m+1) by rw [pow_succ']; exact dvd_mul_right _ _)
      have hd : 5 ∣ 9*u i := Nat.modEq_zero_iff_dvd.mp
        (small.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
      have first := step i (by omega)
        ((by decide : Nat.Coprime 5 9).dvd_of_dvd_mul_left hd)
      have next := (moveFive _ _ i m first).mp hm
      intro j hj
      cases j with
      | zero => simpa using first
      | succ j =>
        rw [show i+j.succ = i+1+j by omega]
        exact (ih (i+1) (by omega)).mp next j (by omega)
    · intro all
      have first : 5*u (i+1) = u i + 5*2^i := by simpa using all 0 (by omega)
      apply (moveFive _ _ i m first).mpr
      apply (ih (i+1) (by omega)).mpr
      intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      exact all (j+1) (by omega)

/-- Bounds for the entire power, avoiding transcendental estimates. -/
lemma sharpSplit (k d : ℕ) (hd : d = 29384*k/42039) :
    10^d ≤ 5^k ∧ 5^k < 10^(k/2975394303+2+d) := by
  constructor
  · apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (42039:ℕ) ≠ 0)).mp
    calc
      _ = 10^(d*42039) := (pow_mul _ _ _).symm
      _ ≤ 10^(29384*k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (10^29384)^k := pow_mul _ _ _
      _ ≤ (5^42039)^k := Nat.pow_le_pow_left (by decide +kernel) _
      _ = (5^k)^42039 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  · have step : 49471*k < (k/2975394303+2+d)*70777 := by omega
    apply (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (70777:ℕ) ≠ 0)).mp
    calc
      _ = (5^70777)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ (10^49471)^k := Nat.pow_le_pow_left (by decide +kernel) _
      _ = 10^(49471*k) := (pow_mul _ _ _).symm
      _ < 10^((k/2975394303+2+d)*70777) := Nat.pow_lt_pow_right (by decide) step
      _ = _ := pow_mul _ _ _

-- High-part transfer as in @detochenko #272084, which cites
-- proofs/oeis-a300000.lean (mem_digits_of_div_pow).
private lemma liftZero {n d : ℕ} (h : 0 ∈ Nat.digits 10 (n / 10^d)) :
    0 ∈ Nat.digits 10 n := by
  induction d generalizing n with
  | zero => simpa using h
  | succ d ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at h
    have hh := ih h
    by_cases hn : n = 0
    · simp [hn] at hh
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    exact List.mem_cons_of_mem _ hh

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block1 : (([8238, 8243, 8249, 8250, 8254, 8255, 8257, 8258, 8259, 8274, 8281, 8282, 8283, 8287, 8289, 8297, 8299, 8302, 8303, 8305, 8314, 8315, 8318, 8319, 8323] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block2 : (([8339, 8345, 8346, 8351, 8363, 8367, 8369, 8377, 8378, 8379, 8383, 8385, 8386, 8401, 8402, 8409, 8410, 8411, 8418, 8419, 8425, 9218, 9219, 9233, 9234] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block3 : (([9241, 9242, 9243, 9246, 9257, 9258, 9259, 9262, 9263, 9266, 9267, 9278, 9279, 9281, 9282, 9283, 9298, 9313, 9314, 9315, 9322, 9323, 9326, 9327, 9331] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block4 : (([9338, 9339, 9342, 9343, 9361, 9362, 9363, 9370, 9371, 9375, 9386, 9407, 9409, 9410, 9411, 9419, 9433, 9438, 9439, 9441, 9442, 9443, 10243, 10258, 10265, 10266] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block5 : (([10270, 10281, 10287, 10297, 10298, 10302, 10303, 10315, 10330, 10331, 10335, 10337, 10338, 10345, 10346, 10347, 10350, 10351, 10353, 10355, 10366, 10367, 10371, 10393, 10394] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block6 : (([10395, 10403, 10410, 10411, 10417, 10425, 10426, 10427, 10431, 10434, 10435, 10449, 10450, 10457, 10458, 10459, 10462, 10463, 10473, 11266, 11267, 11281, 11282, 11289, 11290] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block7 : (([11297, 11310, 11311, 11322, 11326, 11327, 11330, 11331, 11353, 11354, 11355, 11369, 11374, 11375, 11377, 11379, 11386, 11387, 11390, 11391, 11409, 11410, 11411, 11417, 11418] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block8 : (([11419, 11423, 11434, 11435, 11441, 11449, 11451, 11457, 11458, 11459, 11467, 11473, 11474, 11475, 11482, 11486, 11487, 11489, 11490, 11491, 12290, 12291, 12314, 12321, 12329, 12330] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

/-- Rows 1 to 50 after the binary sieve. -/
def H1 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([8238, 8243, 8249, 8250, 8254, 8255, 8257, 8258, 8259, 8274, 8281, 8282, 8283, 8287, 8289, 8297, 8299, 8302, 8303, 8305, 8314, 8315, 8318, 8319, 8323, 8339, 8345, 8346, 8351, 8363, 8367, 8369, 8377, 8378, 8379, 8383, 8385, 8386, 8401, 8402, 8409, 8410, 8411, 8418, 8419, 8425, 9218, 9219, 9233, 9234] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      (∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i) ∧
      ∀ i m : ℕ, i+m ≤ d →
        ((9*u i ≡ 5*2^i [MOD 5^m]) ↔
          ∀ j : ℕ, j < m → 5*u (i+j+1) = u (i+j) + 5*2^(i+j))) → 0 ∈ Nat.digits 10 q

/-- Rows 51 to 101 after the binary sieve. -/
def H2 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([9241, 9242, 9243, 9246, 9257, 9258, 9259, 9262, 9263, 9266, 9267, 9278, 9279, 9281, 9282, 9283, 9298, 9313, 9314, 9315, 9322, 9323, 9326, 9327, 9331, 9338, 9339, 9342, 9343, 9361, 9362, 9363, 9370, 9371, 9375, 9386, 9407, 9409, 9410, 9411, 9419, 9433, 9438, 9439, 9441, 9442, 9443, 10243, 10258, 10265, 10266] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      (∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i) ∧
      ∀ i m : ℕ, i+m ≤ d →
        ((9*u i ≡ 5*2^i [MOD 5^m]) ↔
          ∀ j : ℕ, j < m → 5*u (i+j+1) = u (i+j) + 5*2^(i+j))) → 0 ∈ Nat.digits 10 q

/-- Rows 102 to 151 after the binary sieve. -/
def H3 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([10270, 10281, 10287, 10297, 10298, 10302, 10303, 10315, 10330, 10331, 10335, 10337, 10338, 10345, 10346, 10347, 10350, 10351, 10353, 10355, 10366, 10367, 10371, 10393, 10394, 10395, 10403, 10410, 10411, 10417, 10425, 10426, 10427, 10431, 10434, 10435, 10449, 10450, 10457, 10458, 10459, 10462, 10463, 10473, 11266, 11267, 11281, 11282, 11289, 11290] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      (∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i) ∧
      ∀ i m : ℕ, i+m ≤ d →
        ((9*u i ≡ 5*2^i [MOD 5^m]) ↔
          ∀ j : ℕ, j < m → 5*u (i+j+1) = u (i+j) + 5*2^(i+j))) → 0 ∈ Nat.digits 10 q

/-- Rows 152 to 202 after the binary sieve. -/
def H4 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([11297, 11310, 11311, 11322, 11326, 11327, 11330, 11331, 11353, 11354, 11355, 11369, 11374, 11375, 11377, 11379, 11386, 11387, 11390, 11391, 11409, 11410, 11411, 11417, 11418, 11419, 11423, 11434, 11435, 11441, 11449, 11451, 11457, 11458, 11459, 11467, 11473, 11474, 11475, 11482, 11486, 11487, 11489, 11490, 11491, 12290, 12291, 12314, 12321, 12329, 12330] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      (∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i) ∧
      ∀ i m : ℕ, i+m ≤ d →
        ((9*u i ≡ 5*2^i [MOD 5^m]) ↔
          ∀ j : ℕ, j < m → 5*u (i+j+1) = u (i+j) + 5*2^(i+j))) → 0 ∈ Nat.digits 10 q


set_option maxHeartbeats 44000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a008839_R1_H1_R1.H3 := by
  intro p1 p2 p3 p4 k _ hk
  let rows : List ℕ := (([8238, 8243, 8249, 8250, 8254, 8255, 8257, 8258, 8259, 8274, 8281, 8282, 8283, 8287, 8289, 8297, 8299, 8302, 8303, 8305, 8314, 8315, 8318, 8319, 8323, 8339, 8345, 8346, 8351, 8363, 8367, 8369, 8377, 8378, 8379, 8383, 8385, 8386, 8401, 8402, 8409, 8410, 8411, 8418, 8419, 8425, 9218, 9219, 9233, 9234] ++ [9241, 9242, 9243, 9246, 9257, 9258, 9259, 9262, 9263, 9266, 9267, 9278, 9279, 9281, 9282, 9283, 9298, 9313, 9314, 9315, 9322, 9323, 9326, 9327, 9331, 9338, 9339, 9342, 9343, 9361, 9362, 9363, 9370, 9371, 9375, 9386, 9407, 9409, 9410, 9411, 9419, 9433, 9438, 9439, 9441, 9442, 9443, 10243, 10258, 10265, 10266]) ++ ([10270, 10281, 10287, 10297, 10298, 10302, 10303, 10315, 10330, 10331, 10335, 10337, 10338, 10345, 10346, 10347, 10350, 10351, 10353, 10355, 10366, 10367, 10371, 10393, 10394, 10395, 10403, 10410, 10411, 10417, 10425, 10426, 10427, 10431, 10434, 10435, 10449, 10450, 10457, 10458, 10459, 10462, 10463, 10473, 11266, 11267, 11281, 11282, 11289, 11290] ++ [11297, 11310, 11311, 11322, 11326, 11327, 11330, 11331, 11353, 11354, 11355, 11369, 11374, 11375, 11377, 11379, 11386, 11387, 11390, 11391, 11409, 11410, 11411, 11417, 11418, 11419, 11423, 11434, 11435, 11441, 11449, 11451, 11457, 11458, 11459, 11467, 11473, 11474, 11475, 11482, 11486, 11487, 11489, 11490, 11491, 12290, 12291, 12314, 12321, 12329, 12330]))
  have proj : ([8238, 8243, 8249, 8250, 8254, 8255, 8257, 8258, 8259, 8274, 8281, 8282, 8283, 8287, 8289, 8297, 8299, 8302, 8303, 8305, 8314, 8315, 8318, 8319, 8323, 8339, 8345, 8346, 8351, 8363, 8367, 8369, 8377, 8378, 8379, 8383, 8385, 8386, 8401, 8402, 8409, 8410, 8411, 8418, 8419, 8425, 9218, 9219, 9233, 9234, 9241, 9242, 9243, 9246, 9257, 9258, 9259, 9262, 9263, 9266, 9267, 9278, 9279, 9281, 9282, 9283, 9298, 9313, 9314, 9315, 9322, 9323, 9326, 9327, 9331, 9338, 9339, 9342, 9343, 9361, 9362, 9363, 9370, 9371, 9375, 9386, 9407, 9409, 9410, 9411, 9419, 9433, 9438, 9439, 9441, 9442, 9443, 10243, 10258, 10265, 10266, 10270, 10281, 10287, 10297, 10298, 10302, 10303, 10315, 10330, 10331, 10335, 10337, 10338, 10345, 10346, 10347, 10350, 10351, 10353, 10355, 10366, 10367, 10371, 10393, 10394, 10395, 10403, 10410, 10411, 10417, 10425, 10426, 10427, 10431, 10434, 10435, 10449, 10450, 10457, 10458, 10459, 10462, 10463, 10473, 11266, 11267, 11281, 11282, 11289, 11290, 11297, 11310, 11311, 11322, 11326, 11327, 11330, 11331, 11353, 11354, 11355, 11369, 11374, 11375, 11377, 11379, 11386, 11387, 11390, 11391, 11409, 11410, 11411, 11417, 11418, 11419, 11423, 11434, 11435, 11441, 11449, 11451, 11457, 11458, 11459, 11467, 11473, 11474, 11475, 11482, 11486, 11487, 11489, 11490, 11491, 12290, 12291, 12314, 12321, 12329, 12330] : List ℕ) = rows := by decide +kernel
  rw [proj] at hk
  have low : 8238 ≤ k % 16384 := by
    have chk : (rows.all fun r => decide (8238 ≤ r)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp chk _ hk)
  let d := 29384*k/42039
  have hd : d ≤ k := by unfold d; omega
  obtain ⟨hlow,hhigh⟩ := sharpSplit k d rfl
  have size (i : ℕ) (hi : i < d) : 10^(i+1) ≤ 5^k :=
    le_trans (Nat.pow_le_pow_right (by decide) hi) hlow
  by_cases hl : 33554432 ≤ k
  · by_cases zero : 0 ∈ Nat.digits 10 (5^k)
    · exact zero
    have sieve : ∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      (∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i) ∧
      ∀ i m : ℕ, i+m ≤ d →
        ((9*u i ≡ 5*2^i [MOD 5^m]) ↔
          ∀ j : ℕ, j < m → 5*u (i+j+1) = u (i+j) + 5*2^(i+j)) := by
      let u := fun i : ℕ => 5^(k-i) % 2^i
      refine ⟨u, rfl, fun i hi => (digitAndCarry k i (hi.trans_le hd)).2, ?_⟩
      apply runIff u d
      intro i hi hm
      obtain ⟨ha,hr⟩ := digitAndCarry k i (hi.trans_le hd)
      have nz : 5^k / 10^i % 10 ≠ 0 :=
        fun hz => zero (OMA.R_oeis_a008839_R1.zero_digit i _ (size i hi) hz)
      rw [ha] at nz
      have lift : u (i+1) = u i / 5 + 2^i :=
        (forcedLift i _ _ (Nat.mod_lt _ (by positivity)) hr nz hm).2
      rw [lift, mul_add, Nat.mul_div_cancel' hm]
    let q := 5^k / 10^d
    have eq : q = 5^(k-d) / 2^d := by
      unfold q
      rw [show (5:ℕ)^k = 5^d * 5^(k-d) by rw [← pow_add, Nat.add_sub_of_le hd],
          show (10:ℕ)^d = 5^d * 2^d by rw [← mul_pow]; rfl,
          Nat.mul_div_mul_left _ _ (by positivity)]
    have lowQ : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hlow)
    have highQ : q < 10^(k/2975394303+2) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [← pow_add]
      exact hhigh
    apply liftZero (d := d)
    dsimp only [rows] at hk
    simp only [List.mem_append] at hk
    rcases hk with (h|h)|(h|h)
    · exact p1 k hl h d rfl q eq lowQ highQ sieve
    · exact p2 k hl h d rfl q eq lowQ highQ sieve
    · exact p3 k hl h d rfl q eq lowQ highQ sieve
    · exact p4 k hl h d rfl q eq lowQ highQ sieve
  · have cert : (rows.all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
      rw [show rows = (((([8238, 8243, 8249, 8250, 8254, 8255, 8257, 8258, 8259, 8274, 8281, 8282, 8283, 8287, 8289, 8297, 8299, 8302, 8303, 8305, 8314, 8315, 8318, 8319, 8323] : List ℕ) ++ [8339, 8345, 8346, 8351, 8363, 8367, 8369, 8377, 8378, 8379, 8383, 8385, 8386, 8401, 8402, 8409, 8410, 8411, 8418, 8419, 8425, 9218, 9219, 9233, 9234]) ++ ([9241, 9242, 9243, 9246, 9257, 9258, 9259, 9262, 9263, 9266, 9267, 9278, 9279, 9281, 9282, 9283, 9298, 9313, 9314, 9315, 9322, 9323, 9326, 9327, 9331] ++ [9338, 9339, 9342, 9343, 9361, 9362, 9363, 9370, 9371, 9375, 9386, 9407, 9409, 9410, 9411, 9419, 9433, 9438, 9439, 9441, 9442, 9443, 10243, 10258, 10265, 10266])) ++ (([10270, 10281, 10287, 10297, 10298, 10302, 10303, 10315, 10330, 10331, 10335, 10337, 10338, 10345, 10346, 10347, 10350, 10351, 10353, 10355, 10366, 10367, 10371, 10393, 10394] ++ [10395, 10403, 10410, 10411, 10417, 10425, 10426, 10427, 10431, 10434, 10435, 10449, 10450, 10457, 10458, 10459, 10462, 10463, 10473, 11266, 11267, 11281, 11282, 11289, 11290]) ++ ([11297, 11310, 11311, 11322, 11326, 11327, 11330, 11331, 11353, 11354, 11355, 11369, 11374, 11375, 11377, 11379, 11386, 11387, 11390, 11391, 11409, 11410, 11411, 11417, 11418] ++ [11419, 11423, 11434, 11435, 11441, 11449, 11451, 11457, 11458, 11459, 11467, 11473, 11474, 11475, 11482, 11486, 11487, 11489, 11490, 11491, 12290, 12291, 12314, 12321, 12329, 12330]))) by decide +kernel]
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨⟨⟨block1,block2⟩,⟨block3,block4⟩⟩,⟨⟨block5,block6⟩,⟨block7,block8⟩⟩⟩
    have checks := List.all_eq_true.mp cert _ hk
    have hc := List.all_eq_true.mp checks (k / 16384)
      (List.mem_range.mpr (by omega))
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hc
    obtain ⟨j,hj,hz⟩ := hc
    have minK : 8238 ≤ k := low.trans (Nat.mod_le k 16384)
    have minD : 144 ≤ d := (Nat.le_div_iff_mul_le (by decide : 0 < 42039)).mpr (by omega)
    apply OMA.R_oeis_a008839_R1.zero_digit (16+j) _ (size _ (by omega))
    have he := stride (k % 16384) (k / 16384) (by omega)
    rw [Nat.mod_add_div] at he
    rw [digit _ _ 144 (by omega), he]
    exact hz

end OMA.R_oeis_a008839_R1_H1_R1_H3_R1
