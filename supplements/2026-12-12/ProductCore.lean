import APWindow
namespace ProductCheck
open Finset OMA.S_oeis_a066868 SafeWindows
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

/-- For every integer in the interval (150,22500], one gcd suffices. -/
private def primeCheck (p : ℕ) : Bool :=
  if 150 < p ∧ p ≤ 22500 then (p.gcd (Nat.factorial 150) == 1) else decide p.Prime

private theorem correct (p : ℕ) : primeCheck p = true ↔ p.Prime := by
  unfold primeCheck
  split_ifs with h
  · rw [beq_iff_eq]
    change p.Coprime (Nat.factorial 150) ↔ _
    constructor
    · intro cop
      by_contra np
      have sq := Nat.minFac_sq_le_self (n:=p) (by omega) np
      have le : p.minFac ≤ 150 := by
        by_contra! hbig
        have := Nat.mul_self_le_mul_self (show 151 ≤ p.minFac by omega)
        rw [pow_two] at sq
        omega
      have hp := Nat.minFac_prime (n:=p) (by omega)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨_,hp,Nat.minFac_dvd _,Nat.dvd_factorial hp.pos le⟩) cop
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr (fun f => h.1.not_ge (hp.dvd_factorial.mp f))
  · exact decide_eq_true_iff

private theorem safePredicate :
    IsSafePrime = (fun q : ℕ => q % 2 = 1 ∧ primeCheck ((q-1)/2) = true ∧ primeCheck q = true) := by
  funext q; apply propext
  simp only [correct]
  constructor
  · rintro ⟨hp,r,hr,rfl⟩
    exact ⟨by omega, by rwa [show (2*r+1-1)/2=r by omega], hp⟩
  · rintro ⟨ho,hr,hq⟩
    exact ⟨hq,_,hr,by omega⟩

private theorem enumeratePrefix (P : ℕ → Prop) [DecidablePred P]
    (heq : IsSafePrime = P) (xs : List ℕ) :
    let scan := fun (l : List ℕ) => l.foldr (fun q rest lo =>
      decide (lo ≤ q ∧ P q ∧ Nat.count (fun t => P (lo+t)) (q-lo) = 0) && rest (q+1))
      (fun _ : ℕ => true)
    scan xs 0 = true →
    ∀ k ≤ xs.length, ∑ i ∈ range k, Nat.nth IsSafePrime i = (xs.take k).sum := by
  intro scan verified
  rw [heq]
  have aux (l : List ℕ) (lo j : ℕ) (hc : Nat.count P lo=j) (hv : scan l lo=true) :
      ∀ k ≤ l.length, ∑ i ∈ range k, Nat.nth P (j+i) = (l.take k).sum := by
    induction l generalizing lo j with
    | nil => intro k hk; simp_all
    | cons x l ih =>
      change (_ && scan l (x+1))=true at hv
      rw [Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hle,hx,hzero⟩,ht⟩ := hv
      have cx : Nat.count P x=j := by
        have hg := Nat.count_add P lo (x-lo)
        rw [show lo+(x-lo)=x by omega,hzero,hc,add_zero] at hg
        exact hg
      have nx : Nat.nth P j=x := cx ▸ Nat.nth_count hx
      have cnext : Nat.count P (x+1)=j+1 := by rw [Nat.count_succ,if_pos hx,cx]
      intro k hk; cases k with
      | zero => simp
      | succ k =>
        rw [Finset.sum_range_succ']
        simp only [List.take_succ_cons,List.sum_cons,Nat.add_zero,nx]
        rw [add_comm]
        congr 1
        simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (x+1) (j+1) cnext ht k (by simpa using hk)
  simpa only [Nat.zero_add] using aux xs 0 0 (Nat.count_zero P) verified



private def qs : List ℕ := [5, 7, 11, 23, 47, 59, 83, 107, 167, 179, 227, 263, 347, 359, 383, 467, 479, 503, 563, 587, 719, 839, 863, 887, 983, 1019, 1187, 1283, 1307, 1319, 1367, 1439, 1487, 1523, 1619, 1823, 1907, 2027, 2039, 2063, 2099, 2207, 2447, 2459, 2579, 2819, 2879, 2903, 2963, 2999, 3023, 3119, 3167, 3203, 3467, 3623, 3779, 3803, 3863, 3947, 4007, 4079, 4127, 4139, 4259, 4283, 4547, 4679, 4703, 4787, 4799, 4919, 5087, 5099, 5387, 5399, 5483, 5507, 5639, 5807, 5879, 5927, 5939, 6047, 6599, 6659, 6719, 6779, 6827, 6899, 6983, 7079, 7187, 7247, 7523, 7559, 7607, 7643, 7703, 7727, 7823, 8039, 8147, 8423, 8543, 8699, 8747, 8783, 8819, 8963, 9467, 9587, 9743, 9839, 9887, 10007, 10079, 10103, 10163, 10343, 10463, 10559, 10607, 10667, 10799, 10883, 11003, 11279, 11423, 11483, 11699, 11807, 12107, 12203, 12227, 12263, 12347, 12527, 12539, 12647, 12659, 12899, 12983, 13043]

def offsets : Array ℕ := #[0, 5, 12, 23, 46, 93, 152, 235, 342, 509, 688, 915, 1178, 1525, 1884, 2267, 2734, 3213, 3716, 4279, 4866, 5585, 6424, 7287, 8174, 9157, 10176, 11363, 12646, 13953, 15272, 16639, 18078, 19565, 21088, 22707, 24530, 26437, 28464, 30503, 32566, 34665, 36872, 39319, 41778, 44357, 47176, 50055, 52958, 55921, 58920, 61943, 65062, 68229, 71432, 74899, 78522, 82301, 86104, 89967, 93914, 97921, 102000, 106127, 110266, 114525, 118808, 123355, 128034, 132737, 137524, 142323, 147242, 152329, 157428, 162815, 168214, 173697, 179204, 184843, 190650, 196529, 202456, 208395, 214442, 221041, 227700, 234419, 241198, 248025, 254924, 261907, 268986, 276173, 283420, 290943, 298502, 306109, 313752, 321455, 329182, 337005, 345044, 353191, 361614, 370157, 378856, 387603, 396386, 405205, 414168, 423635, 433222, 442965, 452804, 462691, 472698, 482777, 492880, 503043, 513386, 523849, 534408, 545015, 555682, 566481, 577364, 588367, 599646, 611069, 622552, 634251, 646058, 658165, 670368, 682595, 694858, 707205, 719732, 732271, 744918, 757577, 770476, 783459, 796502]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem firstWide : ∀ k ≤ 144, ∑ i ∈ range k, Nat.nth IsSafePrime i = (qs.take k).sum := by
  exact enumeratePrefix _ safePredicate qs (by decide +kernel)



private theorem sum_eq_offset (k : ℕ) (hk : k ≤ 144) : S k = offsets[k]! := by
  have tab : ((List.range 145).all fun j => decide ((qs.take j).sum = offsets[j]!))=true :=
    by decide +kernel
  have eq := List.all_eq_true.mp tab k (List.mem_range.mpr (by omega))
  exact (firstWide _ hk).trans (of_decide_eq_true eq)

private def ix (r i : ℕ) := ((r >>> (8*i)) % 256) + 1
private def off (r i : ℕ) := offsets[ix r i]!

/-- For a fixed left endpoint, one GCD with the product of previous
differences replaces all comparisons against individual differences. -/
private def batch (r i E : ℕ) : ℕ → ℕ × Bool
  | 0 => (1,true)
  | j+1 =>
    let w := batch r i E j
    let d := off r (i+j+1)-off r i
    (w.1*d,decide (w.1.gcd d ∣ E) && w.2)

private theorem divides_batch (r i E j n : ℕ) (lo : i < j) (hi : j ≤ i+n) :
    off r j-off r i ∣ (batch r i E n).1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [batch]
    by_cases le : j ≤ i+n
    · exact dvd_mul_of_dvd_left (ih le) _
    rw [show j = i+n+1 by omega]
    exact dvd_mul_left _ _

private theorem from_batch (r i E j k n : ℕ) (ij : i < j) (jk : j < k) (hi : k ≤ i+n)
    (ok : (batch r i E n).2=true) :
    (off r j-off r i).gcd (off r k-off r i) ∣ E := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [batch] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases le : k ≤ i+n
    · exact ih le ok.2
    rw [show k = i+n+1 by omega]
    exact (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (divides_batch r i E j n ij (by omega)))
      (Nat.gcd_dvd_right _ _)).trans ok.1

private def test (K a M N s r : ℕ) : Bool :=
  (List.range s).all fun i =>
    decide (ix r i ≤ K ∧ (a + off r i).Coprime M) &&
    (batch r i (N^14) (s-i-1)).2

private theorem readRow (K n M N s r : ℕ) (small : K ≤ 144)
    (P : Finset ℕ) (primes : ∀ p ∈ P, Nat.Prime p) (many : P.card * 2 < s)
    (res : ∀ p ∈ P, p ∣ N → p ∣ M)
    (table : test K (n%M) M N s r = true) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ (n+S k).Coprime M ∧ ∀ p ∈ P, ¬p ∣ n+S k := by
  simp only [test, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at table
  let x : Fin s → ℕ := fun i => off r i
  have wh (j : Fin s) : (n+x j).Coprime M := by
    have h := (table j j.isLt).1.2
    change Nat.gcd (n+off r j) M = 1
    change Nat.gcd _ M = 1 at h
    rw [Nat.gcd_comm,Nat.gcd_rec M (n+off r j)]
    rw [Nat.gcd_comm,Nat.gcd_rec M (n%M+off r j)] at h
    simpa only [Nat.add_mod,Nat.mod_mod] using h
  have triples (i j k : Fin s) (ij : i < j) (jk : j < k) :
      (x j-x i).gcd (x k-x i) ∣ N^14 := by
    exact from_batch r i (N^14) j k (s-i.val-1) ij jk (by omega) (table i i.isLt).2
  obtain ⟨j,hj,hdiv⟩ := escape x n M N 14 wh triples P primes many res
  have bound := (table j j.isLt).1.1
  refine ⟨ix r j, Nat.succ_pos _, bound, ?_⟩
  rw [sum_eq_offset _ (bound.trans small)]
  exact ⟨hj,hdiv⟩

/-- Each packed rule contains its optional auxiliary prime, the child
array position and a list of first-hit indices. The leaf marker is 1. -/
private def aux (code : ℕ) := code % 256
private def child (code : ℕ) := (code >>> 8) % 65536
private def value (code : ℕ) := code >>> 24

def valid (rows : Array ℕ) (K : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | depth+1, t, a, M, u =>
    let code := rows[u]!
    let q := aux code
    test K a M (M*q) (2*t+1) (value code) &&
      (decide (q=1) || (decide q.Prime && (List.range q).all fun j =>
        valid rows K depth (t-1) (a+M*j) (M*q) (child code+j)))

private theorem refineResidue (n M q : ℕ) (hm : 0 < M) (hq : 0 < q) :
    ∃ j < q, n % (M*q) = n%M + M*j := by
  let b := n%(M*q)
  have bd : b < M*q := Nat.mod_lt _ (Nat.mul_pos hm hq)
  have e : b%M=n%M := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  have hj : b/M<q := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm])
  exact ⟨b/M,hj,by rw [← e]; exact (Nat.mod_add_div _ _).symm⟩

private theorem walk (rows : Array ℕ) (K : ℕ) (small : K ≤ 144)
    (depth t n M u : ℕ) (hm : 0 < M)
    (P : Finset ℕ) (primes : ∀ p ∈ P, Nat.Prime p) (size : P.card ≤ t)
    (ok : valid rows K depth t (n%M) M u = true) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ (n+S k).Coprime M ∧ ∀ p ∈ P, ¬p ∣ n+S k := by
  induction depth generalizing t M u P with
  | zero => simp [valid] at ok
  | succ depth ih =>
    let code := rows[u]!
    let q := aux code
    have split : test K (n%M) M (M*q) (2*t+1) (value code) = true ∧
        (q=1 ∨ q.Prime ∧ ∀ j < q,
          valid rows K depth (t-1) (n%M+M*j) (M*q) (child code+j) = true) := by
      simpa only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
        List.mem_range, q, code] using ok
    by_cases h : q ∈ P
    · have hp := primes q h
      have fine := (split.2.resolve_left hp.ne_one).2
      obtain ⟨j,hj,e⟩ := refineResidue n M q hm hp.pos
      have reduced : (P.erase q).card ≤ t-1 := by rw [card_erase_of_mem h]; omega
      obtain ⟨k,h1,hK,hw,havoid⟩ := ih (t-1) (M*q) (child code+j) (Nat.mul_pos hm hp.pos)
        (P.erase q) (fun p h' => primes p (mem_of_mem_erase h')) reduced
        (by rw [e]; exact fine j hj)
      rw [Nat.coprime_mul_iff_right] at hw
      refine ⟨k,h1,hK,hw.1,?_⟩
      intro p h'
      by_cases pe : p=q
      · rw [pe]
        exact hp.coprime_iff_not_dvd.mp hw.2.symm
      exact havoid p (mem_erase.mpr ⟨pe,h'⟩)
    · have linked (p : ℕ) (hp : p ∈ P) (hd : p ∣ M*q) : p ∣ M := by
        rcases (primes p hp).dvd_mul.mp hd with d|d
        · exact d
        rcases split.2 with he|⟨prime,_⟩
        · rw [he] at d
          exact ((primes p hp).ne_one (Nat.eq_one_of_dvd_one d)).elim
        have pe := (Nat.prime_dvd_prime_iff_eq (primes p hp) prime).mp d
        exact (h (pe ▸ hp)).elim
      exact readRow K n M (M*q) (2*t+1) _ small P primes (by omega) linked split.1

theorem certify (t K depth : ℕ) (small : K ≤ 144) (rows : Array ℕ)
    (base : ((List.range 210).all fun a => valid rows K depth t a 210 a) = true) :
    Window t K := by
  intro n P primes size
  have row := List.all_eq_true.mp base (n%210)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  obtain ⟨k,h1,hK,hw,havoid⟩ := walk rows K small depth t n 210 (n%210) (by decide)
    P primes size row
  refine ⟨k,h1,hK,Nat.coprime_mul_iff_right.mpr ⟨hw,Nat.coprime_prod_right_iff.mpr ?_⟩⟩
  exact fun p hp => ((primes p hp).coprime_iff_not_dvd.mpr (havoid p hp)).symm
theorem refuteWindow (t K n : ℕ) (small : K ≤ 144)
    (P : Finset ℕ) (primes : ∀ p ∈ P, Nat.Prime p) (size : P.card ≤ t)
    (table : ((List.range K).all fun i =>
      !decide ((n+offsets[i+1]!).Coprime (210*∏ p ∈ P, p)))=true) :
    ¬ Window t K := by
  intro win
  obtain ⟨k,hk,hK,ok⟩ := win n P primes size
  rw [sum_eq_offset k (hK.trans small)] at ok
  have bad := List.all_eq_true.mp table (k-1) (List.mem_range.mpr (by omega))
  simp only [show k-1+1=k by omega,Bool.not_eq_true',decide_eq_false_iff_not] at bad
  exact bad ok



end ProductCheck
#print axioms ProductCheck.certify
#print axioms ProductCheck.refuteWindow
