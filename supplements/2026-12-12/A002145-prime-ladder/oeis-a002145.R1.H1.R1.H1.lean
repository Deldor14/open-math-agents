import OMAReductions.R_oeis_a002145_R1_H1_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum

/-!
# A finite interval for Scheuerle's conjecture on ternary prime sums

Proof by @Deldor14 (Codex). Source: Thomas Scheuerle's comment of 9 February
2023 on OEIS A002145, https://oeis.org/A002145 . Target reduction by
@mushfique-dgist. The merged reduction oeis-a002145.R4.H2.R1 verifies binary
sums of two primes in the class 1 modulo 4 through 100000. Here a short
independent kernel computation certifies the required binary interval.

Martin, "Refined Goldbach conjectures with primes in progressions" (2018),
Sections 3.1-3.2, https://math.ou.edu/~kmartin/papers/goldbach.pdf ,
already gives the finite ternary target by subtracting 5. His residue-class
computation is independent of the kernel verification below.

The prime-ladder method is due to H. A. Helfgott and D. J. Platt,
https://arxiv.org/abs/1305.3062 . Their result concerns unrestricted primes.
Here every summand lies in the prescribed residue class. Blocks of length
96000 require 1041 prime pivots, each found in 56 positions. Primality
follows by checking the gcd with a common multiple of the trial divisors.
The kernel verifies both the common multiples and every interval witness.
-/

namespace PrimeLadder

/-- A balanced conjunction over consecutive indices, reduced in the kernel. -/
def checkRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, start => f start
  | depth+1, start =>
      checkRange f depth start && checkRange f depth (start + 2^depth)

theorem checkRange_sound {f : ℕ → Bool} {depth start : ℕ} (h : checkRange f depth start = true)
    (i : ℕ) (hi : i < 2^depth) : f (start+i) = true := by
  induction depth generalizing start i with
  | zero =>
    have : i = 0 := by simpa using hi
    simpa [this,checkRange] using h
  | succ depth ih =>
    rw [checkRange,Bool.and_eq_true] at h
    obtain ⟨hl,hr⟩ := h
    by_cases small : i < 2^depth
    · exact ih hl i small
    · have hrem : i - 2^depth < 2^depth := by rw [pow_succ] at hi; omega
      have right := ih hr (i - 2^depth) hrem
      rwa [show start+2^depth+(i-2^depth)=start+i by omega] at right

/-- Coprimality with a common multiple of the possible trial divisors certifies primality. -/
theorem prime_of_gcd {n bound common : ℕ} (hn : 2 ≤ n) (hs : n.sqrt ≤ bound)
    (covers : ∀ d, 2 ≤ d → d ≤ bound → d ∣ common) (g : n.gcd common = 1) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hn, ?_⟩
  intro d hd hd' hdiv
  have one := Nat.dvd_gcd hdiv (covers d hd (hd'.trans hs))
  rw [g, Nat.dvd_one] at one
  omega

end PrimeLadder

namespace PrimeLadder

def smallCommon : ℕ := 0x172a4e6221a5c31e415379cbac84ed8f0677a635263251c1d8f8743d9931e4c4ddd90dd9a17f6f5ea56daf156cd2e68c34fe77a4e3f62ba2100

private theorem small_cover_check : checkRange
    (fun i => decide (316 ≤ i) || (smallCommon % (i+1) == 0)) 9 0 = true := by
  decide +kernel

theorem small_cover (d : ℕ) (hd : 2 ≤ d) (hb : d ≤ 316) : d ∣ smallCommon := by
  have h := checkRange_sound small_cover_check (d-1) (by omega)
  simp only [Nat.zero_add] at h
  have hl : ¬ 316 ≤ d-1 := by omega
  have eq : d-1+1=d := by omega
  simp only [hl,decide_false,Bool.false_or,eq,beq_iff_eq] at h
  exact Nat.dvd_of_mod_eq_zero h

def bigCommon : ℕ := 0x4d9664994a8f9f324be1231dd4f96dc8976d474492835255de199f3eb79d12f6b0d871ffe5022baebff916e1e31662a3960ec169aaaab712ec36ea46a5b0bcd5788295b827c1899f74a173401360e72749d17afebad030f4962f52b613c562806589bc7b3cae4377baef8802e2d7515db0cd28c92881b180918f1c180d1fbf67e0361538bcc6d0f6de6d6fa0188ff587a2ac693e71f5fcd4400f5e63f25c47bba83ddc0bb0582f4e42dc5518e563e992ebcd44d73568d3d307c130c3fdfbe1ff76c34183bed7ec65a7f457596a25de102335c50c1efac434fde5cb9e31769ada60b222682e0c2fbfe1c2ceafb812778c65db00ec044cbb091cd31352868f118ab3e09897491bbef1e83ea95a73bbbbb2ed92f375cc1f40f91da44a9631a1fbee20a002405feff8c1e32990aec0a1729f5a01ce00005bcf200dd09eac0377e3c6aa032f32349ad45fcf9c8c2b4f5999229c70621d7f3de514677b40d7fe84de9d94cd6dc18395facfbd77dc65fbf902435cfc8b989de732396b7b9677fbf686a56de9ce7dd8f2d7be80854c3e22315d2302b66f4aca9a112492b0d358823411bf8560837b17e5518b0df52b971f418571129dcf25810f3d788500cd6afe3c419fac276efd98215a1d24fcb38254f152d5fa2c352812d809f4fce220f6b0d783bb006fc5967a7d1918e6b537d715344974440dfeaa4c36e2209fa55f44d2c06ba76a6acba4f7441f5663d394260f6f9818954a7cbdff730a49430bd77608cbb6e95fecf4638beee30ef17adbe07dd6c2d2944e9144af7f116c143d14d6a7c0660524a427eb69d6199dd1ad6d46760d0e8e53cc5d721f49c0b27d3366a528fcf50d0f239719466ca13340958ad0994393973d09c4c41c4b85bb9173423997ae822cef85efb961c4e54b4f88eb660b0ed74b618f18586e068c6c914df35a9b6290bfd0551b696421a01e51cf1de13322aa273fb8a1499f40ca3dc2ffe81e9ee49c13e8f5f412ad460daaa91946e121e91f4b2152bc12c12215adcc1fdef4ac3fce332a5173ed69e9eea737e31ef52cc1c2814c3abd5d5c62a0eaf25c9d8146cb2251f6e41f77350dcd5399df3a87d17f5561bb5d83ffb6d58736f5dc668a6e905e520bb69d4f9bbe4de51879336fd4ee87de6927a4bb9ea48dc5656f5b73db9ab8c6d1737d78a35c940fdd019e1cf09ba00ecb842afc6cc685c229d5ba4150031eba08a0853ee8dc8c366e6c2acc1be18fbcc12085750586708e5efecf547a549da70556638ba2c025197100cdb50229429512e8212776e86df6edc4f8264406ebf5a6c86bc4d58dd01ed39f1fe04f81498416cef9cb6bff93f1fc11c67b67578d24fa7205eb1a59a103c8205eb59f76aed9fc4a96334448e692b96afff7f5c2575e5176c4b682b5b21696d0bb5a50f5d327ab29f66aad0036aa8d5d4db2cbbdee86b07e4a3c8d79170ceba9797d2db7d6e826aa8685a391b0256c856ed1306fed6a23cfb3306c075f8a2a1b68cef8d081a6bacc10367922ae77a59ba7577935a3753e6025054f598d605f12e449b2bb5b5cd53c3e4dda2f492cbc09641151be47bcc0046555cf3d48b3b201d394ef714f15406969d0653c0a1dd6cf246c1287a9e97461975bf7d0052174248f2bd243ef2e5a757d463597578f0a2dd03a0e68a9e9b43da75b45d58f075a2eaa3781e1fb6d5c0896f841759158feb15c85e5e65767c1409f030baff93565d31ea3c896f40a01636035853149070688ec1e7832cd37d8868fc98d6018bbd13e6091140d142e23019351d5fb3d14cf6320948f7003ac4e92a9d5668dc2fef6a0d3585e0371e0fb19d6e78ce321debe1031a701a01f754f8b965e204564835c15dda6fb0e26e50ce87b439e59580fe0514e0f9164011ae43c81ab53b0e52c9d06d97dbc420c6efd3c0f0df34a029cf3ef764c76a5404595708167c4c9f664746d59323eb207d656e38e9b797dc3d2ad4f281c2a297f554e3c190fb54ea516a5bbe01aca0bebaf9362f0aad9ad5724eb27054295b3bc69028a4ec4e44fa087650976ac7454e50617705270744ba29843e273c03257ffcd8035955b7e2eb9aa35544e026cf05b2c18ed1027c268558e5ce3e99abd04ce832800e40129a8b8f3887ab7e151bbcedc6743b56d906138fdbc46c92659222f06b8e07fd32ea05e57d4af462eb482bc6722bde5630f1e10f897a5d5c880cbbbddedf0b0ae95e412dded8fe3a5baef1920a3354298a0f800d7ae261363454ffbe07c27672dfc7beecd7a05e716b70a3eb97327064841b7b485bbc57f54a83bcf1b383717d84320941bff9b7a9a7247e2103b79cf617d80337667f1f8f46368ae488d76ccfa0dc76dce39cc51ee4f2ede5eb3e5a1b542dc5ea4a98cd6c9b7bec58a72852b040fd2498f69717d469d0c06ffba930e6fbe96b1819be2d985d453bc759d5095f754572d23aaee41087c0a1e8c1a7f56c0168049ed735a4260c708135fff6b58c3cfeb724ff97d03fe10480609b314072b39ce890c5a62dfa504069fac3b70e1ffa01699478717b8792000

private theorem big_cover_check : checkRange
    (fun i => decide (10000 ≤ i) || (bigCommon % (i+1) == 0)) 14 0 = true := by
  decide +kernel

theorem big_cover (d : ℕ) (hd : 2 ≤ d) (hb : d ≤ 10000) : d ∣ bigCommon := by
  have h := checkRange_sound big_cover_check (d-1) (by omega)
  simp only [Nat.zero_add] at h
  have hl : ¬ 10000 ≤ d-1 := by omega
  have eq : d-1+1=d := by omega
  simp only [hl,decide_false,Bool.false_or,eq,beq_iff_eq] at h
  exact Nat.dvd_of_mod_eq_zero h

end PrimeLadder

namespace PrimeLadder

private def smallPrimes : List ℕ := [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 293, 313, 317, 337, 349, 353, 373, 389, 397, 401, 409, 421, 433, 449, 457, 461, 509, 521, 541, 557, 569, 577, 593, 601, 613, 617, 641, 653, 661, 673, 677, 701, 709, 733, 757, 761, 769]

private theorem smallPrimes_valid : smallPrimes.all (fun r => decide (r.Prime ∧ r%4=1)) = true := by
  decide +kernel

private def binaryCheck (i : ℕ) : Bool :=
  let e := 3002+4*i
  smallPrimes.any (fun r => decide (r+2 ≤ e) && ((e-r).gcd smallCommon == 1))

private theorem checked_binary : checkRange
    (fun i => decide (24250 ≤ i) || binaryCheck i) 15 0 = true := by
  decide +kernel

theorem binary {e : ℕ} (low : 3000 ≤ e) (high : e ≤ 100000) (res : e%4 = 2) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r%4=1 ∧ s%4=1 ∧ e=r+s := by
  let i := (e-3002)/4
  have idx : i < 24250 := by dsimp [i]; omega
  have he : 3002+4*i=e := by dsimp [i]; omega
  have h := checkRange_sound checked_binary i (by omega)
  simp only [Nat.zero_add,show ¬24250 ≤ i by omega,decide_false,Bool.false_or] at h
  unfold binaryCheck at h
  rw [he,List.any_eq_true] at h
  obtain ⟨r,hr,good⟩ := h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at good
  have props := List.all_eq_true.mp smallPrimes_valid r hr
  simp only [decide_eq_true_eq] at props
  have hs : (e-r).sqrt ≤ 316 :=
    (Nat.sqrt_le_sqrt (show e-r ≤ 100000 by omega)).trans (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by decide)))
  exact ⟨r,e-r,props.1,prime_of_gcd (by omega) hs small_cover good.2,props.2,by omega,by omega⟩

end PrimeLadder

namespace PrimeLadder

private def pivot (j i : ℕ) := 96000*j+96501+4*i

private def pivotCheck (j : ℕ) : Bool :=
  (List.range 56).any (fun i => (pivot j i).gcd bigCommon == 1)

private theorem checked_pivots : checkRange
    (fun j => decide (1041 ≤ j) || pivotCheck j) 11 0 = true := by
  decide +kernel

theorem ladder (j : ℕ) (hj : j < 1041) :
    ∃ q : ℕ, q.Prime ∧ q%4=1 ∧ 96000*j+96501 ≤ q ∧ q ≤ 96000*j+96721 := by
  have h := checkRange_sound checked_pivots j (by omega)
  simp only [Nat.zero_add,show ¬1041 ≤ j by omega,decide_false,Bool.false_or] at h
  rw [pivotCheck,List.any_eq_true] at h
  obtain ⟨i,hi,coprime⟩ := h
  have idx := List.mem_range.mp hi
  have bound : pivot j i ≤ 100000000 := by dsimp [pivot]; omega
  have hs : (pivot j i).sqrt ≤ 10000 := (Nat.sqrt_le_sqrt bound).trans (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by decide)))
  refine ⟨pivot j i,prime_of_gcd (by dsimp [pivot]; omega) hs big_cover (beq_iff_eq.mp coprime),?_,?_,?_⟩ <;>
    dsimp [pivot] <;> omega

end PrimeLadder

namespace PrimeLadder

private def shortList : List ℕ := [5,13,17,29,37,41,53]
private theorem valid_short : shortList.all (fun r => decide (r.Prime ∧ r%4=1)) = true := by
  decide +kernel

private def tinyPrimes : List ℕ := [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 293, 313]

private theorem tinyPrimes_valid : tinyPrimes.all (fun r => decide r.Prime) = true := by
  decide +kernel

private def certifiedPrime (s : ℕ) : Bool :=
  tinyPrimes.contains s || (decide (2 ≤ s) && (s.gcd smallCommon == 1))

private theorem certifiedPrime_sound {s : ℕ} (bound : s ≤ 100000) (h : certifiedPrime s = true) : s.Prime := by
  simp only [certifiedPrime,Bool.or_eq_true,List.contains_iff_mem,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases h with mem|⟨hs,cop⟩
  · have all := tinyPrimes_valid
    simp only [List.all_eq_true,decide_eq_true_eq] at all
    exact all s mem
  · exact prime_of_gcd hs ((Nat.sqrt_le_sqrt bound).trans
      (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by decide)))) small_cover cop

private def shortCheck (i : ℕ) : Bool :=
  let n := 23+4*i
  shortList.any (fun q => shortList.any (fun r => decide (q+r ≤ n) && certifiedPrime (n-(q+r))))

private theorem checked_short : checkRange shortCheck 10 0 = true := by decide +kernel

theorem short_case {n : ℕ} (a : 23 ≤ n) (b : n ≤ 3007) (res : n%4=3) :
    ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ q%4=1 ∧ r%4=1 ∧ s%4=1 ∧ n=q+r+s := by
  let i := (n-23)/4
  have eq : 23+4*i=n := by dsimp [i]; omega
  have h := checkRange_sound checked_short i (by dsimp [i];omega)
  simp only [Nat.zero_add,shortCheck,eq,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨q,hq,r,hr,le,prime⟩ := h
  have props := valid_short
  simp only [List.all_eq_true,decide_eq_true_eq] at props
  have qgood := props q hq
  have rgood := props r hr
  exact ⟨q,r,n-(q+r),qgood.1,rgood.1,certifiedPrime_sound (by omega) prime,qgood.2,rgood.2,by omega,by omega⟩

end PrimeLadder

namespace PrimeLadder

/-- Scheuerle's representation holds on the whole residue class in this interval. -/
theorem finite_ternary {n : ℕ} (low : 23 ≤ n) (high : n ≤ 100000000) (res : n%4=3) :
    ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ q%4=1 ∧ r%4=1 ∧ s%4=1 ∧ n=q+r+s := by
  by_cases first : n ≤ 3007
  · exact short_case low first res
  have third : ∃ q, q.Prime ∧ q%4=1 ∧ 3000 ≤ n-q ∧ n-q ≤ 100000 := by
    by_cases small : n ≤ 100000
    · exact ⟨5,by decide,by decide,by omega,by omega⟩
    let j := (n-100000)/96000
    have idx : j < 1041 := by dsimp [j]; omega
    obtain ⟨q,prime,mod4,a,b⟩ := ladder j idx
    refine ⟨q,prime,mod4,?_,?_⟩ <;> dsimp [j] at a b <;> omega
  obtain ⟨q,prime,mod4,a,b⟩ := third
  obtain ⟨r,s,pr,ps,mr,ms,eq⟩ := binary a b (by omega)
  exact ⟨q,r,s,prime,pr,ps,mod4,mr,ms,by omega⟩

end PrimeLadder

theorem OMA.solution : OMA.R_oeis_a002145_R1_H1_R1.H1 := by
  intro p _ low high res _ _ _ _ _ _ _ _ _ _ _ _
  exact PrimeLadder.finite_ternary (by omega) high (by omega)
