import OMAReductions.R_oeis_a268112_R1_H2_R1_H2_R1
import Mathlib

/-!
OEIS A268112. Explicit harmonic digits for the two known Wolstenholme primes.
Credit: @Deldor14. The half-length recurrence and checkpoint values are
adapted from PairBlock, PairDigits, PairIdentity and PairSound in
https://github.com/Deldor14/open-math-agents/tree/fb0f6c4a0eaafb8b33e16c7c95e40fb9f976507f/supplements/2026-12-12/A330718-prime-power-towers
The kernel verifies every block. The independent computation at each index
uses just two residues modulo p^3.
-/
open OMA.S_oeis_a268112 OMA.R_oeis_a268112_R1_H2_R1_H2_R1

namespace Paired718

structure State where
  den : ℕ
  num : ℕ
deriving DecidableEq, Repr

def initial : State := ⟨1,0⟩
def term (p j : ℕ) := j*(p-j)

def advance (p m j : ℕ) (s : State) : State :=
  let t := term p j
  ⟨t*s.den%m, (t*s.num+s.den)%m⟩

def block (p m start : ℕ) (s : State) : ℕ → State
  | 0 => s
  | k+1 => advance p m (start+k) (block p m start s k)

theorem block_append (p m start a b : ℕ) (s : State) :
    block p m start s (a+b) = block p m (start+a) (block p m start s a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change advance p m (start+(a+b)) (block p m start s (a+b)) = advance p m ((start+a)+b) _
    rw [ih,Nat.add_assoc]

theorem extendBlock {p m n : ℕ} (size : ℕ) {s t : State}
    (prev : block p m 1 initial n = s) (next : block p m (1+n) s size = t) :
    block p m 1 initial (n+size) = t := by rw [block_append,prev,next]

def test (p c : ℕ) (s : State) : Prop := s.num % (p^3) = (s.den*c*p^2) % (p^3)
instance (p c : ℕ) (s : State) : Decidable (test p c s) := inferInstanceAs (Decidable (_ = _))

theorem test_of_block {p c : ℕ} {s : State}
    (h : block p (p^3) 1 initial ((p-1)/2) = s) (v : test p c s) :
    test p c (block p (p^3) 1 initial ((p-1)/2)) := h.symm ▸ v

end Paired718

namespace Paired718
open Finset

def den (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => term p (n+1)*den p n

def num (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => term p (n+1)*num p n+den p n

def part (p n : ℕ) : ℚ := ∑ j ∈ Icc 1 n, (term p j : ℚ)⁻¹

theorem correct (p m n : ℕ) :
    let s := block p m 1 initial n
    s.den ≡ den p n [MOD m] ∧ s.num ≡ num p n [MOD m] := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hd,hu⟩ := ih
    simp only [block,advance,den,num]
    rw [Nat.add_comm 1 n]
    exact ⟨(Nat.mod_modEq _ _).trans (hd.mul_left _),
      (Nat.mod_modEq _ _).trans ((hu.mul_left _).add hd)⟩

theorem den_unit {p n : ℕ} (hp : p.Prime) (lt : n<p) : ¬ p ∣ den p n := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    rw [den]
    have lt' : p-(n+1)<p := by omega
    have nd : ¬p ∣ n+1 := Nat.not_dvd_of_pos_of_lt (by omega) lt
    have nd' : ¬p ∣ p-(n+1) := Nat.not_dvd_of_pos_of_lt (by omega) lt'
    exact fun h => (hp.dvd_mul.mp h).elim (fun h => (hp.dvd_mul.mp h).elim nd nd') (ih (by omega))

theorem num_eq {p n : ℕ} (lt : n<p) : (num p n:ℚ) = den p n*part p n := by
  induction n with
  | zero => simp [num,den,part]
  | succ n ih =>
    have nz : (term p (n+1):ℚ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.succ_pos n) (by omega : 0 < p-(n+1))).ne'
    rw [num,den,part,sum_Icc_succ_top (by omega : 1≤n+1)]
    push_cast
    rw [ih (by omega)]
    unfold part
    field_simp
    <;> ring

/-- Pair the reciprocal of j with the reciprocal of p-j. -/
theorem paired {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    H (p-1) = p * part p ((p-1)/2) := by
  let h := (p-1)/2
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have split : p=2*h+1 := by dsimp [h];omega
  let s := Icc 1 h
  have iv : Icc 1 (p-1) = s ∪ s.image (fun i => p-i) := by
    ext j
    simp only [s,mem_union,mem_image,mem_Icc]
    constructor
    · rintro ⟨lo,hi⟩
      by_cases le : j≤h
      · exact Or.inl ⟨lo,le⟩
      · exact Or.inr ⟨p-j,⟨by omega,by omega⟩,by omega⟩
    · rintro (⟨_,_⟩|⟨j,⟨_,_⟩,rfl⟩) <;> constructor <;> omega
  have dis : Disjoint s (s.image (fun i=>p-i)) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨j,jmem,jeq⟩ := mem_image.mp hj
    change p-j=i at jeq
    have hi1 : i≤h := (mem_Icc.mp hi).2
    have hj1 : j≤h := (mem_Icc.mp jmem).2
    omega
  have inj : Set.InjOn (fun i:ℕ=>p-i) (s: Set ℕ) := by
    intro i hi j hj eq
    change p-i=p-j at eq
    have hi1 : i≤h := (mem_Icc.mp hi).2
    have hj1 : j≤h := (mem_Icc.mp hj).2
    omega
  rw [H,iv,sum_union dis,sum_image inj,←sum_add_distrib,part,mul_sum]
  apply sum_congr rfl
  intro j hj
  obtain ⟨lo,hi⟩ := mem_Icc.mp hj
  change j≤h at hi
  have jp : j≤p := by omega
  have jz : (j:ℚ)≠0 := by positivity
  have kz : (p:ℚ)-(j:ℚ)≠0 := by apply sub_ne_zero.mpr;exact_mod_cast (show p≠j by omega)
  rw [term,Nat.cast_mul,Nat.cast_sub jp]
  field_simp
  <;> ring


theorem digit {p c : ℕ} (hp : p.Prime) (big : 11 ≤ p)
    (v : Paired718.test p c (block p (p^3) 1 initial ((p-1)/2))) :
    (p:ℤ)^4 ∣ (H (p-1)-(c:ℚ)*(p:ℚ)^3).num := by
  letI : Fact p.Prime := ⟨hp⟩
  let n := (p-1)/2
  have lt : n<p := by dsimp [n];omega
  obtain ⟨hd,hu⟩ := correct p (p^3) n
  have modEq : den p n*c*p^2 ≡ num p n [MOD p^3] :=
    ((hd.mul_right c).mul_right _).symm.trans ((show _ ≡ _ [MOD p^3] from v.symm).trans hu)
  obtain ⟨k,hk⟩ := (Int.natCast_modEq_iff.mpr modEq).dvd
  have eq : (den p n:ℚ)*(H (p-1)-(c:ℚ)*(p:ℚ)^3)=(p:ℚ)^4*k := by
    have h : ((num p n:ℕ):ℚ)-((den p n*c*p^2:ℕ):ℚ)=(p:ℚ)^3*k := by exact_mod_cast hk
    rw [paired hp (by omega)]
    rw [num_eq lt] at h
    push_cast at h
    change (den p n:ℚ)*(p*part p n - (c:ℚ)*(p:ℚ)^3)=_
    linear_combination (p:ℚ)*h
  apply (OMA.R_oeis_a268112_R1_H2_R1_H2_R1.test hp (by decide : 0<4) _).mpr
  apply cancel_nat (den_unit hp lt)
  rw [eq]
  by_cases z : k=0
  · simp [z]
  right
  have pn : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  rw [padicValRat.mul (pow_ne_zero _ pn) (by exact_mod_cast z),padicValRat.pow,
    padicValRat.self hp.one_lt,padicValRat.of_int]
  simp

end Paired718

namespace Paired718





set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_16843_2048 : block 16843 4778134229107 1 initial 2048 = ⟨960641771691, 4525779997385⟩ :=
  extendBlock 2048 (rfl : block 16843 4778134229107 1 initial 0 = initial) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_16843_4096 : block 16843 4778134229107 1 initial 4096 = ⟨1403460753365, 733219599236⟩ :=
  extendBlock 2048 checkpoint_16843_2048 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_16843_6144 : block 16843 4778134229107 1 initial 6144 = ⟨591298411298, 4187415012632⟩ :=
  extendBlock 2048 checkpoint_16843_4096 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_16843_8192 : block 16843 4778134229107 1 initial 8192 = ⟨2834073564149, 874123690453⟩ :=
  extendBlock 2048 checkpoint_16843_6144 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_16843_8421 : block 16843 4778134229107 1 initial 8421 = ⟨169067457020, 1917721747240⟩ :=
  extendBlock 229 checkpoint_16843_8192 (by decide +kernel)

theorem computed_16843 : test 16843 10083 (block 16843 (16843^3) 1 initial ((16843-1)/2)) :=
  test_of_block checkpoint_16843_8421 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_2048 : block 2124679 9591355234978298839 1 initial 2048 = ⟨4173066408630741279, 341372966183990141⟩ :=
  extendBlock 2048 (rfl : block 2124679 9591355234978298839 1 initial 0 = initial) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_4096 : block 2124679 9591355234978298839 1 initial 4096 = ⟨3905932238251715199, 8747208876575215848⟩ :=
  extendBlock 2048 checkpoint_2124679_2048 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_6144 : block 2124679 9591355234978298839 1 initial 6144 = ⟨7971015212541187667, 690066869481913039⟩ :=
  extendBlock 2048 checkpoint_2124679_4096 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_8192 : block 2124679 9591355234978298839 1 initial 8192 = ⟨2649928980845734773, 9585526407584028910⟩ :=
  extendBlock 2048 checkpoint_2124679_6144 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_10240 : block 2124679 9591355234978298839 1 initial 10240 = ⟨1648421977101980176, 5261809783228008526⟩ :=
  extendBlock 2048 checkpoint_2124679_8192 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_12288 : block 2124679 9591355234978298839 1 initial 12288 = ⟨2262438835460832882, 2595538335492003415⟩ :=
  extendBlock 2048 checkpoint_2124679_10240 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_14336 : block 2124679 9591355234978298839 1 initial 14336 = ⟨6309465240171949078, 1442999140796393460⟩ :=
  extendBlock 2048 checkpoint_2124679_12288 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_16384 : block 2124679 9591355234978298839 1 initial 16384 = ⟨1922542921812414383, 4301285752676384556⟩ :=
  extendBlock 2048 checkpoint_2124679_14336 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_18432 : block 2124679 9591355234978298839 1 initial 18432 = ⟨4466444909533571745, 971726061889235744⟩ :=
  extendBlock 2048 checkpoint_2124679_16384 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_20480 : block 2124679 9591355234978298839 1 initial 20480 = ⟨6701565228012283797, 1997396709419177147⟩ :=
  extendBlock 2048 checkpoint_2124679_18432 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_22528 : block 2124679 9591355234978298839 1 initial 22528 = ⟨3717195826024032815, 4601147686437974527⟩ :=
  extendBlock 2048 checkpoint_2124679_20480 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_24576 : block 2124679 9591355234978298839 1 initial 24576 = ⟨4692821231561830007, 931291941856363425⟩ :=
  extendBlock 2048 checkpoint_2124679_22528 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_26624 : block 2124679 9591355234978298839 1 initial 26624 = ⟨4950601569493511695, 6577117647065367738⟩ :=
  extendBlock 2048 checkpoint_2124679_24576 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_28672 : block 2124679 9591355234978298839 1 initial 28672 = ⟨1165446743392874178, 1563543974565583154⟩ :=
  extendBlock 2048 checkpoint_2124679_26624 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_30720 : block 2124679 9591355234978298839 1 initial 30720 = ⟨2565778868284873028, 7744997059895845510⟩ :=
  extendBlock 2048 checkpoint_2124679_28672 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_32768 : block 2124679 9591355234978298839 1 initial 32768 = ⟨9135981620121052573, 42297382233672637⟩ :=
  extendBlock 2048 checkpoint_2124679_30720 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_34816 : block 2124679 9591355234978298839 1 initial 34816 = ⟨3492301420933254182, 2094771348277575149⟩ :=
  extendBlock 2048 checkpoint_2124679_32768 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_36864 : block 2124679 9591355234978298839 1 initial 36864 = ⟨5340081616773176950, 8896878913989717773⟩ :=
  extendBlock 2048 checkpoint_2124679_34816 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_38912 : block 2124679 9591355234978298839 1 initial 38912 = ⟨7020486097719358986, 1846219681886179362⟩ :=
  extendBlock 2048 checkpoint_2124679_36864 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_40960 : block 2124679 9591355234978298839 1 initial 40960 = ⟨940738131797846029, 1059899313183596289⟩ :=
  extendBlock 2048 checkpoint_2124679_38912 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_43008 : block 2124679 9591355234978298839 1 initial 43008 = ⟨841107659268151251, 530470957248064823⟩ :=
  extendBlock 2048 checkpoint_2124679_40960 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_45056 : block 2124679 9591355234978298839 1 initial 45056 = ⟨2726010859977202540, 2660283477525818361⟩ :=
  extendBlock 2048 checkpoint_2124679_43008 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_47104 : block 2124679 9591355234978298839 1 initial 47104 = ⟨4485727326010312907, 977461151153612179⟩ :=
  extendBlock 2048 checkpoint_2124679_45056 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_49152 : block 2124679 9591355234978298839 1 initial 49152 = ⟨1613993673178986145, 3857663122838322862⟩ :=
  extendBlock 2048 checkpoint_2124679_47104 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_51200 : block 2124679 9591355234978298839 1 initial 51200 = ⟨718287258803141780, 4270613900476168818⟩ :=
  extendBlock 2048 checkpoint_2124679_49152 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_53248 : block 2124679 9591355234978298839 1 initial 53248 = ⟨3273174145233904646, 3354920286880868299⟩ :=
  extendBlock 2048 checkpoint_2124679_51200 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_55296 : block 2124679 9591355234978298839 1 initial 55296 = ⟨7371271720098596925, 9257378590900342614⟩ :=
  extendBlock 2048 checkpoint_2124679_53248 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_57344 : block 2124679 9591355234978298839 1 initial 57344 = ⟨3603093211137203556, 700392423014155213⟩ :=
  extendBlock 2048 checkpoint_2124679_55296 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_59392 : block 2124679 9591355234978298839 1 initial 59392 = ⟨2244816925896440584, 1409608381122801684⟩ :=
  extendBlock 2048 checkpoint_2124679_57344 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_61440 : block 2124679 9591355234978298839 1 initial 61440 = ⟨1222631709702150519, 5374357602223783236⟩ :=
  extendBlock 2048 checkpoint_2124679_59392 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_63488 : block 2124679 9591355234978298839 1 initial 63488 = ⟨6774318884422658693, 5049020262633847863⟩ :=
  extendBlock 2048 checkpoint_2124679_61440 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_65536 : block 2124679 9591355234978298839 1 initial 65536 = ⟨7388861436438787952, 9490133081010468483⟩ :=
  extendBlock 2048 checkpoint_2124679_63488 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_67584 : block 2124679 9591355234978298839 1 initial 67584 = ⟨9076896772005288693, 5729499947754669279⟩ :=
  extendBlock 2048 checkpoint_2124679_65536 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_69632 : block 2124679 9591355234978298839 1 initial 69632 = ⟨8758638411155358288, 7595055561526769323⟩ :=
  extendBlock 2048 checkpoint_2124679_67584 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_71680 : block 2124679 9591355234978298839 1 initial 71680 = ⟨7375151886976485687, 2687758227452643912⟩ :=
  extendBlock 2048 checkpoint_2124679_69632 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_73728 : block 2124679 9591355234978298839 1 initial 73728 = ⟨9008975041889739037, 6553134470798472572⟩ :=
  extendBlock 2048 checkpoint_2124679_71680 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_75776 : block 2124679 9591355234978298839 1 initial 75776 = ⟨7078975860929405806, 3854086817263242135⟩ :=
  extendBlock 2048 checkpoint_2124679_73728 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_77824 : block 2124679 9591355234978298839 1 initial 77824 = ⟨433063590018006350, 2196073928901791977⟩ :=
  extendBlock 2048 checkpoint_2124679_75776 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_79872 : block 2124679 9591355234978298839 1 initial 79872 = ⟨5404685585631462925, 4100424621246254493⟩ :=
  extendBlock 2048 checkpoint_2124679_77824 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_81920 : block 2124679 9591355234978298839 1 initial 81920 = ⟨1483215007600094412, 5423218000278582868⟩ :=
  extendBlock 2048 checkpoint_2124679_79872 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_83968 : block 2124679 9591355234978298839 1 initial 83968 = ⟨3726643092520961639, 6927264358943377841⟩ :=
  extendBlock 2048 checkpoint_2124679_81920 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_86016 : block 2124679 9591355234978298839 1 initial 86016 = ⟨4773649263357974557, 5964245192013010020⟩ :=
  extendBlock 2048 checkpoint_2124679_83968 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_88064 : block 2124679 9591355234978298839 1 initial 88064 = ⟨7544843359154943540, 3410151058893133909⟩ :=
  extendBlock 2048 checkpoint_2124679_86016 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_90112 : block 2124679 9591355234978298839 1 initial 90112 = ⟨5280716403272114916, 1670960811705312686⟩ :=
  extendBlock 2048 checkpoint_2124679_88064 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_92160 : block 2124679 9591355234978298839 1 initial 92160 = ⟨8739789954401759942, 9011249751468483583⟩ :=
  extendBlock 2048 checkpoint_2124679_90112 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_94208 : block 2124679 9591355234978298839 1 initial 94208 = ⟨8434610843190894746, 2305534816981832908⟩ :=
  extendBlock 2048 checkpoint_2124679_92160 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_96256 : block 2124679 9591355234978298839 1 initial 96256 = ⟨3278521876142655217, 2002772784403814591⟩ :=
  extendBlock 2048 checkpoint_2124679_94208 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_98304 : block 2124679 9591355234978298839 1 initial 98304 = ⟨1105896237968380773, 1524905110828742447⟩ :=
  extendBlock 2048 checkpoint_2124679_96256 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_100352 : block 2124679 9591355234978298839 1 initial 100352 = ⟨7026887431820280040, 9449135204942186009⟩ :=
  extendBlock 2048 checkpoint_2124679_98304 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_102400 : block 2124679 9591355234978298839 1 initial 102400 = ⟨1931944997756339068, 4058516199541378306⟩ :=
  extendBlock 2048 checkpoint_2124679_100352 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_104448 : block 2124679 9591355234978298839 1 initial 104448 = ⟨6828983031910604289, 2638102662042331803⟩ :=
  extendBlock 2048 checkpoint_2124679_102400 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_106496 : block 2124679 9591355234978298839 1 initial 106496 = ⟨6397742661653191926, 4447397154537304958⟩ :=
  extendBlock 2048 checkpoint_2124679_104448 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_108544 : block 2124679 9591355234978298839 1 initial 108544 = ⟨484597664104979742, 1543156115432059605⟩ :=
  extendBlock 2048 checkpoint_2124679_106496 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_110592 : block 2124679 9591355234978298839 1 initial 110592 = ⟨2512818643886314156, 488093768876100622⟩ :=
  extendBlock 2048 checkpoint_2124679_108544 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_112640 : block 2124679 9591355234978298839 1 initial 112640 = ⟨5538194684412102507, 7449497196123405518⟩ :=
  extendBlock 2048 checkpoint_2124679_110592 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_114688 : block 2124679 9591355234978298839 1 initial 114688 = ⟨6688631624719441702, 2391925100704047394⟩ :=
  extendBlock 2048 checkpoint_2124679_112640 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_116736 : block 2124679 9591355234978298839 1 initial 116736 = ⟨9535327580230317625, 839944101771407417⟩ :=
  extendBlock 2048 checkpoint_2124679_114688 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_118784 : block 2124679 9591355234978298839 1 initial 118784 = ⟨4604661380887942897, 8419134833729510372⟩ :=
  extendBlock 2048 checkpoint_2124679_116736 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_120832 : block 2124679 9591355234978298839 1 initial 120832 = ⟨3736089172444539965, 9182802794981834144⟩ :=
  extendBlock 2048 checkpoint_2124679_118784 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_122880 : block 2124679 9591355234978298839 1 initial 122880 = ⟨7403574768271606252, 8055459516949697623⟩ :=
  extendBlock 2048 checkpoint_2124679_120832 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_124928 : block 2124679 9591355234978298839 1 initial 124928 = ⟨2560384165397263047, 4861276858304268247⟩ :=
  extendBlock 2048 checkpoint_2124679_122880 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_126976 : block 2124679 9591355234978298839 1 initial 126976 = ⟨1069405666027710601, 4650459591076660710⟩ :=
  extendBlock 2048 checkpoint_2124679_124928 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_129024 : block 2124679 9591355234978298839 1 initial 129024 = ⟨7317344517479943412, 3124247639985231234⟩ :=
  extendBlock 2048 checkpoint_2124679_126976 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_131072 : block 2124679 9591355234978298839 1 initial 131072 = ⟨6224972458230208520, 8383628436357017777⟩ :=
  extendBlock 2048 checkpoint_2124679_129024 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_133120 : block 2124679 9591355234978298839 1 initial 133120 = ⟨2365891537158577555, 2788616480924969876⟩ :=
  extendBlock 2048 checkpoint_2124679_131072 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_135168 : block 2124679 9591355234978298839 1 initial 135168 = ⟨6900820937790478269, 4580315267070772769⟩ :=
  extendBlock 2048 checkpoint_2124679_133120 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_137216 : block 2124679 9591355234978298839 1 initial 137216 = ⟨8984125400456102873, 8470890895134988179⟩ :=
  extendBlock 2048 checkpoint_2124679_135168 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_139264 : block 2124679 9591355234978298839 1 initial 139264 = ⟨4470138968248592963, 8760125265507531785⟩ :=
  extendBlock 2048 checkpoint_2124679_137216 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_141312 : block 2124679 9591355234978298839 1 initial 141312 = ⟨4404918345052063418, 5446790800812999464⟩ :=
  extendBlock 2048 checkpoint_2124679_139264 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_143360 : block 2124679 9591355234978298839 1 initial 143360 = ⟨7152810840151517167, 6692408327390599163⟩ :=
  extendBlock 2048 checkpoint_2124679_141312 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_145408 : block 2124679 9591355234978298839 1 initial 145408 = ⟨1294675142627116392, 3777335854365001345⟩ :=
  extendBlock 2048 checkpoint_2124679_143360 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_147456 : block 2124679 9591355234978298839 1 initial 147456 = ⟨88101206280489341, 1422449506077102974⟩ :=
  extendBlock 2048 checkpoint_2124679_145408 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_149504 : block 2124679 9591355234978298839 1 initial 149504 = ⟨2541460797015188215, 6691943067863044068⟩ :=
  extendBlock 2048 checkpoint_2124679_147456 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_151552 : block 2124679 9591355234978298839 1 initial 151552 = ⟨1396839950044196273, 748021699795598488⟩ :=
  extendBlock 2048 checkpoint_2124679_149504 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_153600 : block 2124679 9591355234978298839 1 initial 153600 = ⟨2333421414224505214, 9426924995977771304⟩ :=
  extendBlock 2048 checkpoint_2124679_151552 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_155648 : block 2124679 9591355234978298839 1 initial 155648 = ⟨8702201884146483853, 8657174350480286379⟩ :=
  extendBlock 2048 checkpoint_2124679_153600 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_157696 : block 2124679 9591355234978298839 1 initial 157696 = ⟨5008424515108858467, 549557955818105007⟩ :=
  extendBlock 2048 checkpoint_2124679_155648 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_159744 : block 2124679 9591355234978298839 1 initial 159744 = ⟨7161932410042508599, 6939848098535252635⟩ :=
  extendBlock 2048 checkpoint_2124679_157696 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_161792 : block 2124679 9591355234978298839 1 initial 161792 = ⟨395871567009414782, 4259148032602043039⟩ :=
  extendBlock 2048 checkpoint_2124679_159744 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_163840 : block 2124679 9591355234978298839 1 initial 163840 = ⟨7224992251856435388, 8164602918937996536⟩ :=
  extendBlock 2048 checkpoint_2124679_161792 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_165888 : block 2124679 9591355234978298839 1 initial 165888 = ⟨4915055516972555421, 580712924102707108⟩ :=
  extendBlock 2048 checkpoint_2124679_163840 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_167936 : block 2124679 9591355234978298839 1 initial 167936 = ⟨1446228367217480912, 2924980021703399940⟩ :=
  extendBlock 2048 checkpoint_2124679_165888 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_169984 : block 2124679 9591355234978298839 1 initial 169984 = ⟨2261279152885196050, 3399482042336477578⟩ :=
  extendBlock 2048 checkpoint_2124679_167936 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_172032 : block 2124679 9591355234978298839 1 initial 172032 = ⟨345886065946751434, 4729467978027047280⟩ :=
  extendBlock 2048 checkpoint_2124679_169984 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_174080 : block 2124679 9591355234978298839 1 initial 174080 = ⟨9539141489837454386, 7663020312025494107⟩ :=
  extendBlock 2048 checkpoint_2124679_172032 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_176128 : block 2124679 9591355234978298839 1 initial 176128 = ⟨950715371456095630, 6470830007766540210⟩ :=
  extendBlock 2048 checkpoint_2124679_174080 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_178176 : block 2124679 9591355234978298839 1 initial 178176 = ⟨6178945497254665210, 679232571568140688⟩ :=
  extendBlock 2048 checkpoint_2124679_176128 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_180224 : block 2124679 9591355234978298839 1 initial 180224 = ⟨2899491034736845496, 8212587496876310160⟩ :=
  extendBlock 2048 checkpoint_2124679_178176 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_182272 : block 2124679 9591355234978298839 1 initial 182272 = ⟨4817900875637349782, 6283600116886211725⟩ :=
  extendBlock 2048 checkpoint_2124679_180224 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_184320 : block 2124679 9591355234978298839 1 initial 184320 = ⟨3823677731792528343, 9590668338035286262⟩ :=
  extendBlock 2048 checkpoint_2124679_182272 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_186368 : block 2124679 9591355234978298839 1 initial 186368 = ⟨6702305158730320867, 48247320306339089⟩ :=
  extendBlock 2048 checkpoint_2124679_184320 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_188416 : block 2124679 9591355234978298839 1 initial 188416 = ⟨104004305703071315, 7380863486712465287⟩ :=
  extendBlock 2048 checkpoint_2124679_186368 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_190464 : block 2124679 9591355234978298839 1 initial 190464 = ⟨4418291702256335956, 7804653530655151858⟩ :=
  extendBlock 2048 checkpoint_2124679_188416 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_192512 : block 2124679 9591355234978298839 1 initial 192512 = ⟨4045412550267302484, 7918203775944549490⟩ :=
  extendBlock 2048 checkpoint_2124679_190464 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_194560 : block 2124679 9591355234978298839 1 initial 194560 = ⟨8028639196112477641, 5085931366116576519⟩ :=
  extendBlock 2048 checkpoint_2124679_192512 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_196608 : block 2124679 9591355234978298839 1 initial 196608 = ⟨3904208506009947162, 3930465001931806020⟩ :=
  extendBlock 2048 checkpoint_2124679_194560 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_198656 : block 2124679 9591355234978298839 1 initial 198656 = ⟨2307313860116458112, 1267469849039070602⟩ :=
  extendBlock 2048 checkpoint_2124679_196608 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_200704 : block 2124679 9591355234978298839 1 initial 200704 = ⟨9117458811284542316, 4789765970065818830⟩ :=
  extendBlock 2048 checkpoint_2124679_198656 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_202752 : block 2124679 9591355234978298839 1 initial 202752 = ⟨7858832401075755372, 9024877857250442258⟩ :=
  extendBlock 2048 checkpoint_2124679_200704 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_204800 : block 2124679 9591355234978298839 1 initial 204800 = ⟨8632256367198116124, 6299088654022084528⟩ :=
  extendBlock 2048 checkpoint_2124679_202752 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_206848 : block 2124679 9591355234978298839 1 initial 206848 = ⟨3618291115362729431, 469876362741181426⟩ :=
  extendBlock 2048 checkpoint_2124679_204800 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_208896 : block 2124679 9591355234978298839 1 initial 208896 = ⟨1558855711805040179, 7571783991111261293⟩ :=
  extendBlock 2048 checkpoint_2124679_206848 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_210944 : block 2124679 9591355234978298839 1 initial 210944 = ⟨9285230610294271646, 787051225401397507⟩ :=
  extendBlock 2048 checkpoint_2124679_208896 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_212992 : block 2124679 9591355234978298839 1 initial 212992 = ⟨34446495324223622, 8342624000915509749⟩ :=
  extendBlock 2048 checkpoint_2124679_210944 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_215040 : block 2124679 9591355234978298839 1 initial 215040 = ⟨5914576979227812947, 1256834693170730062⟩ :=
  extendBlock 2048 checkpoint_2124679_212992 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_217088 : block 2124679 9591355234978298839 1 initial 217088 = ⟨3161571872025728266, 5134453598144319747⟩ :=
  extendBlock 2048 checkpoint_2124679_215040 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_219136 : block 2124679 9591355234978298839 1 initial 219136 = ⟨6080927884868843090, 2509521142827712020⟩ :=
  extendBlock 2048 checkpoint_2124679_217088 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_221184 : block 2124679 9591355234978298839 1 initial 221184 = ⟨374864578407425334, 940432264126226727⟩ :=
  extendBlock 2048 checkpoint_2124679_219136 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_223232 : block 2124679 9591355234978298839 1 initial 223232 = ⟨607134809764754300, 2551826673356520039⟩ :=
  extendBlock 2048 checkpoint_2124679_221184 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_225280 : block 2124679 9591355234978298839 1 initial 225280 = ⟨9493645068596151623, 5995624059413471960⟩ :=
  extendBlock 2048 checkpoint_2124679_223232 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_227328 : block 2124679 9591355234978298839 1 initial 227328 = ⟨5553450479527337546, 8863589445036123831⟩ :=
  extendBlock 2048 checkpoint_2124679_225280 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_229376 : block 2124679 9591355234978298839 1 initial 229376 = ⟨3168687708644879596, 3035566560415555989⟩ :=
  extendBlock 2048 checkpoint_2124679_227328 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_231424 : block 2124679 9591355234978298839 1 initial 231424 = ⟨4055644499341403605, 6100535378909544877⟩ :=
  extendBlock 2048 checkpoint_2124679_229376 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_233472 : block 2124679 9591355234978298839 1 initial 233472 = ⟨3668511970376423267, 3673019953908945726⟩ :=
  extendBlock 2048 checkpoint_2124679_231424 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_235520 : block 2124679 9591355234978298839 1 initial 235520 = ⟨5371283394721254347, 5379407431419927944⟩ :=
  extendBlock 2048 checkpoint_2124679_233472 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_237568 : block 2124679 9591355234978298839 1 initial 237568 = ⟨336433645278154914, 1850603657555778781⟩ :=
  extendBlock 2048 checkpoint_2124679_235520 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_239616 : block 2124679 9591355234978298839 1 initial 239616 = ⟨5599036030030180047, 5100008246654972736⟩ :=
  extendBlock 2048 checkpoint_2124679_237568 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_241664 : block 2124679 9591355234978298839 1 initial 241664 = ⟨8468073900511359007, 7244261282519449284⟩ :=
  extendBlock 2048 checkpoint_2124679_239616 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_243712 : block 2124679 9591355234978298839 1 initial 243712 = ⟨7401206659877557751, 4131139405191414292⟩ :=
  extendBlock 2048 checkpoint_2124679_241664 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_245760 : block 2124679 9591355234978298839 1 initial 245760 = ⟨1079357436022101344, 7652248294223157003⟩ :=
  extendBlock 2048 checkpoint_2124679_243712 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_247808 : block 2124679 9591355234978298839 1 initial 247808 = ⟨6719425125820977342, 5969508319656084917⟩ :=
  extendBlock 2048 checkpoint_2124679_245760 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_249856 : block 2124679 9591355234978298839 1 initial 249856 = ⟨3913235001055733000, 3747707143085744929⟩ :=
  extendBlock 2048 checkpoint_2124679_247808 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_251904 : block 2124679 9591355234978298839 1 initial 251904 = ⟨4557338461335500500, 7303788006375949624⟩ :=
  extendBlock 2048 checkpoint_2124679_249856 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_253952 : block 2124679 9591355234978298839 1 initial 253952 = ⟨5138582373791501398, 5609312878307592099⟩ :=
  extendBlock 2048 checkpoint_2124679_251904 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_256000 : block 2124679 9591355234978298839 1 initial 256000 = ⟨5638940490919990542, 9455867677702449623⟩ :=
  extendBlock 2048 checkpoint_2124679_253952 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_258048 : block 2124679 9591355234978298839 1 initial 258048 = ⟨9567513125279860956, 8946242880848559790⟩ :=
  extendBlock 2048 checkpoint_2124679_256000 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_260096 : block 2124679 9591355234978298839 1 initial 260096 = ⟨753807632309008938, 5738330129006264988⟩ :=
  extendBlock 2048 checkpoint_2124679_258048 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_262144 : block 2124679 9591355234978298839 1 initial 262144 = ⟨5872111332084762941, 7769868796438275895⟩ :=
  extendBlock 2048 checkpoint_2124679_260096 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_264192 : block 2124679 9591355234978298839 1 initial 264192 = ⟨6919452876089547027, 314017562622152112⟩ :=
  extendBlock 2048 checkpoint_2124679_262144 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_266240 : block 2124679 9591355234978298839 1 initial 266240 = ⟨5028541687197857504, 4325913127707938019⟩ :=
  extendBlock 2048 checkpoint_2124679_264192 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_268288 : block 2124679 9591355234978298839 1 initial 268288 = ⟨1424569988949455079, 6439378106328595408⟩ :=
  extendBlock 2048 checkpoint_2124679_266240 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_270336 : block 2124679 9591355234978298839 1 initial 270336 = ⟨4626757474598282544, 7017664462657029861⟩ :=
  extendBlock 2048 checkpoint_2124679_268288 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_272384 : block 2124679 9591355234978298839 1 initial 272384 = ⟨4164322081432283182, 3225630136499148690⟩ :=
  extendBlock 2048 checkpoint_2124679_270336 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_274432 : block 2124679 9591355234978298839 1 initial 274432 = ⟨9558032217240920222, 3314008566692925195⟩ :=
  extendBlock 2048 checkpoint_2124679_272384 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_276480 : block 2124679 9591355234978298839 1 initial 276480 = ⟨6456433506044363135, 8373949179254505432⟩ :=
  extendBlock 2048 checkpoint_2124679_274432 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_278528 : block 2124679 9591355234978298839 1 initial 278528 = ⟨4908004657167988646, 5518045507378070796⟩ :=
  extendBlock 2048 checkpoint_2124679_276480 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_280576 : block 2124679 9591355234978298839 1 initial 280576 = ⟨1729938063958860556, 268145392544465243⟩ :=
  extendBlock 2048 checkpoint_2124679_278528 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_282624 : block 2124679 9591355234978298839 1 initial 282624 = ⟨8783236420281039045, 8464774075507580507⟩ :=
  extendBlock 2048 checkpoint_2124679_280576 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_284672 : block 2124679 9591355234978298839 1 initial 284672 = ⟨6377135331471083742, 1879563093146346161⟩ :=
  extendBlock 2048 checkpoint_2124679_282624 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_286720 : block 2124679 9591355234978298839 1 initial 286720 = ⟨9427430876997901538, 1661431283412484237⟩ :=
  extendBlock 2048 checkpoint_2124679_284672 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_288768 : block 2124679 9591355234978298839 1 initial 288768 = ⟨2517054136023139317, 2328396777558204723⟩ :=
  extendBlock 2048 checkpoint_2124679_286720 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_290816 : block 2124679 9591355234978298839 1 initial 290816 = ⟨53092320519173353, 4018546530466676007⟩ :=
  extendBlock 2048 checkpoint_2124679_288768 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_292864 : block 2124679 9591355234978298839 1 initial 292864 = ⟨8180286804893791856, 9568903961847256757⟩ :=
  extendBlock 2048 checkpoint_2124679_290816 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_294912 : block 2124679 9591355234978298839 1 initial 294912 = ⟨8073401091425856850, 8999713143438554440⟩ :=
  extendBlock 2048 checkpoint_2124679_292864 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_296960 : block 2124679 9591355234978298839 1 initial 296960 = ⟨5514666551158648963, 670119259643620335⟩ :=
  extendBlock 2048 checkpoint_2124679_294912 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_299008 : block 2124679 9591355234978298839 1 initial 299008 = ⟨9187987519697024826, 6353312794968260855⟩ :=
  extendBlock 2048 checkpoint_2124679_296960 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_301056 : block 2124679 9591355234978298839 1 initial 301056 = ⟨7501589996030921022, 8339061634824868903⟩ :=
  extendBlock 2048 checkpoint_2124679_299008 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_303104 : block 2124679 9591355234978298839 1 initial 303104 = ⟨2500527793367728696, 4208691980344384049⟩ :=
  extendBlock 2048 checkpoint_2124679_301056 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_305152 : block 2124679 9591355234978298839 1 initial 305152 = ⟨354723127715328933, 8381817303235727307⟩ :=
  extendBlock 2048 checkpoint_2124679_303104 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_307200 : block 2124679 9591355234978298839 1 initial 307200 = ⟨8791500793301704596, 1320342738140662423⟩ :=
  extendBlock 2048 checkpoint_2124679_305152 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_309248 : block 2124679 9591355234978298839 1 initial 309248 = ⟨5748877623609914396, 1036229673953936340⟩ :=
  extendBlock 2048 checkpoint_2124679_307200 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_311296 : block 2124679 9591355234978298839 1 initial 311296 = ⟨5501419164690139882, 1558313602734651139⟩ :=
  extendBlock 2048 checkpoint_2124679_309248 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_313344 : block 2124679 9591355234978298839 1 initial 313344 = ⟨952919506810526924, 3294174875335810190⟩ :=
  extendBlock 2048 checkpoint_2124679_311296 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_315392 : block 2124679 9591355234978298839 1 initial 315392 = ⟨7211775344389432694, 7223689796858852768⟩ :=
  extendBlock 2048 checkpoint_2124679_313344 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_317440 : block 2124679 9591355234978298839 1 initial 317440 = ⟨8308398451767886701, 7262923355625946149⟩ :=
  extendBlock 2048 checkpoint_2124679_315392 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_319488 : block 2124679 9591355234978298839 1 initial 319488 = ⟨5339891387461327940, 3351727077016583878⟩ :=
  extendBlock 2048 checkpoint_2124679_317440 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_321536 : block 2124679 9591355234978298839 1 initial 321536 = ⟨7789852546922971890, 8221184239408696632⟩ :=
  extendBlock 2048 checkpoint_2124679_319488 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_323584 : block 2124679 9591355234978298839 1 initial 323584 = ⟨8820292345155731300, 4049048095312680798⟩ :=
  extendBlock 2048 checkpoint_2124679_321536 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_325632 : block 2124679 9591355234978298839 1 initial 325632 = ⟨273177004986195929, 3347470577612878985⟩ :=
  extendBlock 2048 checkpoint_2124679_323584 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_327680 : block 2124679 9591355234978298839 1 initial 327680 = ⟨1637448077762942750, 2598228998940669864⟩ :=
  extendBlock 2048 checkpoint_2124679_325632 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_329728 : block 2124679 9591355234978298839 1 initial 329728 = ⟨6828372430306160009, 1846575070805563698⟩ :=
  extendBlock 2048 checkpoint_2124679_327680 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_331776 : block 2124679 9591355234978298839 1 initial 331776 = ⟨5637458846961409811, 7746691386910785002⟩ :=
  extendBlock 2048 checkpoint_2124679_329728 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_333824 : block 2124679 9591355234978298839 1 initial 333824 = ⟨8653646030556069126, 1662590143548171859⟩ :=
  extendBlock 2048 checkpoint_2124679_331776 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_335872 : block 2124679 9591355234978298839 1 initial 335872 = ⟨9136250491124084380, 2511313875381689114⟩ :=
  extendBlock 2048 checkpoint_2124679_333824 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_337920 : block 2124679 9591355234978298839 1 initial 337920 = ⟨8403377707792680012, 4871816991074006388⟩ :=
  extendBlock 2048 checkpoint_2124679_335872 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_339968 : block 2124679 9591355234978298839 1 initial 339968 = ⟨6814914010266228103, 6070730352965250531⟩ :=
  extendBlock 2048 checkpoint_2124679_337920 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_342016 : block 2124679 9591355234978298839 1 initial 342016 = ⟨5701497182676278976, 8255220921372552608⟩ :=
  extendBlock 2048 checkpoint_2124679_339968 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_344064 : block 2124679 9591355234978298839 1 initial 344064 = ⟨5669010343106933223, 9155617276983822055⟩ :=
  extendBlock 2048 checkpoint_2124679_342016 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_346112 : block 2124679 9591355234978298839 1 initial 346112 = ⟨5989507794755632234, 8719266127473213689⟩ :=
  extendBlock 2048 checkpoint_2124679_344064 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_348160 : block 2124679 9591355234978298839 1 initial 348160 = ⟨3284830258022303626, 5208329037941394203⟩ :=
  extendBlock 2048 checkpoint_2124679_346112 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_350208 : block 2124679 9591355234978298839 1 initial 350208 = ⟨8556959009894932734, 1791853086422611607⟩ :=
  extendBlock 2048 checkpoint_2124679_348160 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_352256 : block 2124679 9591355234978298839 1 initial 352256 = ⟨8466191045212395162, 9195494814937504136⟩ :=
  extendBlock 2048 checkpoint_2124679_350208 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_354304 : block 2124679 9591355234978298839 1 initial 354304 = ⟨7215558714830894103, 5267464302681878271⟩ :=
  extendBlock 2048 checkpoint_2124679_352256 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_356352 : block 2124679 9591355234978298839 1 initial 356352 = ⟨8918083799609219522, 9399229352859290008⟩ :=
  extendBlock 2048 checkpoint_2124679_354304 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_358400 : block 2124679 9591355234978298839 1 initial 358400 = ⟨7808235472660537271, 8703192784445974173⟩ :=
  extendBlock 2048 checkpoint_2124679_356352 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_360448 : block 2124679 9591355234978298839 1 initial 360448 = ⟨6904457694244028175, 8694254231472557878⟩ :=
  extendBlock 2048 checkpoint_2124679_358400 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_362496 : block 2124679 9591355234978298839 1 initial 362496 = ⟨986366417956985002, 537545390858907247⟩ :=
  extendBlock 2048 checkpoint_2124679_360448 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_364544 : block 2124679 9591355234978298839 1 initial 364544 = ⟨3742343682843789277, 1334859926410586737⟩ :=
  extendBlock 2048 checkpoint_2124679_362496 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_366592 : block 2124679 9591355234978298839 1 initial 366592 = ⟨1359312190920420144, 8943118490086240492⟩ :=
  extendBlock 2048 checkpoint_2124679_364544 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_368640 : block 2124679 9591355234978298839 1 initial 368640 = ⟨4648811981597429649, 8238589885994492973⟩ :=
  extendBlock 2048 checkpoint_2124679_366592 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_370688 : block 2124679 9591355234978298839 1 initial 370688 = ⟨7392099496846585965, 2628310392065878201⟩ :=
  extendBlock 2048 checkpoint_2124679_368640 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_372736 : block 2124679 9591355234978298839 1 initial 372736 = ⟨7300340721887161887, 551039531933067383⟩ :=
  extendBlock 2048 checkpoint_2124679_370688 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_374784 : block 2124679 9591355234978298839 1 initial 374784 = ⟨566044685328543304, 8429935596918092253⟩ :=
  extendBlock 2048 checkpoint_2124679_372736 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_376832 : block 2124679 9591355234978298839 1 initial 376832 = ⟨6194623136551130553, 3769723741310887130⟩ :=
  extendBlock 2048 checkpoint_2124679_374784 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_378880 : block 2124679 9591355234978298839 1 initial 378880 = ⟨4098860014911578464, 138641958072663189⟩ :=
  extendBlock 2048 checkpoint_2124679_376832 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_380928 : block 2124679 9591355234978298839 1 initial 380928 = ⟨6573209302612921151, 7598957396213596183⟩ :=
  extendBlock 2048 checkpoint_2124679_378880 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_382976 : block 2124679 9591355234978298839 1 initial 382976 = ⟨5783880160866064549, 7188008132638349044⟩ :=
  extendBlock 2048 checkpoint_2124679_380928 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_385024 : block 2124679 9591355234978298839 1 initial 385024 = ⟨7494536397389625881, 3737705450765822183⟩ :=
  extendBlock 2048 checkpoint_2124679_382976 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_387072 : block 2124679 9591355234978298839 1 initial 387072 = ⟨4144671446316310749, 1120663994469212759⟩ :=
  extendBlock 2048 checkpoint_2124679_385024 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_389120 : block 2124679 9591355234978298839 1 initial 389120 = ⟨6294775612762423515, 2244963550451809993⟩ :=
  extendBlock 2048 checkpoint_2124679_387072 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_391168 : block 2124679 9591355234978298839 1 initial 391168 = ⟨6664221097763495356, 1210845837914690906⟩ :=
  extendBlock 2048 checkpoint_2124679_389120 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_393216 : block 2124679 9591355234978298839 1 initial 393216 = ⟨5374429999653976797, 4612952263367635099⟩ :=
  extendBlock 2048 checkpoint_2124679_391168 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_395264 : block 2124679 9591355234978298839 1 initial 395264 = ⟨7562932857018709101, 808887933358862577⟩ :=
  extendBlock 2048 checkpoint_2124679_393216 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_397312 : block 2124679 9591355234978298839 1 initial 397312 = ⟨1413448923090276601, 7053910340099931704⟩ :=
  extendBlock 2048 checkpoint_2124679_395264 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_399360 : block 2124679 9591355234978298839 1 initial 399360 = ⟨7588778890534393696, 5521109591509866998⟩ :=
  extendBlock 2048 checkpoint_2124679_397312 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_401408 : block 2124679 9591355234978298839 1 initial 401408 = ⟨1926601189723758824, 686015713016994372⟩ :=
  extendBlock 2048 checkpoint_2124679_399360 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_403456 : block 2124679 9591355234978298839 1 initial 403456 = ⟨518477079532449924, 4064144369045104277⟩ :=
  extendBlock 2048 checkpoint_2124679_401408 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_405504 : block 2124679 9591355234978298839 1 initial 405504 = ⟨8161749070351557403, 6738393477605842976⟩ :=
  extendBlock 2048 checkpoint_2124679_403456 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_407552 : block 2124679 9591355234978298839 1 initial 407552 = ⟨9018821147355155796, 7674354337490737041⟩ :=
  extendBlock 2048 checkpoint_2124679_405504 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_409600 : block 2124679 9591355234978298839 1 initial 409600 = ⟨2837309747729262347, 7739987817085448742⟩ :=
  extendBlock 2048 checkpoint_2124679_407552 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_411648 : block 2124679 9591355234978298839 1 initial 411648 = ⟨5655529761506252276, 3808262808183866331⟩ :=
  extendBlock 2048 checkpoint_2124679_409600 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_413696 : block 2124679 9591355234978298839 1 initial 413696 = ⟨5254888272966794465, 1327737517214149768⟩ :=
  extendBlock 2048 checkpoint_2124679_411648 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_415744 : block 2124679 9591355234978298839 1 initial 415744 = ⟨7032135629491978434, 8476795201529922743⟩ :=
  extendBlock 2048 checkpoint_2124679_413696 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_417792 : block 2124679 9591355234978298839 1 initial 417792 = ⟨2924203744242009147, 3101095237730728238⟩ :=
  extendBlock 2048 checkpoint_2124679_415744 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_419840 : block 2124679 9591355234978298839 1 initial 419840 = ⟨2233584850315880815, 5157415458432759062⟩ :=
  extendBlock 2048 checkpoint_2124679_417792 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_421888 : block 2124679 9591355234978298839 1 initial 421888 = ⟨7547162973398092171, 1458450529532511691⟩ :=
  extendBlock 2048 checkpoint_2124679_419840 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_423936 : block 2124679 9591355234978298839 1 initial 423936 = ⟨5387853998119348757, 7929115716686773996⟩ :=
  extendBlock 2048 checkpoint_2124679_421888 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_425984 : block 2124679 9591355234978298839 1 initial 425984 = ⟨2898127460178355385, 5541955829378219990⟩ :=
  extendBlock 2048 checkpoint_2124679_423936 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_428032 : block 2124679 9591355234978298839 1 initial 428032 = ⟨3754431163138210565, 681737003888743087⟩ :=
  extendBlock 2048 checkpoint_2124679_425984 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_430080 : block 2124679 9591355234978298839 1 initial 430080 = ⟨5458144307240049300, 8303093601880380430⟩ :=
  extendBlock 2048 checkpoint_2124679_428032 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_432128 : block 2124679 9591355234978298839 1 initial 432128 = ⟨8925497458750656808, 7222370460995018240⟩ :=
  extendBlock 2048 checkpoint_2124679_430080 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_434176 : block 2124679 9591355234978298839 1 initial 434176 = ⟨3985269076586705488, 8508687219220560048⟩ :=
  extendBlock 2048 checkpoint_2124679_432128 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_436224 : block 2124679 9591355234978298839 1 initial 436224 = ⟨503208485776209635, 671208776400189941⟩ :=
  extendBlock 2048 checkpoint_2124679_434176 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_438272 : block 2124679 9591355234978298839 1 initial 438272 = ⟨8463688176870777218, 1466592745282995529⟩ :=
  extendBlock 2048 checkpoint_2124679_436224 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_440320 : block 2124679 9591355234978298839 1 initial 440320 = ⟨8557353198426421665, 5445738295830831977⟩ :=
  extendBlock 2048 checkpoint_2124679_438272 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_442368 : block 2124679 9591355234978298839 1 initial 442368 = ⟨7509028018896587674, 7793416848905097164⟩ :=
  extendBlock 2048 checkpoint_2124679_440320 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_444416 : block 2124679 9591355234978298839 1 initial 444416 = ⟨4092461234236593581, 1521410867818342601⟩ :=
  extendBlock 2048 checkpoint_2124679_442368 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_446464 : block 2124679 9591355234978298839 1 initial 446464 = ⟨2982483151234178920, 7557660950564612413⟩ :=
  extendBlock 2048 checkpoint_2124679_444416 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_448512 : block 2124679 9591355234978298839 1 initial 448512 = ⟨8190843196167861700, 2408583727992906168⟩ :=
  extendBlock 2048 checkpoint_2124679_446464 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_450560 : block 2124679 9591355234978298839 1 initial 450560 = ⟨9426928159280290505, 9446503964383087795⟩ :=
  extendBlock 2048 checkpoint_2124679_448512 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_452608 : block 2124679 9591355234978298839 1 initial 452608 = ⟨3122901494640916181, 6622960813250143830⟩ :=
  extendBlock 2048 checkpoint_2124679_450560 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_454656 : block 2124679 9591355234978298839 1 initial 454656 = ⟨4495245855890950189, 6353603529206976097⟩ :=
  extendBlock 2048 checkpoint_2124679_452608 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_456704 : block 2124679 9591355234978298839 1 initial 456704 = ⟨4544856885360581961, 7264522838225322215⟩ :=
  extendBlock 2048 checkpoint_2124679_454656 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_458752 : block 2124679 9591355234978298839 1 initial 458752 = ⟨4483275659792300110, 5552983494980124302⟩ :=
  extendBlock 2048 checkpoint_2124679_456704 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_460800 : block 2124679 9591355234978298839 1 initial 460800 = ⟨3624630127029789395, 6492738650816735664⟩ :=
  extendBlock 2048 checkpoint_2124679_458752 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_462848 : block 2124679 9591355234978298839 1 initial 462848 = ⟨9046878316485333099, 7844862638003110586⟩ :=
  extendBlock 2048 checkpoint_2124679_460800 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_464896 : block 2124679 9591355234978298839 1 initial 464896 = ⟨6126709819842165943, 3962532356959060767⟩ :=
  extendBlock 2048 checkpoint_2124679_462848 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_466944 : block 2124679 9591355234978298839 1 initial 466944 = ⟨2583621924441040996, 8573986205806235786⟩ :=
  extendBlock 2048 checkpoint_2124679_464896 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_468992 : block 2124679 9591355234978298839 1 initial 468992 = ⟨5856146235762992052, 9346145858938108948⟩ :=
  extendBlock 2048 checkpoint_2124679_466944 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_471040 : block 2124679 9591355234978298839 1 initial 471040 = ⟨313688651733409790, 5599431789115103969⟩ :=
  extendBlock 2048 checkpoint_2124679_468992 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_473088 : block 2124679 9591355234978298839 1 initial 473088 = ⟨3773771236969274921, 6098732803850010824⟩ :=
  extendBlock 2048 checkpoint_2124679_471040 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_475136 : block 2124679 9591355234978298839 1 initial 475136 = ⟨5858112733602058005, 3795616926379724767⟩ :=
  extendBlock 2048 checkpoint_2124679_473088 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_477184 : block 2124679 9591355234978298839 1 initial 477184 = ⟨6143204198887588391, 2795984556168513242⟩ :=
  extendBlock 2048 checkpoint_2124679_475136 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_479232 : block 2124679 9591355234978298839 1 initial 479232 = ⟨4236218525421610047, 3269140335647839820⟩ :=
  extendBlock 2048 checkpoint_2124679_477184 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_481280 : block 2124679 9591355234978298839 1 initial 481280 = ⟨6694031567277463094, 4996901052489417958⟩ :=
  extendBlock 2048 checkpoint_2124679_479232 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_483328 : block 2124679 9591355234978298839 1 initial 483328 = ⟨9445688217382366017, 7007692958601033459⟩ :=
  extendBlock 2048 checkpoint_2124679_481280 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_485376 : block 2124679 9591355234978298839 1 initial 485376 = ⟨5604383230146403402, 7527944531028460353⟩ :=
  extendBlock 2048 checkpoint_2124679_483328 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_487424 : block 2124679 9591355234978298839 1 initial 487424 = ⟨8736328922925444260, 9176255981583689914⟩ :=
  extendBlock 2048 checkpoint_2124679_485376 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_489472 : block 2124679 9591355234978298839 1 initial 489472 = ⟨3566205257298117411, 4845920235640687732⟩ :=
  extendBlock 2048 checkpoint_2124679_487424 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_491520 : block 2124679 9591355234978298839 1 initial 491520 = ⟨5491426202848371152, 5406233286939590923⟩ :=
  extendBlock 2048 checkpoint_2124679_489472 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_493568 : block 2124679 9591355234978298839 1 initial 493568 = ⟨9386992274123010513, 2845906153461213003⟩ :=
  extendBlock 2048 checkpoint_2124679_491520 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_495616 : block 2124679 9591355234978298839 1 initial 495616 = ⟨4540410099510975229, 4360710449309553695⟩ :=
  extendBlock 2048 checkpoint_2124679_493568 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_497664 : block 2124679 9591355234978298839 1 initial 497664 = ⟨8885281528798442235, 6722063647530988448⟩ :=
  extendBlock 2048 checkpoint_2124679_495616 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_499712 : block 2124679 9591355234978298839 1 initial 499712 = ⟨5572382159455132017, 6246564613391983705⟩ :=
  extendBlock 2048 checkpoint_2124679_497664 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_501760 : block 2124679 9591355234978298839 1 initial 501760 = ⟨2893279900505754181, 6860719943891244263⟩ :=
  extendBlock 2048 checkpoint_2124679_499712 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_503808 : block 2124679 9591355234978298839 1 initial 503808 = ⟨455558251109805231, 8024670523052396735⟩ :=
  extendBlock 2048 checkpoint_2124679_501760 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_505856 : block 2124679 9591355234978298839 1 initial 505856 = ⟨7924493962650606987, 406237706910875232⟩ :=
  extendBlock 2048 checkpoint_2124679_503808 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_507904 : block 2124679 9591355234978298839 1 initial 507904 = ⟨3306840811217249130, 2573248061227711571⟩ :=
  extendBlock 2048 checkpoint_2124679_505856 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_509952 : block 2124679 9591355234978298839 1 initial 509952 = ⟨8946276603644557414, 3614689201969461803⟩ :=
  extendBlock 2048 checkpoint_2124679_507904 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_512000 : block 2124679 9591355234978298839 1 initial 512000 = ⟨7040248601687386243, 2868512278495446881⟩ :=
  extendBlock 2048 checkpoint_2124679_509952 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_514048 : block 2124679 9591355234978298839 1 initial 514048 = ⟨7261459183412127953, 8389286470386914841⟩ :=
  extendBlock 2048 checkpoint_2124679_512000 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_516096 : block 2124679 9591355234978298839 1 initial 516096 = ⟨6849994404094612017, 8072740764651342212⟩ :=
  extendBlock 2048 checkpoint_2124679_514048 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_518144 : block 2124679 9591355234978298839 1 initial 518144 = ⟨1990259145498412974, 1789866894564792313⟩ :=
  extendBlock 2048 checkpoint_2124679_516096 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_520192 : block 2124679 9591355234978298839 1 initial 520192 = ⟨782141644247198184, 8548354198456565208⟩ :=
  extendBlock 2048 checkpoint_2124679_518144 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_522240 : block 2124679 9591355234978298839 1 initial 522240 = ⟨6476478707088417927, 4669244396862365713⟩ :=
  extendBlock 2048 checkpoint_2124679_520192 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_524288 : block 2124679 9591355234978298839 1 initial 524288 = ⟨7069735336129739817, 5415747961879175256⟩ :=
  extendBlock 2048 checkpoint_2124679_522240 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_526336 : block 2124679 9591355234978298839 1 initial 526336 = ⟨1288575133336162837, 6414747493270110104⟩ :=
  extendBlock 2048 checkpoint_2124679_524288 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_528384 : block 2124679 9591355234978298839 1 initial 528384 = ⟨7304442025391059813, 2168281124636549414⟩ :=
  extendBlock 2048 checkpoint_2124679_526336 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_530432 : block 2124679 9591355234978298839 1 initial 530432 = ⟨2044863956938571914, 4863185629375958669⟩ :=
  extendBlock 2048 checkpoint_2124679_528384 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_532480 : block 2124679 9591355234978298839 1 initial 532480 = ⟨1614211871301590680, 3182920112656359853⟩ :=
  extendBlock 2048 checkpoint_2124679_530432 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_534528 : block 2124679 9591355234978298839 1 initial 534528 = ⟨3227099521997568239, 8476788776430067788⟩ :=
  extendBlock 2048 checkpoint_2124679_532480 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_536576 : block 2124679 9591355234978298839 1 initial 536576 = ⟨5470217163101004097, 7628020810670735996⟩ :=
  extendBlock 2048 checkpoint_2124679_534528 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_538624 : block 2124679 9591355234978298839 1 initial 538624 = ⟨6689992472562846568, 4914172411121263212⟩ :=
  extendBlock 2048 checkpoint_2124679_536576 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_540672 : block 2124679 9591355234978298839 1 initial 540672 = ⟨4590893341130682026, 2963690982021550069⟩ :=
  extendBlock 2048 checkpoint_2124679_538624 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_542720 : block 2124679 9591355234978298839 1 initial 542720 = ⟨9040970259281466847, 8607183946932489455⟩ :=
  extendBlock 2048 checkpoint_2124679_540672 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_544768 : block 2124679 9591355234978298839 1 initial 544768 = ⟨7816188426956312905, 3893270467523230882⟩ :=
  extendBlock 2048 checkpoint_2124679_542720 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_546816 : block 2124679 9591355234978298839 1 initial 546816 = ⟨221182202973471084, 5650002622160961669⟩ :=
  extendBlock 2048 checkpoint_2124679_544768 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_548864 : block 2124679 9591355234978298839 1 initial 548864 = ⟨6315955888058298922, 6956111612231528435⟩ :=
  extendBlock 2048 checkpoint_2124679_546816 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_550912 : block 2124679 9591355234978298839 1 initial 550912 = ⟨695399063149895133, 629853198888301042⟩ :=
  extendBlock 2048 checkpoint_2124679_548864 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_552960 : block 2124679 9591355234978298839 1 initial 552960 = ⟨7134741963094713315, 2639163383373634430⟩ :=
  extendBlock 2048 checkpoint_2124679_550912 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_555008 : block 2124679 9591355234978298839 1 initial 555008 = ⟨8677334106109274296, 6367434282096920225⟩ :=
  extendBlock 2048 checkpoint_2124679_552960 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_557056 : block 2124679 9591355234978298839 1 initial 557056 = ⟨1765582590483812873, 75623563408666203⟩ :=
  extendBlock 2048 checkpoint_2124679_555008 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_559104 : block 2124679 9591355234978298839 1 initial 559104 = ⟨6997852718298337552, 1769260291615430423⟩ :=
  extendBlock 2048 checkpoint_2124679_557056 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_561152 : block 2124679 9591355234978298839 1 initial 561152 = ⟨2907909860405311897, 1528897767204744779⟩ :=
  extendBlock 2048 checkpoint_2124679_559104 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_563200 : block 2124679 9591355234978298839 1 initial 563200 = ⟨4815872945138016861, 6185830974965037057⟩ :=
  extendBlock 2048 checkpoint_2124679_561152 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_565248 : block 2124679 9591355234978298839 1 initial 565248 = ⟨3751487851964611200, 2900693787121998297⟩ :=
  extendBlock 2048 checkpoint_2124679_563200 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_567296 : block 2124679 9591355234978298839 1 initial 567296 = ⟨6410230246856275086, 4297378609323812115⟩ :=
  extendBlock 2048 checkpoint_2124679_565248 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_569344 : block 2124679 9591355234978298839 1 initial 569344 = ⟨8361043928196766800, 8187331684162504049⟩ :=
  extendBlock 2048 checkpoint_2124679_567296 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_571392 : block 2124679 9591355234978298839 1 initial 571392 = ⟨1384231886072406692, 5321183415221680599⟩ :=
  extendBlock 2048 checkpoint_2124679_569344 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_573440 : block 2124679 9591355234978298839 1 initial 573440 = ⟨6797215596480249517, 5951948354465147278⟩ :=
  extendBlock 2048 checkpoint_2124679_571392 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_575488 : block 2124679 9591355234978298839 1 initial 575488 = ⟨1106962173214176566, 1636507000522622976⟩ :=
  extendBlock 2048 checkpoint_2124679_573440 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_577536 : block 2124679 9591355234978298839 1 initial 577536 = ⟨7187835600143434845, 9044236909127901396⟩ :=
  extendBlock 2048 checkpoint_2124679_575488 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_579584 : block 2124679 9591355234978298839 1 initial 579584 = ⟨982552505978466046, 7517085454056799082⟩ :=
  extendBlock 2048 checkpoint_2124679_577536 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_581632 : block 2124679 9591355234978298839 1 initial 581632 = ⟨1871486722075365007, 8572040635311214574⟩ :=
  extendBlock 2048 checkpoint_2124679_579584 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_583680 : block 2124679 9591355234978298839 1 initial 583680 = ⟨4238387161866555397, 526230051872869974⟩ :=
  extendBlock 2048 checkpoint_2124679_581632 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_585728 : block 2124679 9591355234978298839 1 initial 585728 = ⟨3908805807309242382, 745539152378507526⟩ :=
  extendBlock 2048 checkpoint_2124679_583680 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_587776 : block 2124679 9591355234978298839 1 initial 587776 = ⟨8707649344288718057, 6947088468396306084⟩ :=
  extendBlock 2048 checkpoint_2124679_585728 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_589824 : block 2124679 9591355234978298839 1 initial 589824 = ⟨7572108583939311951, 8400393780700644864⟩ :=
  extendBlock 2048 checkpoint_2124679_587776 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_591872 : block 2124679 9591355234978298839 1 initial 591872 = ⟨1668280258501323520, 4884943647889924402⟩ :=
  extendBlock 2048 checkpoint_2124679_589824 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_593920 : block 2124679 9591355234978298839 1 initial 593920 = ⟨7450603505557366976, 6579147747669722814⟩ :=
  extendBlock 2048 checkpoint_2124679_591872 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_595968 : block 2124679 9591355234978298839 1 initial 595968 = ⟨5752939714343111426, 1876480227026700422⟩ :=
  extendBlock 2048 checkpoint_2124679_593920 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_598016 : block 2124679 9591355234978298839 1 initial 598016 = ⟨8127575703879273660, 4431157760964400970⟩ :=
  extendBlock 2048 checkpoint_2124679_595968 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_600064 : block 2124679 9591355234978298839 1 initial 600064 = ⟨6706966353187229000, 5840988350518898029⟩ :=
  extendBlock 2048 checkpoint_2124679_598016 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_602112 : block 2124679 9591355234978298839 1 initial 602112 = ⟨1051511576322605334, 5832338318563388516⟩ :=
  extendBlock 2048 checkpoint_2124679_600064 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_604160 : block 2124679 9591355234978298839 1 initial 604160 = ⟨6492601090385867890, 92302091370739076⟩ :=
  extendBlock 2048 checkpoint_2124679_602112 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_606208 : block 2124679 9591355234978298839 1 initial 606208 = ⟨1660910588322506110, 6429102086951415482⟩ :=
  extendBlock 2048 checkpoint_2124679_604160 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_608256 : block 2124679 9591355234978298839 1 initial 608256 = ⟨3281328790317117098, 4276547539615773004⟩ :=
  extendBlock 2048 checkpoint_2124679_606208 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_610304 : block 2124679 9591355234978298839 1 initial 610304 = ⟨9190014146126718447, 5132125494574440235⟩ :=
  extendBlock 2048 checkpoint_2124679_608256 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_612352 : block 2124679 9591355234978298839 1 initial 612352 = ⟨3553237883010397596, 7497425142960133047⟩ :=
  extendBlock 2048 checkpoint_2124679_610304 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_614400 : block 2124679 9591355234978298839 1 initial 614400 = ⟨5835878686495280043, 1748545573305870806⟩ :=
  extendBlock 2048 checkpoint_2124679_612352 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_616448 : block 2124679 9591355234978298839 1 initial 616448 = ⟨8394110831405527637, 9096080218381361512⟩ :=
  extendBlock 2048 checkpoint_2124679_614400 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_618496 : block 2124679 9591355234978298839 1 initial 618496 = ⟨5221038178783591969, 1963889995544284258⟩ :=
  extendBlock 2048 checkpoint_2124679_616448 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_620544 : block 2124679 9591355234978298839 1 initial 620544 = ⟨5373951469855174702, 190639181988375222⟩ :=
  extendBlock 2048 checkpoint_2124679_618496 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_622592 : block 2124679 9591355234978298839 1 initial 622592 = ⟨8617270618214393487, 2335159738548359392⟩ :=
  extendBlock 2048 checkpoint_2124679_620544 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_624640 : block 2124679 9591355234978298839 1 initial 624640 = ⟨6976223549182833193, 8942760545542853855⟩ :=
  extendBlock 2048 checkpoint_2124679_622592 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_626688 : block 2124679 9591355234978298839 1 initial 626688 = ⟨5459544639411827568, 4952501639319686608⟩ :=
  extendBlock 2048 checkpoint_2124679_624640 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_628736 : block 2124679 9591355234978298839 1 initial 628736 = ⟨872814411101607485, 8955820263010638020⟩ :=
  extendBlock 2048 checkpoint_2124679_626688 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_630784 : block 2124679 9591355234978298839 1 initial 630784 = ⟨1537176532257251860, 8440007783129196842⟩ :=
  extendBlock 2048 checkpoint_2124679_628736 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_632832 : block 2124679 9591355234978298839 1 initial 632832 = ⟨6964083084839509527, 8356510558790800102⟩ :=
  extendBlock 2048 checkpoint_2124679_630784 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_634880 : block 2124679 9591355234978298839 1 initial 634880 = ⟨9280108122534161411, 5666349585212447643⟩ :=
  extendBlock 2048 checkpoint_2124679_632832 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_636928 : block 2124679 9591355234978298839 1 initial 636928 = ⟨3434138063767735086, 9096624551864107995⟩ :=
  extendBlock 2048 checkpoint_2124679_634880 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_638976 : block 2124679 9591355234978298839 1 initial 638976 = ⟨2790622699298273626, 1543485610402703031⟩ :=
  extendBlock 2048 checkpoint_2124679_636928 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_641024 : block 2124679 9591355234978298839 1 initial 641024 = ⟨5145437231273058619, 3822831682247580026⟩ :=
  extendBlock 2048 checkpoint_2124679_638976 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_643072 : block 2124679 9591355234978298839 1 initial 643072 = ⟨1880068223593584497, 1003980956401987823⟩ :=
  extendBlock 2048 checkpoint_2124679_641024 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_645120 : block 2124679 9591355234978298839 1 initial 645120 = ⟨560002169236309414, 5323139125794958478⟩ :=
  extendBlock 2048 checkpoint_2124679_643072 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_647168 : block 2124679 9591355234978298839 1 initial 647168 = ⟨5217748041464961621, 6388956969019840015⟩ :=
  extendBlock 2048 checkpoint_2124679_645120 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_649216 : block 2124679 9591355234978298839 1 initial 649216 = ⟨600370885872685613, 7254873948571937200⟩ :=
  extendBlock 2048 checkpoint_2124679_647168 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_651264 : block 2124679 9591355234978298839 1 initial 651264 = ⟨3211918506843666794, 5842636604666965920⟩ :=
  extendBlock 2048 checkpoint_2124679_649216 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_653312 : block 2124679 9591355234978298839 1 initial 653312 = ⟨8613495639675740354, 9248691846541039585⟩ :=
  extendBlock 2048 checkpoint_2124679_651264 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_655360 : block 2124679 9591355234978298839 1 initial 655360 = ⟨4853641079099209403, 205064672691180634⟩ :=
  extendBlock 2048 checkpoint_2124679_653312 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_657408 : block 2124679 9591355234978298839 1 initial 657408 = ⟨6859598738805905948, 8971334592380727841⟩ :=
  extendBlock 2048 checkpoint_2124679_655360 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_659456 : block 2124679 9591355234978298839 1 initial 659456 = ⟨1191639979388065855, 6148032152393505213⟩ :=
  extendBlock 2048 checkpoint_2124679_657408 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_661504 : block 2124679 9591355234978298839 1 initial 661504 = ⟨5374908808321355031, 2857798079184077643⟩ :=
  extendBlock 2048 checkpoint_2124679_659456 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_663552 : block 2124679 9591355234978298839 1 initial 663552 = ⟨5248943639393018372, 8365795406363691282⟩ :=
  extendBlock 2048 checkpoint_2124679_661504 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_665600 : block 2124679 9591355234978298839 1 initial 665600 = ⟨5782900573845556495, 8762632410990979051⟩ :=
  extendBlock 2048 checkpoint_2124679_663552 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_667648 : block 2124679 9591355234978298839 1 initial 667648 = ⟨1552803919165471716, 6183074505291771973⟩ :=
  extendBlock 2048 checkpoint_2124679_665600 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_669696 : block 2124679 9591355234978298839 1 initial 669696 = ⟨8346332275185266496, 4688963336717900102⟩ :=
  extendBlock 2048 checkpoint_2124679_667648 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_671744 : block 2124679 9591355234978298839 1 initial 671744 = ⟨3807887741587963079, 5962121220499281814⟩ :=
  extendBlock 2048 checkpoint_2124679_669696 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_673792 : block 2124679 9591355234978298839 1 initial 673792 = ⟨6871489062180445410, 8269167642648677799⟩ :=
  extendBlock 2048 checkpoint_2124679_671744 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_675840 : block 2124679 9591355234978298839 1 initial 675840 = ⟨2109588828987791723, 2227357839968921924⟩ :=
  extendBlock 2048 checkpoint_2124679_673792 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_677888 : block 2124679 9591355234978298839 1 initial 677888 = ⟨3097845823498300601, 2450464677115253298⟩ :=
  extendBlock 2048 checkpoint_2124679_675840 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_679936 : block 2124679 9591355234978298839 1 initial 679936 = ⟨2332749495307412947, 628784951075296910⟩ :=
  extendBlock 2048 checkpoint_2124679_677888 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_681984 : block 2124679 9591355234978298839 1 initial 681984 = ⟨5467808402260084220, 8621822342614833119⟩ :=
  extendBlock 2048 checkpoint_2124679_679936 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_684032 : block 2124679 9591355234978298839 1 initial 684032 = ⟨4505624100739125889, 4279159423013843463⟩ :=
  extendBlock 2048 checkpoint_2124679_681984 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_686080 : block 2124679 9591355234978298839 1 initial 686080 = ⟨1387420127501849806, 9514026314963532497⟩ :=
  extendBlock 2048 checkpoint_2124679_684032 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_688128 : block 2124679 9591355234978298839 1 initial 688128 = ⟨1263150143743005376, 2465907360738405559⟩ :=
  extendBlock 2048 checkpoint_2124679_686080 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_690176 : block 2124679 9591355234978298839 1 initial 690176 = ⟨301588719369983051, 1324503740325792792⟩ :=
  extendBlock 2048 checkpoint_2124679_688128 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_692224 : block 2124679 9591355234978298839 1 initial 692224 = ⟨6991888486938957946, 7707693099180407251⟩ :=
  extendBlock 2048 checkpoint_2124679_690176 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_694272 : block 2124679 9591355234978298839 1 initial 694272 = ⟨8842104580491760128, 2047547134191186010⟩ :=
  extendBlock 2048 checkpoint_2124679_692224 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_696320 : block 2124679 9591355234978298839 1 initial 696320 = ⟨2702944201985621697, 7011058861201317866⟩ :=
  extendBlock 2048 checkpoint_2124679_694272 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_698368 : block 2124679 9591355234978298839 1 initial 698368 = ⟨3138217674737661546, 5948823272415449893⟩ :=
  extendBlock 2048 checkpoint_2124679_696320 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_700416 : block 2124679 9591355234978298839 1 initial 700416 = ⟨3932422358707309880, 8073142884100395626⟩ :=
  extendBlock 2048 checkpoint_2124679_698368 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_702464 : block 2124679 9591355234978298839 1 initial 702464 = ⟨9440929979289003133, 4487564131476696172⟩ :=
  extendBlock 2048 checkpoint_2124679_700416 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_704512 : block 2124679 9591355234978298839 1 initial 704512 = ⟨4976797215752444183, 5901428310100592377⟩ :=
  extendBlock 2048 checkpoint_2124679_702464 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_706560 : block 2124679 9591355234978298839 1 initial 706560 = ⟨2731394645155168144, 1654467592928209821⟩ :=
  extendBlock 2048 checkpoint_2124679_704512 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_708608 : block 2124679 9591355234978298839 1 initial 708608 = ⟨893482768683114131, 9129340367232902002⟩ :=
  extendBlock 2048 checkpoint_2124679_706560 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_710656 : block 2124679 9591355234978298839 1 initial 710656 = ⟨4235190413690085171, 1544861917139858510⟩ :=
  extendBlock 2048 checkpoint_2124679_708608 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_712704 : block 2124679 9591355234978298839 1 initial 712704 = ⟨4181119578143172574, 621567392917393574⟩ :=
  extendBlock 2048 checkpoint_2124679_710656 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_714752 : block 2124679 9591355234978298839 1 initial 714752 = ⟨781531525497054033, 9151424154696780738⟩ :=
  extendBlock 2048 checkpoint_2124679_712704 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_716800 : block 2124679 9591355234978298839 1 initial 716800 = ⟨5832378208664037310, 8111799535227307724⟩ :=
  extendBlock 2048 checkpoint_2124679_714752 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_718848 : block 2124679 9591355234978298839 1 initial 718848 = ⟨8501403177303572344, 5425011314627717783⟩ :=
  extendBlock 2048 checkpoint_2124679_716800 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_720896 : block 2124679 9591355234978298839 1 initial 720896 = ⟨6466642580736615368, 9109655751657640968⟩ :=
  extendBlock 2048 checkpoint_2124679_718848 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_722944 : block 2124679 9591355234978298839 1 initial 722944 = ⟨9070326943047674012, 6874480922684277609⟩ :=
  extendBlock 2048 checkpoint_2124679_720896 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_724992 : block 2124679 9591355234978298839 1 initial 724992 = ⟨1813368872479336896, 5847427025323738042⟩ :=
  extendBlock 2048 checkpoint_2124679_722944 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_727040 : block 2124679 9591355234978298839 1 initial 727040 = ⟨598555683424899324, 7040016698097019056⟩ :=
  extendBlock 2048 checkpoint_2124679_724992 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_729088 : block 2124679 9591355234978298839 1 initial 729088 = ⟨5307328936115759901, 4396110837949187487⟩ :=
  extendBlock 2048 checkpoint_2124679_727040 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_731136 : block 2124679 9591355234978298839 1 initial 731136 = ⟨6523151983594271438, 2521219816474511041⟩ :=
  extendBlock 2048 checkpoint_2124679_729088 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_733184 : block 2124679 9591355234978298839 1 initial 733184 = ⟨2738873912728524704, 1923024986842940290⟩ :=
  extendBlock 2048 checkpoint_2124679_731136 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_735232 : block 2124679 9591355234978298839 1 initial 735232 = ⟨7718181221982917851, 4832374334797894404⟩ :=
  extendBlock 2048 checkpoint_2124679_733184 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_737280 : block 2124679 9591355234978298839 1 initial 737280 = ⟨3198727614398630302, 6562425358628317680⟩ :=
  extendBlock 2048 checkpoint_2124679_735232 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_739328 : block 2124679 9591355234978298839 1 initial 739328 = ⟨7403187043635645528, 8169500018515047345⟩ :=
  extendBlock 2048 checkpoint_2124679_737280 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_741376 : block 2124679 9591355234978298839 1 initial 741376 = ⟨4015774030870047106, 9428727466840095134⟩ :=
  extendBlock 2048 checkpoint_2124679_739328 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_743424 : block 2124679 9591355234978298839 1 initial 743424 = ⟨1523764321294487142, 3021426126288790741⟩ :=
  extendBlock 2048 checkpoint_2124679_741376 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_745472 : block 2124679 9591355234978298839 1 initial 745472 = ⟨4509138868044360491, 3047749102766368725⟩ :=
  extendBlock 2048 checkpoint_2124679_743424 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_747520 : block 2124679 9591355234978298839 1 initial 747520 = ⟨6849365996145183790, 4146211044703821942⟩ :=
  extendBlock 2048 checkpoint_2124679_745472 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_749568 : block 2124679 9591355234978298839 1 initial 749568 = ⟨1040090305391841065, 4984685375193048680⟩ :=
  extendBlock 2048 checkpoint_2124679_747520 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_751616 : block 2124679 9591355234978298839 1 initial 751616 = ⟨8812311268509511802, 3418435236874989279⟩ :=
  extendBlock 2048 checkpoint_2124679_749568 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_753664 : block 2124679 9591355234978298839 1 initial 753664 = ⟨9258663867740730858, 8413284153630547865⟩ :=
  extendBlock 2048 checkpoint_2124679_751616 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_755712 : block 2124679 9591355234978298839 1 initial 755712 = ⟨209643040174190535, 667045205616617611⟩ :=
  extendBlock 2048 checkpoint_2124679_753664 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_757760 : block 2124679 9591355234978298839 1 initial 757760 = ⟨242237121616337859, 4200452835281801882⟩ :=
  extendBlock 2048 checkpoint_2124679_755712 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_759808 : block 2124679 9591355234978298839 1 initial 759808 = ⟨2329308848592275991, 8328417065408200793⟩ :=
  extendBlock 2048 checkpoint_2124679_757760 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_761856 : block 2124679 9591355234978298839 1 initial 761856 = ⟨2231957280009669041, 2040502194618590492⟩ :=
  extendBlock 2048 checkpoint_2124679_759808 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_763904 : block 2124679 9591355234978298839 1 initial 763904 = ⟨3023018613873623617, 7195692407699210063⟩ :=
  extendBlock 2048 checkpoint_2124679_761856 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_765952 : block 2124679 9591355234978298839 1 initial 765952 = ⟨2929969048735204813, 1887408937662221107⟩ :=
  extendBlock 2048 checkpoint_2124679_763904 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_768000 : block 2124679 9591355234978298839 1 initial 768000 = ⟨5843906084738393005, 5904388291756126197⟩ :=
  extendBlock 2048 checkpoint_2124679_765952 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_770048 : block 2124679 9591355234978298839 1 initial 770048 = ⟨4629463738544290424, 5603430159724973676⟩ :=
  extendBlock 2048 checkpoint_2124679_768000 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_772096 : block 2124679 9591355234978298839 1 initial 772096 = ⟨3503793420078646302, 4390822413184129912⟩ :=
  extendBlock 2048 checkpoint_2124679_770048 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_774144 : block 2124679 9591355234978298839 1 initial 774144 = ⟨1405990961232535183, 9506766452436172003⟩ :=
  extendBlock 2048 checkpoint_2124679_772096 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_776192 : block 2124679 9591355234978298839 1 initial 776192 = ⟨5492476184940324938, 2129024666570423954⟩ :=
  extendBlock 2048 checkpoint_2124679_774144 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_778240 : block 2124679 9591355234978298839 1 initial 778240 = ⟨8537109228593786257, 9398513305851916113⟩ :=
  extendBlock 2048 checkpoint_2124679_776192 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_780288 : block 2124679 9591355234978298839 1 initial 780288 = ⟨5277330987812554655, 329444128381893324⟩ :=
  extendBlock 2048 checkpoint_2124679_778240 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_782336 : block 2124679 9591355234978298839 1 initial 782336 = ⟨5855431545188819692, 8385820307976128845⟩ :=
  extendBlock 2048 checkpoint_2124679_780288 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_784384 : block 2124679 9591355234978298839 1 initial 784384 = ⟨3705091133515875692, 6841507527795175138⟩ :=
  extendBlock 2048 checkpoint_2124679_782336 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_786432 : block 2124679 9591355234978298839 1 initial 786432 = ⟨2516502245843913289, 1370406210640484558⟩ :=
  extendBlock 2048 checkpoint_2124679_784384 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_788480 : block 2124679 9591355234978298839 1 initial 788480 = ⟨6007927585402408451, 1646899567819069593⟩ :=
  extendBlock 2048 checkpoint_2124679_786432 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_790528 : block 2124679 9591355234978298839 1 initial 790528 = ⟨3574403355001425306, 537354033836738389⟩ :=
  extendBlock 2048 checkpoint_2124679_788480 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_792576 : block 2124679 9591355234978298839 1 initial 792576 = ⟨8535384736465827670, 3729258823879081771⟩ :=
  extendBlock 2048 checkpoint_2124679_790528 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_794624 : block 2124679 9591355234978298839 1 initial 794624 = ⟨253412254295576961, 724554079458145222⟩ :=
  extendBlock 2048 checkpoint_2124679_792576 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_796672 : block 2124679 9591355234978298839 1 initial 796672 = ⟨326798369385222112, 5976352734038814454⟩ :=
  extendBlock 2048 checkpoint_2124679_794624 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_798720 : block 2124679 9591355234978298839 1 initial 798720 = ⟨3857124455874590474, 6105224997310122862⟩ :=
  extendBlock 2048 checkpoint_2124679_796672 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_800768 : block 2124679 9591355234978298839 1 initial 800768 = ⟨8614401698433268397, 7298481426191808480⟩ :=
  extendBlock 2048 checkpoint_2124679_798720 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_802816 : block 2124679 9591355234978298839 1 initial 802816 = ⟨3627587810901351880, 1941534154927324954⟩ :=
  extendBlock 2048 checkpoint_2124679_800768 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_804864 : block 2124679 9591355234978298839 1 initial 804864 = ⟨6173598564155340301, 7505162430367854153⟩ :=
  extendBlock 2048 checkpoint_2124679_802816 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_806912 : block 2124679 9591355234978298839 1 initial 806912 = ⟨3039274166034033180, 6309073959956678292⟩ :=
  extendBlock 2048 checkpoint_2124679_804864 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_808960 : block 2124679 9591355234978298839 1 initial 808960 = ⟨5570100637523470604, 7118146439305664268⟩ :=
  extendBlock 2048 checkpoint_2124679_806912 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_811008 : block 2124679 9591355234978298839 1 initial 811008 = ⟨2571040421473882241, 7826947413328179971⟩ :=
  extendBlock 2048 checkpoint_2124679_808960 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_813056 : block 2124679 9591355234978298839 1 initial 813056 = ⟨2773690568276894757, 5705909926568847168⟩ :=
  extendBlock 2048 checkpoint_2124679_811008 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_815104 : block 2124679 9591355234978298839 1 initial 815104 = ⟨5906393970271378610, 5203359945250491779⟩ :=
  extendBlock 2048 checkpoint_2124679_813056 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_817152 : block 2124679 9591355234978298839 1 initial 817152 = ⟨9318336851761045788, 6290123906053554112⟩ :=
  extendBlock 2048 checkpoint_2124679_815104 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_819200 : block 2124679 9591355234978298839 1 initial 819200 = ⟨6799230602747462359, 7117431757531283905⟩ :=
  extendBlock 2048 checkpoint_2124679_817152 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_821248 : block 2124679 9591355234978298839 1 initial 821248 = ⟨3620668905126311661, 2719478622025235990⟩ :=
  extendBlock 2048 checkpoint_2124679_819200 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_823296 : block 2124679 9591355234978298839 1 initial 823296 = ⟨3264946386474310295, 3850058993591780973⟩ :=
  extendBlock 2048 checkpoint_2124679_821248 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_825344 : block 2124679 9591355234978298839 1 initial 825344 = ⟨178883146541256828, 1799181127165095714⟩ :=
  extendBlock 2048 checkpoint_2124679_823296 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_827392 : block 2124679 9591355234978298839 1 initial 827392 = ⟨5194549442152810610, 2329109355271123176⟩ :=
  extendBlock 2048 checkpoint_2124679_825344 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_829440 : block 2124679 9591355234978298839 1 initial 829440 = ⟨3482293535768419256, 8188308597245306702⟩ :=
  extendBlock 2048 checkpoint_2124679_827392 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_831488 : block 2124679 9591355234978298839 1 initial 831488 = ⟨1596473642941186226, 225856185459805515⟩ :=
  extendBlock 2048 checkpoint_2124679_829440 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_833536 : block 2124679 9591355234978298839 1 initial 833536 = ⟨2325800489033372792, 5654330135714424295⟩ :=
  extendBlock 2048 checkpoint_2124679_831488 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_835584 : block 2124679 9591355234978298839 1 initial 835584 = ⟨3175376609599519188, 9023461823858065053⟩ :=
  extendBlock 2048 checkpoint_2124679_833536 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_837632 : block 2124679 9591355234978298839 1 initial 837632 = ⟨3012059187829803856, 1357692107062841181⟩ :=
  extendBlock 2048 checkpoint_2124679_835584 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_839680 : block 2124679 9591355234978298839 1 initial 839680 = ⟨6455619555863381179, 5540577957400978687⟩ :=
  extendBlock 2048 checkpoint_2124679_837632 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_841728 : block 2124679 9591355234978298839 1 initial 841728 = ⟨2519273727887252506, 327358835566061250⟩ :=
  extendBlock 2048 checkpoint_2124679_839680 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_843776 : block 2124679 9591355234978298839 1 initial 843776 = ⟨164238894446268818, 2840806520277590569⟩ :=
  extendBlock 2048 checkpoint_2124679_841728 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_845824 : block 2124679 9591355234978298839 1 initial 845824 = ⟨2077443542287988479, 4877541538037706544⟩ :=
  extendBlock 2048 checkpoint_2124679_843776 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_847872 : block 2124679 9591355234978298839 1 initial 847872 = ⟨524899840887582649, 8903164817973761980⟩ :=
  extendBlock 2048 checkpoint_2124679_845824 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_849920 : block 2124679 9591355234978298839 1 initial 849920 = ⟨5100178430456108470, 7859136928374464067⟩ :=
  extendBlock 2048 checkpoint_2124679_847872 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_851968 : block 2124679 9591355234978298839 1 initial 851968 = ⟨6279208483477863605, 8369394904969301152⟩ :=
  extendBlock 2048 checkpoint_2124679_849920 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_854016 : block 2124679 9591355234978298839 1 initial 854016 = ⟨8653729959590810821, 7026221769342163163⟩ :=
  extendBlock 2048 checkpoint_2124679_851968 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_856064 : block 2124679 9591355234978298839 1 initial 856064 = ⟨2810000938965604909, 3907207288713942340⟩ :=
  extendBlock 2048 checkpoint_2124679_854016 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_858112 : block 2124679 9591355234978298839 1 initial 858112 = ⟨9417772964011560656, 7604931719840778402⟩ :=
  extendBlock 2048 checkpoint_2124679_856064 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_860160 : block 2124679 9591355234978298839 1 initial 860160 = ⟨7175658664934046389, 2983784281515110249⟩ :=
  extendBlock 2048 checkpoint_2124679_858112 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_862208 : block 2124679 9591355234978298839 1 initial 862208 = ⟨6695821379050863200, 3829911524035475404⟩ :=
  extendBlock 2048 checkpoint_2124679_860160 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_864256 : block 2124679 9591355234978298839 1 initial 864256 = ⟨9061485149527134975, 1156894769879097853⟩ :=
  extendBlock 2048 checkpoint_2124679_862208 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_866304 : block 2124679 9591355234978298839 1 initial 866304 = ⟨3325955110873212267, 2330121221876817122⟩ :=
  extendBlock 2048 checkpoint_2124679_864256 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_868352 : block 2124679 9591355234978298839 1 initial 868352 = ⟨8468841119951478810, 3714709929181330590⟩ :=
  extendBlock 2048 checkpoint_2124679_866304 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_870400 : block 2124679 9591355234978298839 1 initial 870400 = ⟨5914186781582276484, 3590487258870243516⟩ :=
  extendBlock 2048 checkpoint_2124679_868352 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_872448 : block 2124679 9591355234978298839 1 initial 872448 = ⟨7676060687439773076, 2035980286848389465⟩ :=
  extendBlock 2048 checkpoint_2124679_870400 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_874496 : block 2124679 9591355234978298839 1 initial 874496 = ⟨4098449131444167221, 2563856342304741230⟩ :=
  extendBlock 2048 checkpoint_2124679_872448 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_876544 : block 2124679 9591355234978298839 1 initial 876544 = ⟨7656840107257983831, 5208353643840868652⟩ :=
  extendBlock 2048 checkpoint_2124679_874496 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_878592 : block 2124679 9591355234978298839 1 initial 878592 = ⟨643243322501502914, 6073014606356320732⟩ :=
  extendBlock 2048 checkpoint_2124679_876544 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_880640 : block 2124679 9591355234978298839 1 initial 880640 = ⟨2963461303413595636, 3566325627454482845⟩ :=
  extendBlock 2048 checkpoint_2124679_878592 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_882688 : block 2124679 9591355234978298839 1 initial 882688 = ⟨773316434994895911, 4820850196219150568⟩ :=
  extendBlock 2048 checkpoint_2124679_880640 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_884736 : block 2124679 9591355234978298839 1 initial 884736 = ⟨5740743496404227905, 4079020587469436037⟩ :=
  extendBlock 2048 checkpoint_2124679_882688 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_886784 : block 2124679 9591355234978298839 1 initial 886784 = ⟨383148449987808872, 1571608802835852228⟩ :=
  extendBlock 2048 checkpoint_2124679_884736 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_888832 : block 2124679 9591355234978298839 1 initial 888832 = ⟨1429065412144935837, 3105154969208483283⟩ :=
  extendBlock 2048 checkpoint_2124679_886784 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_890880 : block 2124679 9591355234978298839 1 initial 890880 = ⟨8758984294665688576, 8974675117464865327⟩ :=
  extendBlock 2048 checkpoint_2124679_888832 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_892928 : block 2124679 9591355234978298839 1 initial 892928 = ⟨5647879579200879154, 7354177862245846640⟩ :=
  extendBlock 2048 checkpoint_2124679_890880 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_894976 : block 2124679 9591355234978298839 1 initial 894976 = ⟨839947197540696161, 4268190181249223589⟩ :=
  extendBlock 2048 checkpoint_2124679_892928 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_897024 : block 2124679 9591355234978298839 1 initial 897024 = ⟨3916151690700462959, 6242705906777930954⟩ :=
  extendBlock 2048 checkpoint_2124679_894976 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_899072 : block 2124679 9591355234978298839 1 initial 899072 = ⟨8800137483460934847, 1201651158708611530⟩ :=
  extendBlock 2048 checkpoint_2124679_897024 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_901120 : block 2124679 9591355234978298839 1 initial 901120 = ⟨1493461333153676174, 7491945089435262962⟩ :=
  extendBlock 2048 checkpoint_2124679_899072 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_903168 : block 2124679 9591355234978298839 1 initial 903168 = ⟨3803336111086838559, 1203070725335930645⟩ :=
  extendBlock 2048 checkpoint_2124679_901120 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_905216 : block 2124679 9591355234978298839 1 initial 905216 = ⟨396483685672011601, 7389499983894744611⟩ :=
  extendBlock 2048 checkpoint_2124679_903168 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_907264 : block 2124679 9591355234978298839 1 initial 907264 = ⟨8738619811807706449, 7218721342598818123⟩ :=
  extendBlock 2048 checkpoint_2124679_905216 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_909312 : block 2124679 9591355234978298839 1 initial 909312 = ⟨2561949445549770759, 8540276227455504572⟩ :=
  extendBlock 2048 checkpoint_2124679_907264 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_911360 : block 2124679 9591355234978298839 1 initial 911360 = ⟨1902525113163354997, 7928707966742415834⟩ :=
  extendBlock 2048 checkpoint_2124679_909312 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_913408 : block 2124679 9591355234978298839 1 initial 913408 = ⟨3047604061252779609, 3781013113319784408⟩ :=
  extendBlock 2048 checkpoint_2124679_911360 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_915456 : block 2124679 9591355234978298839 1 initial 915456 = ⟨6185095278667370574, 5300439588679670973⟩ :=
  extendBlock 2048 checkpoint_2124679_913408 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_917504 : block 2124679 9591355234978298839 1 initial 917504 = ⟨2654995046643636093, 9069106249808035016⟩ :=
  extendBlock 2048 checkpoint_2124679_915456 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_919552 : block 2124679 9591355234978298839 1 initial 919552 = ⟨3676543257868286220, 2558598517331775676⟩ :=
  extendBlock 2048 checkpoint_2124679_917504 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_921600 : block 2124679 9591355234978298839 1 initial 921600 = ⟨6382551715130722070, 1528071776704757913⟩ :=
  extendBlock 2048 checkpoint_2124679_919552 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_923648 : block 2124679 9591355234978298839 1 initial 923648 = ⟨6711549854562068372, 7448727524258279615⟩ :=
  extendBlock 2048 checkpoint_2124679_921600 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_925696 : block 2124679 9591355234978298839 1 initial 925696 = ⟨7733176958183521861, 3262648926302695499⟩ :=
  extendBlock 2048 checkpoint_2124679_923648 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_927744 : block 2124679 9591355234978298839 1 initial 927744 = ⟨4930473867012821831, 1792310965324266053⟩ :=
  extendBlock 2048 checkpoint_2124679_925696 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_929792 : block 2124679 9591355234978298839 1 initial 929792 = ⟨2749479369813800290, 2115106734642192460⟩ :=
  extendBlock 2048 checkpoint_2124679_927744 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_931840 : block 2124679 9591355234978298839 1 initial 931840 = ⟨885525445345689489, 5314433409868515880⟩ :=
  extendBlock 2048 checkpoint_2124679_929792 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_933888 : block 2124679 9591355234978298839 1 initial 933888 = ⟨2024376251619893347, 185219097382258405⟩ :=
  extendBlock 2048 checkpoint_2124679_931840 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_935936 : block 2124679 9591355234978298839 1 initial 935936 = ⟨6279853801756237787, 7941532774243180337⟩ :=
  extendBlock 2048 checkpoint_2124679_933888 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_937984 : block 2124679 9591355234978298839 1 initial 937984 = ⟨5219482419726395594, 9526245697525657860⟩ :=
  extendBlock 2048 checkpoint_2124679_935936 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_940032 : block 2124679 9591355234978298839 1 initial 940032 = ⟨7955819647786619369, 5466321570415664241⟩ :=
  extendBlock 2048 checkpoint_2124679_937984 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_942080 : block 2124679 9591355234978298839 1 initial 942080 = ⟨8011701172991664125, 4253068284010989665⟩ :=
  extendBlock 2048 checkpoint_2124679_940032 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_944128 : block 2124679 9591355234978298839 1 initial 944128 = ⟨8201925544226044905, 8992246149133874670⟩ :=
  extendBlock 2048 checkpoint_2124679_942080 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_946176 : block 2124679 9591355234978298839 1 initial 946176 = ⟨9510327683042697243, 9087435064701907570⟩ :=
  extendBlock 2048 checkpoint_2124679_944128 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_948224 : block 2124679 9591355234978298839 1 initial 948224 = ⟨6260077243017499932, 4746212614997456852⟩ :=
  extendBlock 2048 checkpoint_2124679_946176 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_950272 : block 2124679 9591355234978298839 1 initial 950272 = ⟨7446723879264567501, 7469965174307248175⟩ :=
  extendBlock 2048 checkpoint_2124679_948224 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_952320 : block 2124679 9591355234978298839 1 initial 952320 = ⟨9399837338597054209, 7735034178766416882⟩ :=
  extendBlock 2048 checkpoint_2124679_950272 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_954368 : block 2124679 9591355234978298839 1 initial 954368 = ⟨4453996990299644652, 3658785202618592471⟩ :=
  extendBlock 2048 checkpoint_2124679_952320 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_956416 : block 2124679 9591355234978298839 1 initial 956416 = ⟨7357855342638597491, 6192869921935533127⟩ :=
  extendBlock 2048 checkpoint_2124679_954368 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_958464 : block 2124679 9591355234978298839 1 initial 958464 = ⟨6972711538793263905, 2855058704768082176⟩ :=
  extendBlock 2048 checkpoint_2124679_956416 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_960512 : block 2124679 9591355234978298839 1 initial 960512 = ⟨8646057033348963130, 5395120677741200619⟩ :=
  extendBlock 2048 checkpoint_2124679_958464 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_962560 : block 2124679 9591355234978298839 1 initial 962560 = ⟨9408442897736231520, 2364861092951128204⟩ :=
  extendBlock 2048 checkpoint_2124679_960512 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_964608 : block 2124679 9591355234978298839 1 initial 964608 = ⟨5295706327859959510, 6517874425542528900⟩ :=
  extendBlock 2048 checkpoint_2124679_962560 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_966656 : block 2124679 9591355234978298839 1 initial 966656 = ⟨2081292008895093441, 7409720269040111905⟩ :=
  extendBlock 2048 checkpoint_2124679_964608 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_968704 : block 2124679 9591355234978298839 1 initial 968704 = ⟨2001421183969865368, 5576799665652560626⟩ :=
  extendBlock 2048 checkpoint_2124679_966656 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_970752 : block 2124679 9591355234978298839 1 initial 970752 = ⟨6731244780466521533, 6445616008775811905⟩ :=
  extendBlock 2048 checkpoint_2124679_968704 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_972800 : block 2124679 9591355234978298839 1 initial 972800 = ⟨1733983580753396949, 6486842293230177848⟩ :=
  extendBlock 2048 checkpoint_2124679_970752 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_974848 : block 2124679 9591355234978298839 1 initial 974848 = ⟨6488147185092075870, 120628629938213993⟩ :=
  extendBlock 2048 checkpoint_2124679_972800 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_976896 : block 2124679 9591355234978298839 1 initial 976896 = ⟨2670784516068514583, 8271583649887414696⟩ :=
  extendBlock 2048 checkpoint_2124679_974848 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_978944 : block 2124679 9591355234978298839 1 initial 978944 = ⟨6932544078953146235, 5245402252888997040⟩ :=
  extendBlock 2048 checkpoint_2124679_976896 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_980992 : block 2124679 9591355234978298839 1 initial 980992 = ⟨213855017244546832, 7441632553844241102⟩ :=
  extendBlock 2048 checkpoint_2124679_978944 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_983040 : block 2124679 9591355234978298839 1 initial 983040 = ⟨1930926926767594298, 2883701183714437834⟩ :=
  extendBlock 2048 checkpoint_2124679_980992 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_985088 : block 2124679 9591355234978298839 1 initial 985088 = ⟨5799844316997621316, 5919883105864374994⟩ :=
  extendBlock 2048 checkpoint_2124679_983040 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_987136 : block 2124679 9591355234978298839 1 initial 987136 = ⟨2430587332680310931, 2126623650125605640⟩ :=
  extendBlock 2048 checkpoint_2124679_985088 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_989184 : block 2124679 9591355234978298839 1 initial 989184 = ⟨5904835182488517704, 2971901884941806280⟩ :=
  extendBlock 2048 checkpoint_2124679_987136 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_991232 : block 2124679 9591355234978298839 1 initial 991232 = ⟨316911241666053136, 3028381921934637911⟩ :=
  extendBlock 2048 checkpoint_2124679_989184 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_993280 : block 2124679 9591355234978298839 1 initial 993280 = ⟨8267152269601881135, 3904791082880511095⟩ :=
  extendBlock 2048 checkpoint_2124679_991232 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_995328 : block 2124679 9591355234978298839 1 initial 995328 = ⟨2212900525512759464, 4246366368797098731⟩ :=
  extendBlock 2048 checkpoint_2124679_993280 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_997376 : block 2124679 9591355234978298839 1 initial 997376 = ⟨2636764718160473253, 8973227990492159046⟩ :=
  extendBlock 2048 checkpoint_2124679_995328 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_999424 : block 2124679 9591355234978298839 1 initial 999424 = ⟨9107601081527948015, 7978161557196728973⟩ :=
  extendBlock 2048 checkpoint_2124679_997376 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1001472 : block 2124679 9591355234978298839 1 initial 1001472 = ⟨5082940804750484715, 4027622483265682394⟩ :=
  extendBlock 2048 checkpoint_2124679_999424 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1003520 : block 2124679 9591355234978298839 1 initial 1003520 = ⟨2852917714221110305, 1053690788784483242⟩ :=
  extendBlock 2048 checkpoint_2124679_1001472 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1005568 : block 2124679 9591355234978298839 1 initial 1005568 = ⟨4432693282578396213, 5152950125842380473⟩ :=
  extendBlock 2048 checkpoint_2124679_1003520 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1007616 : block 2124679 9591355234978298839 1 initial 1007616 = ⟨9339819646857140120, 8252263561428591703⟩ :=
  extendBlock 2048 checkpoint_2124679_1005568 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1009664 : block 2124679 9591355234978298839 1 initial 1009664 = ⟨9292560139805483596, 8503016279987471600⟩ :=
  extendBlock 2048 checkpoint_2124679_1007616 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1011712 : block 2124679 9591355234978298839 1 initial 1011712 = ⟨6305136166821875704, 752921676603408780⟩ :=
  extendBlock 2048 checkpoint_2124679_1009664 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1013760 : block 2124679 9591355234978298839 1 initial 1013760 = ⟨3081779478454312727, 6616711401502556685⟩ :=
  extendBlock 2048 checkpoint_2124679_1011712 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1015808 : block 2124679 9591355234978298839 1 initial 1015808 = ⟨8515808170701741359, 7797449870798597290⟩ :=
  extendBlock 2048 checkpoint_2124679_1013760 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1017856 : block 2124679 9591355234978298839 1 initial 1017856 = ⟨5237807006892177196, 5426785921200691118⟩ :=
  extendBlock 2048 checkpoint_2124679_1015808 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1019904 : block 2124679 9591355234978298839 1 initial 1019904 = ⟨1433815649963967421, 2731758895028381405⟩ :=
  extendBlock 2048 checkpoint_2124679_1017856 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1021952 : block 2124679 9591355234978298839 1 initial 1021952 = ⟨5256121363834203758, 6448305525696574877⟩ :=
  extendBlock 2048 checkpoint_2124679_1019904 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1024000 : block 2124679 9591355234978298839 1 initial 1024000 = ⟨2243876138059370342, 4518027018398891253⟩ :=
  extendBlock 2048 checkpoint_2124679_1021952 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1026048 : block 2124679 9591355234978298839 1 initial 1026048 = ⟨8799199807371386785, 876655794141657777⟩ :=
  extendBlock 2048 checkpoint_2124679_1024000 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1028096 : block 2124679 9591355234978298839 1 initial 1028096 = ⟨5345766895571484933, 424482858797159373⟩ :=
  extendBlock 2048 checkpoint_2124679_1026048 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1030144 : block 2124679 9591355234978298839 1 initial 1030144 = ⟨1040187209693780551, 3789941133600451101⟩ :=
  extendBlock 2048 checkpoint_2124679_1028096 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1032192 : block 2124679 9591355234978298839 1 initial 1032192 = ⟨6119641264881638279, 4477700802424687931⟩ :=
  extendBlock 2048 checkpoint_2124679_1030144 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1034240 : block 2124679 9591355234978298839 1 initial 1034240 = ⟨2163823860404498340, 2546177931152899776⟩ :=
  extendBlock 2048 checkpoint_2124679_1032192 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1036288 : block 2124679 9591355234978298839 1 initial 1036288 = ⟨1353849856859939616, 2758528681913605751⟩ :=
  extendBlock 2048 checkpoint_2124679_1034240 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1038336 : block 2124679 9591355234978298839 1 initial 1038336 = ⟨2465676531377407529, 2086401403355805633⟩ :=
  extendBlock 2048 checkpoint_2124679_1036288 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1040384 : block 2124679 9591355234978298839 1 initial 1040384 = ⟨288638057857563631, 2272466796905892116⟩ :=
  extendBlock 2048 checkpoint_2124679_1038336 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1042432 : block 2124679 9591355234978298839 1 initial 1042432 = ⟨3228439746025117061, 2691143996227970⟩ :=
  extendBlock 2048 checkpoint_2124679_1040384 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1044480 : block 2124679 9591355234978298839 1 initial 1044480 = ⟨2183432111806967165, 1916704113569401336⟩ :=
  extendBlock 2048 checkpoint_2124679_1042432 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1046528 : block 2124679 9591355234978298839 1 initial 1046528 = ⟨6309678888281056318, 3853018786298314199⟩ :=
  extendBlock 2048 checkpoint_2124679_1044480 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1048576 : block 2124679 9591355234978298839 1 initial 1048576 = ⟨7409762931443633924, 4334776428418311550⟩ :=
  extendBlock 2048 checkpoint_2124679_1046528 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1050624 : block 2124679 9591355234978298839 1 initial 1050624 = ⟨8938616696743436439, 5968258091158474327⟩ :=
  extendBlock 2048 checkpoint_2124679_1048576 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1052672 : block 2124679 9591355234978298839 1 initial 1052672 = ⟨1050897374814924306, 5310419949656142552⟩ :=
  extendBlock 2048 checkpoint_2124679_1050624 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1054720 : block 2124679 9591355234978298839 1 initial 1054720 = ⟨5756873671166609891, 407397994761644238⟩ :=
  extendBlock 2048 checkpoint_2124679_1052672 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1056768 : block 2124679 9591355234978298839 1 initial 1056768 = ⟨6856665843163969978, 4373582955998783680⟩ :=
  extendBlock 2048 checkpoint_2124679_1054720 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1058816 : block 2124679 9591355234978298839 1 initial 1058816 = ⟨8823465458843014518, 7844084012442396653⟩ :=
  extendBlock 2048 checkpoint_2124679_1056768 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1060864 : block 2124679 9591355234978298839 1 initial 1060864 = ⟨4737785004572465009, 3743778104774590415⟩ :=
  extendBlock 2048 checkpoint_2124679_1058816 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checkpoint_2124679_1062339 : block 2124679 9591355234978298839 1 initial 1062339 = ⟨795498349883112167, 5924931255529488172⟩ :=
  extendBlock 1475 checkpoint_2124679_1060864 (by decide +kernel)

theorem computed_2124679 : test 2124679 812187 (block 2124679 (2124679^3) 1 initial ((2124679-1)/2)) :=
  test_of_block checkpoint_2124679_1062339 (by decide +kernel)

end Paired718

theorem OMA.solution : OMA.R_oeis_a268112_R1_H2_R1_H2_R1.H1 := by
  intro p hp cases
  rcases cases with rfl|rfl
  · exact Paired718.digit hp (by decide) Paired718.computed_16843
  · exact Paired718.digit hp (by decide) Paired718.computed_2124679
