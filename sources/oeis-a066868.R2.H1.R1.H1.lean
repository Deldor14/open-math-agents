import OMAReductions.R_oeis_a066868_R2_H1_R1
import Mathlib

/-!
Sharp window 40 for the two-prime extension of the sieve for A066868.
Credit @Deldor14. Enumeration adapted from
https://github.com/lefttosolve2/open-math-agents/pull/250611,
using Nat.nth_count as in @antigravity's PR #211780.
For each class modulo 210 we exhibit five surviving indices. Every
triple of them has gcd of differences dividing a power of 210.
Thus each additional prime eliminates at most two of the five.
-/
namespace TwoPrimeSieve

open OMA.S_oeis_a066868 Finset
private theorem safePredicate :
    IsSafePrime = (fun q : ℕ => q % 2 = 1 ∧ ((q-1)/2).Prime ∧ q.Prime) := by
  funext q; apply propext
  constructor
  · rintro ⟨hp,r,hr,rfl⟩
    exact ⟨by omega, by rwa [show (2*r+1-1)/2=r by omega], hp⟩
  · rintro ⟨ho,hr,hq⟩
    exact ⟨hq,_,hr,by omega⟩

/-- Above 87 both prime factors exceed 43. The cheap gcd filter
only needs to be necessary, since the listed terms are tested directly. -/
private def maybeSafe (q : ℕ) : Bool :=
  if q ≤ 87 then decide (q % 2 = 1 ∧ ((q-1)/2).Prime ∧ q.Prime)
  else decide (q % 2 = 1 ∧ (q*((q-1)/2)).Coprime 13082761331670030)

private theorem filterSafe (q : ℕ) (h : IsSafePrime q) : maybeSafe q = true := by
  rw [safePredicate] at h
  unfold maybeSafe
  split
  · exact decide_eq_true h
  · apply decide_eq_true
    rw [show 13082761331670030 = primorial 43 by decide +kernel]
    obtain ⟨odd,rp,qp⟩ := h
    exact ⟨odd,Nat.coprime_mul_iff_left.mpr
      ⟨qp.coprime_iff_not_dvd.mpr (fun d => by have := qp.dvd_primorial_iff.mp d; omega),
       rp.coprime_iff_not_dvd.mpr (fun d => by have := rp.dvd_primorial_iff.mp d; omega)⟩⟩

private def safeSum (k : ℕ) := (([5, 7, 11, 23, 47, 59, 83, 107, 167, 179, 227, 263, 347, 359, 383, 467, 479, 503, 563, 587, 719, 839, 863, 887, 983, 1019, 1187, 1283, 1307, 1319, 1367, 1439, 1487, 1523, 1619, 1823, 1907, 2027, 2039, 2063] : List ℕ).take k).sum

private def gap (l u : ℕ) : Prop :=
  l ≤ u ∧ IsSafePrime u ∧ ((List.range (u-l)).all fun t => !maybeSafe (l+t)) = true

private theorem certifyGap {l u : ℕ} (le : l ≤ u) (odd : u % 2 = 1)
    (r : ((u-1)/2).Prime) (q : u.Prime)
    (clear : ((List.range (u-l)).all fun t => !maybeSafe (l+t)) = true) :
    gap l u := by
  refine ⟨le,?_,clear⟩
  rw [safePredicate]
  exact ⟨odd,r,q⟩

private theorem step0 : gap 0 5 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step1 : gap 6 7 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step2 : gap 8 11 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step3 : gap 12 23 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step4 : gap 24 47 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step5 : gap 48 59 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step6 : gap 60 83 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step7 : gap 84 107 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step8 : gap 108 167 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step9 : gap 168 179 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step10 : gap 180 227 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step11 : gap 228 263 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step12 : gap 264 347 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step13 : gap 348 359 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step14 : gap 360 383 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step15 : gap 384 467 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step16 : gap 468 479 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step17 : gap 480 503 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step18 : gap 504 563 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step19 : gap 564 587 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step20 : gap 588 719 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step21 : gap 720 839 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step22 : gap 840 863 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step23 : gap 864 887 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step24 : gap 888 983 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step25 : gap 984 1019 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step26 : gap 1020 1187 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step27 : gap 1188 1283 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step28 : gap 1284 1307 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step29 : gap 1308 1319 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step30 : gap 1320 1367 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step31 : gap 1368 1439 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step32 : gap 1440 1487 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step33 : gap 1488 1523 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step34 : gap 1524 1619 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step35 : gap 1620 1823 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step36 : gap 1824 1907 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step37 : gap 1908 2027 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step38 : gap 2028 2039 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
private theorem step39 : gap 2040 2063 := by
  exact certifyGap (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)

private inductive Chain : ℕ → List ℕ → Prop
  | nil (l : ℕ) : Chain l []
  | cons {l x : ℕ} {xs : List ℕ} : gap l x → Chain (x+1) xs → Chain l (x::xs)

private theorem enumeratePrefix (P : ℕ → Prop) [DecidablePred P]
    (heq : IsSafePrime = P) (xs : List ℕ) (verified : Chain 0 xs) :
    ∀ k ≤ xs.length, ∑ i ∈ range k, Nat.nth IsSafePrime i = (xs.take k).sum := by
  rw [heq]
  have aux (l : List ℕ) (lo j : ℕ) (hc : Nat.count P lo=j) (hv : Chain lo l) :
      ∀ k ≤ l.length, ∑ i ∈ range k, Nat.nth P (j+i) = (l.take k).sum := by
    induction l generalizing lo j with
    | nil => intro k hk; simp_all
    | cons x l ih =>
      cases hv
      rename_i step ht
      obtain ⟨hle,hx,hzero⟩ := step
      have hx' : P x := by rwa [← heq]
      have cx : Nat.count P x=j := by
        have hg := Nat.count_add P lo (x-lo)
        have empty : Nat.count (fun t => P (lo+t)) (x-lo) = 0 := by
          apply Nat.count_iff_forall_not.mpr
          intro t ht hp
          have miss := List.all_eq_true.mp hzero t (List.mem_range.mpr ht)
          have hh := filterSafe (lo+t) (by rwa [heq])
          simp [hh] at miss
        rw [show lo+(x-lo)=x by omega,empty,hc,add_zero] at hg
        exact hg
      have nx : Nat.nth P j=x := cx ▸ Nat.nth_count hx'
      have cnext : Nat.count P (x+1)=j+1 := by rw [Nat.count_succ,if_pos hx',cx]
      intro k hk; cases k with
      | zero => simp
      | succ k =>
        rw [Finset.sum_range_succ']
        simp only [List.take_succ_cons,List.sum_cons,Nat.add_zero,nx]
        rw [add_comm]
        congr 1
        simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (x+1) (j+1) cnext ht k (by simpa using hk)
  simpa only [Nat.zero_add] using aux xs 0 0 (Nat.count_zero P) verified



set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem first40 : ∀ k ≤ 40, ∑ i ∈ range k, Nat.nth IsSafePrime i = safeSum k := by
  refine enumeratePrefix _ safePredicate ([5, 7, 11, 23, 47, 59, 83, 107, 167, 179, 227, 263, 347, 359, 383, 467, 479, 503, 563, 587, 719, 839, 863, 887, 983, 1019, 1187, 1283, 1307, 1319, 1367, 1439, 1487, 1523, 1619, 1823, 1907, 2027, 2039, 2063] : List ℕ) ?_
  refine Chain.cons step0 ?_
  refine Chain.cons step1 ?_
  refine Chain.cons step2 ?_
  refine Chain.cons step3 ?_
  refine Chain.cons step4 ?_
  refine Chain.cons step5 ?_
  refine Chain.cons step6 ?_
  refine Chain.cons step7 ?_
  refine Chain.cons step8 ?_
  refine Chain.cons step9 ?_
  refine Chain.cons step10 ?_
  refine Chain.cons step11 ?_
  refine Chain.cons step12 ?_
  refine Chain.cons step13 ?_
  refine Chain.cons step14 ?_
  refine Chain.cons step15 ?_
  refine Chain.cons step16 ?_
  refine Chain.cons step17 ?_
  refine Chain.cons step18 ?_
  refine Chain.cons step19 ?_
  refine Chain.cons step20 ?_
  refine Chain.cons step21 ?_
  refine Chain.cons step22 ?_
  refine Chain.cons step23 ?_
  refine Chain.cons step24 ?_
  refine Chain.cons step25 ?_
  refine Chain.cons step26 ?_
  refine Chain.cons step27 ?_
  refine Chain.cons step28 ?_
  refine Chain.cons step29 ?_
  refine Chain.cons step30 ?_
  refine Chain.cons step31 ?_
  refine Chain.cons step32 ?_
  refine Chain.cons step33 ?_
  refine Chain.cons step34 ?_
  refine Chain.cons step35 ?_
  refine Chain.cons step36 ?_
  refine Chain.cons step37 ?_
  refine Chain.cons step38 ?_
  refine Chain.cons step39 ?_
  exact Chain.nil _

private abbrev test (x y z : ℕ) : Prop := Nat.gcd (y-x) (z-x) ∣ 210^15

private theorem three {n p x y z : ℕ} (hp : p.Prime) (hw : (n+x).Coprime 210)
    (ht : test x y z) (u : p ∣ n+x) (v : p ∣ n+y) (w : p ∣ n+z) : False := by
  have dy : p ∣ y-x := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub v u
  have dz : p ∣ z-x := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub w u
  have d : p ∣ 210^15 := (Nat.dvd_gcd dy dz).trans ht
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,u,hp.dvd_of_dvd_pow d⟩) hw


theorem exclusion (n p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (x : Fin 5 → ℕ) (wheel : ∀ i, (n+x i).Coprime 210)
    (t012 : test (x 0) (x 1) (x 2))
    (t013 : test (x 0) (x 1) (x 3))
    (t014 : test (x 0) (x 1) (x 4))
    (t023 : test (x 0) (x 2) (x 3))
    (t024 : test (x 0) (x 2) (x 4))
    (t034 : test (x 0) (x 3) (x 4))
    (t123 : test (x 1) (x 2) (x 3))
    (t124 : test (x 1) (x 2) (x 4))
    (t134 : test (x 1) (x 3) (x 4))
    (t234 : test (x 2) (x 3) (x 4))

    : ∃ i, (n+x i).Coprime (210*p*q) := by
  by_contra! h
  have col (i : Fin 5) : p ∣ n+x i ∨ q ∣ n+x i := by
    by_contra! miss
    exact h i (Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
      ⟨wheel i,(hp.coprime_iff_not_dvd.mpr miss.1).symm⟩,(hq.coprime_iff_not_dvd.mpr miss.2).symm⟩)
  rcases col 0 with h0|h0
  · rcases col 1 with h1|h1
    · rcases col 2 with h2|h2
      · exact three hp (wheel 0) t012 h0 h1 h2
      · rcases col 3 with h3|h3
        · exact three hp (wheel 0) t013 h0 h1 h3
        · rcases col 4 with h4|h4
          · exact three hp (wheel 0) t014 h0 h1 h4
          · exact three hq (wheel 2) t234 h2 h3 h4
    · rcases col 2 with h2|h2
      · rcases col 3 with h3|h3
        · exact three hp (wheel 0) t023 h0 h2 h3
        · rcases col 4 with h4|h4
          · exact three hp (wheel 0) t024 h0 h2 h4
          · exact three hq (wheel 1) t134 h1 h3 h4
      · rcases col 3 with h3|h3
        · rcases col 4 with h4|h4
          · exact three hp (wheel 0) t034 h0 h3 h4
          · exact three hq (wheel 1) t124 h1 h2 h4
        · exact three hq (wheel 1) t123 h1 h2 h3
  · rcases col 1 with h1|h1
    · rcases col 2 with h2|h2
      · rcases col 3 with h3|h3
        · exact three hp (wheel 1) t123 h1 h2 h3
        · rcases col 4 with h4|h4
          · exact three hp (wheel 1) t124 h1 h2 h4
          · exact three hq (wheel 0) t034 h0 h3 h4
      · rcases col 3 with h3|h3
        · rcases col 4 with h4|h4
          · exact three hp (wheel 1) t134 h1 h3 h4
          · exact three hq (wheel 0) t024 h0 h2 h4
        · exact three hq (wheel 0) t023 h0 h2 h3
    · rcases col 2 with h2|h2
      · rcases col 3 with h3|h3
        · rcases col 4 with h4|h4
          · exact three hp (wheel 2) t234 h2 h3 h4
          · exact three hq (wheel 0) t014 h0 h1 h4
        · exact three hq (wheel 0) t013 h0 h1 h3
      · exact three hq (wheel 0) t012 h0 h1 h2


private def sums : Array ℕ := #[0, 5, 12, 23, 46, 93, 152, 235, 342, 509, 688, 915, 1178, 1525, 1884, 2267, 2734, 3213, 3716, 4279, 4866, 5585, 6424, 7287, 8174, 9157, 10176, 11363, 12646, 13953, 15272, 16639, 18078, 19565, 21088, 22707, 24530, 26437, 28464, 30503, 32566]
private theorem summed (k : ℕ) (hk : k ≤ 40) : safeSum k = sums[k]! := by
  have t : ((List.range 41).all fun j => decide (safeSum j = sums[j]!))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp t k (List.mem_range.mpr (by omega)))

private def rows : Array ℕ := #[407429634,424448193,578905358,391451337,271622532,288649537,238051456,255094977,169885824,595915465,578380804,323252545,238059904,424997443,169885824,254579011,406897028,288649537,203448448,356307393,372801794,288133443,408494726,525144907,238059648,254046401,374407808,356839747,305176964,489992513,442573698,659329473,374383104,391451587,271622532,288649537,442523776,456970691,169885824,356299333,578389392,491024705,238059904,322753091,374399234,356823621,271622532,288649537,203448448,356291009,442007810,558150211,408494858,390927179,238059904,254046401,338182272,391442755,474005892,489976129,407429634,457994433,374383104,289190467,373334404,323277511,339263616,255094977,339780096,356299333,613008516,491565377,340321030,425014089,169885824,356839747,271622532,288649537,304111744,524079687,372801794,288133443,509657734,595424331,203448448,322736321,374399234,492655685,271622532,489976129,440984066,321155265,542679552,289190467,373342852,288649537,339263872,356282561,169885824,356299333,578380804,323252545,238059904,424473411,169885824,254579011,373334404,592253767,305168512,356291009,576258952,288133443,407421574,526201675,305709442,357339585,271073408,356839747,271622532,489976129,442573314,458002883,374383104,289190467,406897286,491024705,238051456,322752705,441516290,391426629,578380804,323252545,238059904,322753091,169885824,289190467,373342852,288649537,338723200,356291009,439910658,455905603,509682438,390927179,203448448,255094977,271073408,356839747,473997700,595382983,407429634,321155265,374383104,289190467,305176964,322220353,339263874,357355969,169885824,492655557,578380804,323252545,407404928,322753091,169885824,254579011,406897286,491024705,203448448,525660737,442032386,491041349,407421574,425538637,203448448,254046401,271073408,594351043,474006148,489976129,611943304,455372993,575709696,356299331,406897028,288649537,238051456,255094977,169885824,356299333,611935236,525144775,305709568,322753091,339780096,254579011,405840260,390910273,340312450,626299329,372801794,493687107,508084870,390927179,304111744,255103427,271073408,356839747,507560582,527724865]
private def index (a j : ℕ) := (rows[a]! >>> (6*j)) % 64 + 1
private def x (a j : ℕ) := sums[index a j]!
private def verify (a : ℕ) : Bool :=
    ((List.range 5).all fun j => decide (index a j ≤ 40 ∧ (a+x a j).Coprime 210)) &&
      decide (test (x a 0) (x a 1) (x a 2) ∧
        test (x a 0) (x a 1) (x a 3) ∧
        test (x a 0) (x a 1) (x a 4) ∧
        test (x a 0) (x a 2) (x a 3) ∧
        test (x a 0) (x a 2) (x a 4) ∧
        test (x a 0) (x a 3) (x a 4) ∧
        test (x a 1) (x a 2) (x a 3) ∧
        test (x a 1) (x a 2) (x a 4) ∧
        test (x a 1) (x a 3) (x a 4) ∧
        test (x a 2) (x a 3) (x a 4))

private def chunk (b : ℕ) : Bool := (List.range 15).all fun i => verify (15*b+i)

private theorem block0 : chunk 0 = true := by decide +kernel
private theorem block1 : chunk 1 = true := by decide +kernel
private theorem block2 : chunk 2 = true := by decide +kernel
private theorem block3 : chunk 3 = true := by decide +kernel
private theorem block4 : chunk 4 = true := by decide +kernel
private theorem block5 : chunk 5 = true := by decide +kernel
private theorem block6 : chunk 6 = true := by decide +kernel
private theorem block7 : chunk 7 = true := by decide +kernel
private theorem block8 : chunk 8 = true := by decide +kernel
private theorem block9 : chunk 9 = true := by decide +kernel
private theorem block10 : chunk 10 = true := by decide +kernel
private theorem block11 : chunk 11 = true := by decide +kernel
private theorem block12 : chunk 12 = true := by decide +kernel
private theorem block13 : chunk 13 = true := by decide +kernel

private theorem table (a : ℕ) (ha : a < 210) : verify a = true := by
  have aux (b : ℕ) (hb : b < 14) : chunk b = true := by
    interval_cases b
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13

  have H := List.all_eq_true.mp (aux (a/15) (by omega)) (a%15) (List.mem_range.mpr (by omega))
  rwa [show 15*(a/15)+a%15=a by omega] at H

theorem window40 : OMA.R_oeis_a066868_R2_H1_R1.H1 := by
  intro n p q hp hq
  let a := n % 210
  have ha : a < 210 := Nat.mod_lt _ (by decide)
  have row := table a ha
  unfold verify at row
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at row
  have wheel (i : Fin 5) : (n+x a i).Coprime 210 := by
    rw [Nat.coprime_iff_gcd_eq_one, ← ((Nat.mod_modEq n 210).add_right (x a i)).gcd_eq]
    exact (row.1 i i.isLt).2
  obtain ⟨t012,t013,t014,t023,t024,t034,t123,t124,t134,t234⟩ := row.2
  obtain ⟨j,hj⟩ := exclusion n p q hp hq (fun i => x a i) wheel
    t012 t013 t014 t023 t024 t034 t123 t124 t134 t234
  have le := (row.1 j j.isLt).1
  exact ⟨index a j,by dsimp only [index]; omega,le,by rw [first40 _ le,summed _ le]; exact hj⟩

theorem sharp : Nat.Prime 11 ∧ Nat.Prime 2089 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 39 →
    ¬ (2654431+∑ i ∈ range k, Nat.nth IsSafePrime i).Coprime (210*11*2089) := by
  refine ⟨by decide,by norm_num,?_⟩
  intro k hk hle
  rw [first40 _ (by omega)]
  have tab : ((List.range 39).all fun i =>
      !decide ((2654431+safeSum (i+1)).Coprime (210*11*2089)))=true := by decide +kernel
  have h := List.all_eq_true.mp tab (k-1) (List.mem_range.mpr (by omega))
  simpa only [show k-1+1=k by omega,Bool.not_eq_true',decide_eq_false_iff_not] using h

end TwoPrimeSieve

theorem OMA.solution : OMA.R_oeis_a066868_R2_H1_R1.H1 := TwoPrimeSieve.window40
