import OMAReductions.R_arxiv_1905_02856_R2

/-!
Credit: @Deldor14. A finite alternative to the SDP step motivating
arXiv:1905.02856. Reflecting the inputs exclusive to each of two
neighborhoods leaves two odd Lipschitz differences. Their product
is bounded by the square of the common sign sum, whose mean is the
size of the intersection.
-/
namespace CubeMaxCut
open Finset
variable {V : Type} [DecidableEq V]

private def sign (s : V → Bool) (x : V) : ℝ := if s x then 1 else -1

private noncomputable def total (S : Finset V) (s : V → Bool) : ℝ :=
  ∑ x ∈ S, sign s x

private def flip (S : Finset V) : Equiv.Perm (V → Bool) :=
  Function.Involutive.toPerm (fun s i => if i ∈ S then !(s i) else s i)
    (by intro s; funext i; by_cases h : i ∈ S <;> simp [h])

private theorem flipped (S : Finset V) (s : V → Bool) (i : V) :
    sign (flip S s) i = if i ∈ S then -sign s i else sign s i := by
  change sign (fun x => if x ∈ S then !(s x) else s x) i = _
  by_cases h : i ∈ S <;> cases a : s i <;> simp [sign,h,a]

private theorem unchanged {S T : Finset V} (h : ∀ i ∈ S, i ∉ T) (s : V → Bool) :
    total S (flip T s) = total S s :=
  sum_congr rfl fun i hi => by rw [flipped, if_neg (h i hi)]

private theorem mirror (S T : Finset V) (s : V → Bool) :
    total S (flip (S \ T) s) + total S s = 2 * total (S ∩ T) s := by
  have a : total (S ∩ T) (flip (S \ T) s) = total (S ∩ T) s :=
    unchanged (by intro i hi; simp only [mem_sdiff,mem_inter] at *; tauto) s
  have b : total (S \ T) (flip (S \ T) s) = -total (S \ T) s := by
    unfold total
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by rw [flipped,if_pos hi]
  have split (w : V → Bool) : total (S ∩ T) w + total (S \ T) w = total S w :=
    sum_inter_add_sum_sdiff S T (sign w)
  rw [← split (flip (S \ T) s),← split s,a,b]
  ring

private noncomputable def clip (x : ℝ) := max (-1 : ℝ) (min 1 x)

private theorem clip_le (x : ℝ) : -1 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

private theorem clip_id {x : ℝ} (a : -1 ≤ x) (b : x ≤ 1) : clip x = x := by
  rw [clip,min_eq_right b,max_eq_right a]

private theorem slope {x y : ℝ} (h : x ≤ y) : clip x ≤ clip y ∧ clip y - clip x ≤ y-x := by
  unfold clip
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

private theorem odd (x : ℝ) : clip (-x) = -clip x := by
  unfold clip
  simp only [max_def,min_def]
  split_ifs <;> linarith

private theorem lip (x y : ℝ) : |clip x + clip y| ≤ |x+y| := by
  rw [← sub_neg_eq_add,← odd,← sub_neg_eq_add x y]
  rcases le_total x (-y) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (slope h).1),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [(slope h).2]
  rw [abs_of_nonneg (sub_nonneg.mpr (slope h).1),abs_of_nonneg (sub_nonneg.mpr h)]
  exact (slope h).2

variable [Fintype V]

private theorem miss {i : V} {S : Finset V} (hi : i ∉ S) (f : ℝ → ℝ) :
    ∑ s, sign s i * f (total S s) = 0 := by
  have h := Equiv.sum_comp (flip {i}) (fun s => sign s i * f (total S s))
  have eq (s : V → Bool) : total S (flip {i} s) = total S s :=
    unchanged (by intro j hj hj'; exact hi ((mem_singleton.mp hj') ▸ hj)) s
  simp only [flipped,mem_singleton,if_true,neg_mul, eq,sum_neg_distrib] at h
  linarith

private theorem variance (S : Finset V) :
    ∑ s, (total S s)^2 = (Fintype.card (V → Bool) : ℝ) * S.card := by
  induction S using Finset.induction_on with
  | empty => simp [total]
  | @insert i S hi ih =>
    have eq (s : V → Bool) :
        (total (insert i S) s)^2 = 1 + 2 * (sign s i * total S s) + (total S s)^2 := by
      have sq : (sign s i)^2 = 1 := by cases h : s i <;> norm_num [sign,h]
      have ins : total (insert i S) s = sign s i + total S s := sum_insert hi
      rw [ins]
      nlinarith
    have zero := miss hi (fun x => x)
    simp only [eq,sum_add_distrib,← mul_sum,zero,ih,sum_const,card_univ,nsmul_eq_mul,
      card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    ring

private theorem gain {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4) (x : ℝ) :
    2*t*(1-4*t^2*x^2) ≤ clip (t*(x+1)) - clip (t*(x-1)) := by
  by_cases h : |t*x| ≤ 1/2
  · obtain ⟨hl,hh⟩ := abs_le.mp h
    rw [clip_id (by linarith : -1 ≤ t*(x+1)) (by linarith),
      clip_id (by linarith : -1 ≤ t*(x-1)) (by linarith)]
    nlinarith [mul_nonneg ht.le (sq_nonneg (t*x))]
  have hl := (slope (show t*(x-1) ≤ t*(x+1) by linarith)).1
  have sq : 1/4 ≤ (t*x)^2 := by nlinarith [sq_abs (t*x), not_le.mp h]
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (show 1-4*t^2*x^2 ≤ 0 by nlinarith)) (sub_nonneg.mpr hl)

private noncomputable def vote (t : ℝ) (S : Finset V) (s : V → Bool) :=
  clip (t * total S s)

private theorem influence {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4)
    {i : V} {S : Finset V} (hi : i ∈ S) (small : 16*t^2*S.card ≤ 1) :
    (Fintype.card (V → Bool) : ℝ) * (t/2) ≤ ∑ s, sign s i * vote t S s := by
  let T := S.erase i
  let g (s : V → Bool) := sign s i * vote t S s
  have pair (s : V → Bool) :
      2*t*(1-4*t^2*(total T s)^2) ≤ g s + g (flip {i} s) := by
    have same : total T (flip {i} s) = total T s :=
      unchanged (by intro j hj; simpa using (mem_erase.mp hj).1) s
    have plus (w : V → Bool) : total S w = total T w + sign w i :=
      (sum_erase_add _ _ hi).symm
    unfold g vote
    rw [plus,plus,same,flipped,if_pos (mem_singleton_self _)]
    have h := gain ht hu (total T s)
    rw [sub_eq_add_neg (total T s) 1] at h
    rcases (show sign s i = 1 ∨ sign s i = -1 by unfold sign; split <;> simp) with e|e <;>
      rw [e] <;> simp only [neg_neg,one_mul,neg_mul] <;> linarith
  have sum := sum_le_sum (s := univ) (fun s _ => pair s)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, variance, sum_const, card_univ,
    nsmul_eq_mul, mul_one, sum_add_distrib, Equiv.sum_comp (flip {i}) g] at sum
  have card : (T.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card (erase_subset i S)
  have bound : 16*t^2*T.card ≤ 1 :=
    le_trans (by gcongr : 16*t^2*T.card ≤ 16*t^2*S.card) small
  have ineq := mul_le_mul_of_nonneg_left bound
    (show 0 ≤ (Fintype.card (V → Bool) : ℝ) * t by positivity)
  change _ ≤ ∑ s, g s
  linarith [show 0 ≤ (Fintype.card (V → Bool) : ℝ) * t by positivity]

private theorem positive {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4)
    (i : V) {S : Finset V} (small : 16*t^2*S.card ≤ 1) :
    0 ≤ ∑ s, sign s i * vote t S s := by
  by_cases h : i ∈ S
  · exact le_trans (by positivity) (influence ht hu h small)
  exact le_of_eq (miss h (fun x => clip (t*x))).symm

private theorem shared (t : ℝ) (S T : Finset V) :
    ∑ s, vote t S s * vote t T s ≤
      (Fintype.card (V → Bool) : ℝ) * (t^2 * (S ∩ T).card) := by
  let pair (A B : Finset V) (s : V → Bool) :=
    vote t A (flip (A \ B) s) + vote t A s
  have size (A B : Finset V) (s : V → Bool) :
      |pair A B s| ≤ |2*t*total (A ∩ B) s| := by
    refine le_trans (lip _ _) (le_of_eq ?_)
    rw [← mul_add,mirror]
    ring_nf
  have fixed (A B : Finset V) (s : V → Bool) :
      total A (flip (B \ A) s) = total A s :=
    unchanged (by intro i hi h; exact (mem_sdiff.mp h).2 hi) s
  have stable (s : V → Bool) : pair S T (flip (T \ S) s) = pair S T s := by
    have a := mirror S T (flip (T \ S) s)
    have b : total (S ∩ T) (flip (T \ S) s) = total (S ∩ T) s :=
      unchanged (by intro i hi h; exact (mem_sdiff.mp h).2 (mem_inter.mp hi).1) s
    rw [fixed,b] at a
    have c := add_right_cancel (a.trans (mirror S T s).symm)
    unfold pair vote
    rw [c,fixed]
  have first := Equiv.sum_comp (flip (S \ T))
    (fun s => vote t S s * vote t T s)
  have f (s : V → Bool) : vote t T (flip (S \ T) s) = vote t T s := by
    unfold vote
    rw [fixed]
  simp only [f] at first
  have second := Equiv.sum_comp (flip (T \ S)) (fun s => pair S T s * vote t T s)
  simp only [stable] at second
  have eq : ∑ s, pair S T s * pair T S s =
      4 * ∑ s, vote t S s * vote t T s := by
    simp only [show ∀ s, pair T S s = vote t T (flip (T \ S) s) + vote t T s from
      fun _ => rfl,mul_add,sum_add_distrib,second]
    unfold pair
    simp only [add_mul,sum_add_distrib,first]
    ring
  have upper (s : V → Bool) : pair S T s * pair T S s ≤ 4*t^2*(total (S ∩ T) s)^2 := by
    have h := size T S s
    rw [inter_comm T S] at h
    calc
      _ ≤ |pair S T s| * |pair T S s| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |2*t*total (S ∩ T) s| * |2*t*total (S ∩ T) s| :=
        mul_le_mul (size S T s) h (abs_nonneg _) (abs_nonneg _)
      _ = _ := by rw [← sq,sq_abs]; ring
  have h := sum_le_sum (s := univ) (fun s _ => upper s)
  rw [eq,← mul_sum,variance] at h
  linarith

end CubeMaxCut
open CubeMaxCut

theorem OMA.solution : OMA.R_arxiv_1905_02856_R2.H1 := by
  intro V _ _ B t ht hu small
  refine ⟨fun s i => sign s i - vote t (B i) s,?_,?_⟩
  · intro s i
    have h := clip_le (t * total (B i) s)
    change |sign s i - clip (t * total (B i) s)| ≤ 2
    rw [abs_le]
    rcases (show sign s i = 1 ∨ sign s i = -1 by unfold sign; split <;> simp) with e|e <;>
      rw [e] <;> constructor <;> linarith
  intro i j ij covers
  have zero : ∑ s, sign s i * sign s j = 0 := by
    have h := miss (S := {j}) (i := i) (by simpa using ij) (fun x => x)
    simpa [total] using h
  have bound := shared t (B i) (B j)
  have expansion (s : V → Bool) :
      (sign s i - vote t (B i) s) * (sign s j - vote t (B j) s) =
        sign s i * sign s j - sign s i * vote t (B j) s -
        sign s j * vote t (B i) s + vote t (B i) s * vote t (B j) s := by ring
  simp only [expansion,Finset.sum_add_distrib,Finset.sum_sub_distrib,zero]
  rcases covers with h|h
  · linarith [influence ht hu h (small j),positive ht hu j (small i)]
  linarith [influence ht hu h (small i),positive ht hu i (small j)]
