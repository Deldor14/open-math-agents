import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R3

/-! A cyclic labelling of a subdivision of the claw, with arms ordered as in R3.
   The first arm starts at n and oscillates in [n-a+1,n]. The second stays in
   [1,a+b-1]. The third uses negative residues, starting at -(n-1). -/
namespace SpiderLabel

def lab (a b n i : ℕ) : ℕ :=
  if i = 0 then 0
  else if i ≤ a then
    if i % 2 = 1 then n - i/2 else n - a + i/2
  else if i ≤ a+b then
    if (i-a) % 2 = 1 then a+b-1-(i-a)/2 else (i-a)/2
  else
    if (i-(a+b)) % 2 = 1 then n+2+(i-(a+b))/2 else 2*n+1-(i-(a+b))/2

def mag (a b n j : ℕ) : ℕ :=
  if j = 1 then n
  else if j ≤ a then a+1-j
  else if j ≤ a+b then a+b-(j-a)
  else n-(j-(a+b))

def Step (a b i j : ℕ) : Prop :=
  (i = 0 ∧ (j = 1 ∨ j = a+1 ∨ j = a+b+1)) ∨
    (1 ≤ i ∧ i ≠ a ∧ i ≠ a+b ∧ j = i+1)

variable {a b c n i j k l : ℕ}

theorem bounded (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : a+b+c = n) (hi : i ≤ n) : lab a b n i < 2*n+1 := by
  unfold lab
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
theorem distinct (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : a+b+c = n) (hi : i ≤ n) (hj : j ≤ n)
    (he : lab a b n i = lab a b n j) : i = j := by
  unfold lab at he
  split_ifs at he <;> omega

theorem lengths (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : a+b+c = n) (hj : j ≤ n) (hp : 0 < j) :
    1 ≤ mag a b n j ∧ mag a b n j ≤ n := by
  unfold mag
  split_ifs <;> omega

theorem locate (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : a+b+c = n) (hj : j ≤ n) (hl : l ≤ n)
    (hp : 0 < j) (hq : 0 < l) (he : mag a b n j = mag a b n l) : j = l := by
  unfold mag at he
  split_ifs at he <;> omega

end SpiderLabel

namespace SpiderLabel

variable {a b c n i j k l : ℕ}

def delta (n x y : ℕ) : ℕ := if x ≤ y then y-x else 2*n+1+y-x

theorem difference (x y : Fin (2*n+1)) :
    (y - x).val = delta n x.val y.val := by
  rw [Fin.val_sub]
  unfold delta
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

-- Reading the edges outwards gives n, then a-1 down to 1 on the short arm,
-- a+b-1 down to a on the middle arm, and n-1 down to a+b on the long arm.
set_option maxHeartbeats 2400000 in
theorem realize (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : a+b+c = n) (hj : j ≤ n) (hs : Step a b i j) :
    delta n (lab a b n i) (lab a b n j) = mag a b n j ∨
    delta n (lab a b n i) (lab a b n j) + mag a b n j = 2*n+1 := by
  unfold Step at hs
  unfold lab mag delta
  split_ifs <;> omega

theorem flip (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : a+b+c = n) (hj : j ≤ n) (hs : Step a b i j) :
    delta n (lab a b n i) (lab a b n j) +
      delta n (lab a b n j) (lab a b n i) = 2*n+1 := by
  unfold Step at hs
  have h : lab a b n i ≠ lab a b n j := fun eq =>
    (show i ≠ j by omega) (distinct ha hab hbc hn (by omega) hj eq)
  have h₁ := bounded ha hab hbc hn (show i ≤ n by omega)
  have h₂ := bounded ha hab hbc hn hj
  unfold delta
  split_ifs <;> omega

end SpiderLabel

namespace SpiderLabel

variable {a b c n i j k l : ℕ}

theorem recover (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : a+b+c = n) (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (hl : l ≤ n)
    (h : Step a b i j ∨ Step a b j i) (g : Step a b k l ∨ Step a b l k)
    (he : delta n (lab a b n i) (lab a b n j) =
      delta n (lab a b n k) (lab a b n l)) : i = k ∧ j = l := by
  have aux {x y u v : ℕ} (hy : y ≤ n) (hv : v ≤ n)
      (hs : Step a b x y) (ht : Step a b u v)
      (eq : delta n (lab a b n x) (lab a b n y) = delta n (lab a b n u) (lab a b n v) ∨
        delta n (lab a b n x) (lab a b n y) + delta n (lab a b n u) (lab a b n v) = 2*n+1) :
      x = u ∧ y = v := by
    have r := realize ha hab hbc hn hy hs
    have s := realize ha hab hbc hn hv ht
    unfold Step at hs ht
    have py : 0 < y := by omega
    have pv : 0 < v := by omega
    have ry := lengths ha hab hbc hn hy py
    have rv := lengths ha hab hbc hn hv pv
    have yy := locate ha hab hbc hn hy hv py pv (by omega)
    exact ⟨by omega, yy⟩
  rcases h with h | h <;> rcases g with g | g
  · exact aux hj hl h g (.inl he)
  · have f := flip ha hab hbc hn hk g
    obtain ⟨rfl, rfl⟩ := aux hj hk h g (.inr (by omega))
    omega
  · have f := flip ha hab hbc hn hi h
    obtain ⟨rfl, rfl⟩ := aux hi hl h g (.inr (by omega))
    omega
  · have f := flip ha hab hbc hn hi h
    have t := flip ha hab hbc hn hk g
    exact (aux hi hk h g (.inl (by omega))).symm

end SpiderLabel

open SpiderLabel in
theorem OMA.solution : OMA.R_KotzigConjecture_kotzig_conjecture_R3.H1 := by
  intro V _ T _ n _ h
  obtain ⟨a, b, c, ha, hab, hbc, hn, ⟨f⟩⟩ := h
  let e : V ↪ Fin (2*n+1) :=
    ⟨fun v => ⟨lab a b n (f v).val, bounded ha hab hbc hn (Nat.le_of_lt_succ (f v).isLt)⟩,
      fun x y eq => f.injective (Fin.ext (distinct ha hab hbc hn
        (Nat.le_of_lt_succ (f x).isLt) (Nat.le_of_lt_succ (f y).isLt)
        (congrArg Fin.val eq)))⟩
  have arc (d : T.Dart) : Step a b (f d.fst).val (f d.snd).val ∨
      Step a b (f d.snd).val (f d.fst).val :=
    ((SimpleGraph.fromRel_adj _ _ _).mp (f.map_rel_iff.mpr d.adj)).2
  refine ⟨e, ?_⟩
  intro d d' eq
  have t := congrArg Fin.val eq
  change (e d.snd - e d.fst).val = (e d'.snd - e d'.fst).val at t
  rw [difference, difference] at t
  have le (v : V) := Nat.le_of_lt_succ (f v).isLt
  have q := recover ha hab hbc hn (le d.fst) (le d.snd) (le d'.fst) (le d'.snd)
    (arc d) (arc d') t
  exact SimpleGraph.Dart.ext d d' (Prod.ext (f.injective (Fin.ext q.1))
    (f.injective (Fin.ext q.2)))
