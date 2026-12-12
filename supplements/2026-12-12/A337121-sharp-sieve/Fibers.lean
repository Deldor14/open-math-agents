import Parameters
import FiniteSieve
namespace A337121Sieve
open Finset A337121Upper

def smallSet (p m : ℕ) := (pairs p).filter fun z => gapM z=m
def largeSet (p k H : ℕ) := (pairs p).filter fun z => gapK z=k ∧ H<gapM z

private lemma unique {p : ℕ} {u v : ℕ×ℕ} (hu : u∈pairs p) (hv : v∈pairs p)
    (m : gapM u=gapM v) (k : gapK u=gapK v) : u=v := by
  have x := (parameters hu).large
  have y := (parameters hu).small
  rw [m,k] at x y
  have := (parameters hv).large
  have := (parameters hv).small
  exact Prod.ext (by omega) (by omega)

private lemma gap_lt {p : ℕ} {u : ℕ×ℕ} (hu : u∈pairs p) : gapK u*gapM u<p := by
  rw [(parameters hu).gap]
  exact (Nat.sub_le _ _).trans_lt (mem_range.mp (mem_product.mp (mem_filter.mp hu).1).1)

private lemma split_card (F : Finset (ℕ×ℕ)) (W : ℕ) (f : ℕ×ℕ → ℕ)
    (D : Finset ℕ) (exc : Set.InjOn Prod.snd (F : Set (ℕ×ℕ)))
    (inside : ∀ z ∈ F, W<z.2 → f z∈D) (inj : Set.InjOn f (F : Set (ℕ×ℕ))) :
    F.card ≤ W+1+D.card := by
  let L := F.filter fun z => z.2≤W
  let U := F.filter fun z => W<z.2
  have low : L.card ≤ (range (W+1)).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro z hz; exact mem_range.mpr (by have := (mem_filter.mp hz).2; omega)
    · exact exc.mono (filter_subset _ _)
  have high : U.card ≤ D.card := by
    apply card_le_card_of_injOn f
    · intro z hz; exact inside z (mem_filter.mp hz).1 (mem_filter.mp hz).2
    · exact inj.mono (filter_subset _ _)
  have tot : L.card+U.card=F.card := by
    simpa [L,U,not_le] using F.card_filter_add_card_filter_not (p:=fun z => z.2≤W)
  simp only [card_range] at low
  omega

theorem small_sift (p m W : ℕ) : (smallSet p m).card ≤ W+1+
    (survivors (fun q => mask q (smallTest p m q)) (smallPrimes p m W) (p/m+1)).card := by
  apply split_card _ _ gapK
  · intro u hu v hv e
    obtain ⟨hu,um⟩ := mem_filter.mp hu
    obtain ⟨hv,vm⟩ := mem_filter.mp hv
    have a := (parameters hu).small
    have b := (parameters hv).small
    rw [um] at a
    rw [vm] at b
    change u.2=v.2 at e
    have ke : gapK u*m=gapK v*m := by omega
    exact unique hu hv (um.trans vm.symm) (Nat.eq_of_mul_eq_mul_right (um ▸ (parameters hu).pos) ke)
  · intro z hz hy
    have zp : z∈pairs p := (mem_filter.mp hz).1
    have zm : gapM z=m := (mem_filter.mp hz).2
    rw [←zm]
    apply mem_filter.mpr
    have lim : gapK z≤p/gapM z := (Nat.le_div_iff_mul_le (parameters zp).pos).mpr (gap_lt zp).le
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le lim),fun q hq => small_avoids zp hy hq⟩
  · intro u hu v hv e
    obtain ⟨hu,um⟩ := mem_filter.mp hu
    obtain ⟨hv,vm⟩ := mem_filter.mp hv
    exact unique hu hv (um.trans vm.symm) e

theorem large_sift (p k W H : ℕ) (wk : 1≤W) (wh : W≤H) :
    (largeSet p k H).card ≤ W+1+
    (survivors (fun q => mask q (largeTest p k q)) (largePrimes p k W) (p/k+1)).card := by
  apply split_card _ _ gapM
  · intro u hu v hv e
    obtain ⟨hu,uk,_⟩ := mem_filter.mp hu
    obtain ⟨hv,vk,_⟩ := mem_filter.mp hv
    have a := (parameters hu).small
    have b := (parameters hv).small
    have lo := (parameters hu).lower
    rw [uk] at a lo
    rw [vk] at b
    change u.2=v.2 at e
    have ke : (k-1)*gapM u=(k-1)*gapM v := by
      have sk : k=k-1+1 := by omega
      conv at a => lhs; rhs; lhs; rw [sk]
      conv at b => lhs; rhs; lhs; rw [sk]
      simp only [add_mul,one_mul] at a b
      omega
    exact unique hu hv (Nat.eq_of_mul_eq_mul_left (by omega) ke) (uk.trans vk.symm)
  · intro z hz hy
    have zp : z∈pairs p := (mem_filter.mp hz).1
    have zk : gapK z=k := (mem_filter.mp hz).2.1
    have hm : H<gapM z := (mem_filter.mp hz).2.2
    rw [←zk]
    apply mem_filter.mpr
    have le := gap_lt zp
    rw [mul_comm] at le
    have kp : 0<gapK z := lt_of_lt_of_le (by decide : 0<2) (parameters zp).lower
    have lim : gapM z≤p/gapK z := (Nat.le_div_iff_mul_le kp).mpr le.le
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le lim),fun q hq => large_avoids zp hy (wh.trans_lt hm) wk hq⟩
  · intro u hu v hv e
    obtain ⟨hu,uk,_⟩ := mem_filter.mp hu
    obtain ⟨hv,vk,_⟩ := mem_filter.mp hv
    exact unique hu hv e (uk.trans vk.symm)

end A337121Sieve
