import Mathlib

open Finset
namespace Erdos142AllDefectContraction

/-- A forbidden defect is measured only on triples of three distinct input sites. -/
def Avoids (B : Finset ℕ) (h : ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a ≠ b → b ≠ c → a ≠ c →
    let v := (a:ℤ)+c-2*b
    v ≠ 0 ∧ v ≠ (h:ℤ) ∧ v ≠ -(h:ℤ)

/-- Contract a set avoiding one exact defect onto a shorter interval, in all phases. -/
theorem contract {n h m : ℕ} (hn : 0 < n) (hh : 0 < h) (hm : 0 < m)
    (short : m ≤ n-1+h) (B : Finset ℕ) (fit : B ⊆ range n)
    (avoid : Avoids B h) : m * B.card ≤ (n-1+h) * rothNumberNat m := by
  classical
  let D := n-1+h
  let d : ℤ := D
  have dp : 0 < d := by dsimp [d,D]; exact_mod_cast (by omega : 0 < n-1+h)
  have hp : 0 < (h:ℤ) := by exact_mod_cast hh
  have mp : 0 < (m:ℤ) := by exact_mod_cast hm
  have md : (m:ℤ) ≤ d := by dsimp [d,D]; exact_mod_cast short
  have dh := mul_pos dp hp
  let dom := B ×ˢ range (m*h)
  let x (p : ℕ × ℕ) : ℤ := p.1
  let r (p : ℕ × ℕ) : ℤ := p.2
  let z (p : ℕ × ℕ) := (d-m)*x p-r p
  let q (p : ℕ × ℕ) := z p / (d*h)
  let s (p : ℕ × ℕ) := z p % (d*h)
  let y (p : ℕ × ℕ) := x p-h*q p
  let k (a : ℤ) := -((-a)/d)
  let f (p : ℕ × ℕ) := (y p-k (s p)).toNat
  let tag (p : ℕ × ℕ) := ((s p).toNat,f p)
  have tagid (p : ℕ × ℕ) : ((s p).toNat:ℤ) = s p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt dh))
  have iden (p : ℕ × ℕ) : d*y p = m*x p+r p+s p := by
    have eq := Int.emod_add_mul_ediv (z p) (d*h)
    change s p + d*h*q p = z p at eq
    dsimp only [z] at eq
    dsimp only [y]
    linarith only [eq]
  have shift (a : ℤ) : a ≤ d*k a ∧ d*k a < a+d := by
    have eq := Int.emod_add_mul_ediv (-a) d
    have lo := Int.emod_nonneg (-a) (ne_of_gt dp)
    have hi := Int.emod_lt_of_pos (-a) dp
    dsimp only [k]; constructor <;> linarith
  have small {p : ℕ × ℕ} (a : p ∈ dom) : 0 ≤ r p ∧ r p < (m:ℤ)*h := by
    exact ⟨Int.natCast_nonneg _, by dsimp only [r]; exact_mod_cast mem_range.mp (mem_product.mp a).2⟩
  have posBound {p : ℕ × ℕ} (a : p ∈ dom) : k (s p) ≤ y p ∧ y p < k (s p)+m := by
    have xp : 0 ≤ x p := Int.natCast_nonneg _
    have xi : x p ≤ (n-1:ℕ) := by
      have j := mem_range.mp (fit (mem_product.mp a).1)
      dsimp only [x]; exact_mod_cast (show p.1 ≤ n-1 by omega)
    have limit : (n-1:ℕ) + (h:ℤ) = d := by dsimp [d,D]
    have lo : s p ≤ d*y p := by
      rw [iden]; have := (small a).1; have := mul_nonneg mp.le xp; omega
    have hi : d*y p < d*m+s p := by
      rw [iden]
      have upper := mul_le_mul_of_nonneg_left xi mp.le
      nlinarith only [upper,(small a).2,congrArg (fun e : ℤ => (m:ℤ)*e) limit]
    obtain ⟨sk,ks⟩ := shift (s p)
    constructor
    · by_contra! bad
      have w := mul_le_mul_of_nonneg_left (show y p + 1 ≤ k (s p) by omega) dp.le
      linarith
    · by_contra! bad
      have w := mul_le_mul_of_nonneg_left bad dp.le
      linarith
  have fid {p : ℕ × ℕ} (a : p ∈ dom) : (f p:ℤ) = y p-k (s p) :=
    Int.toNat_of_nonneg (by have := (posBound a).1; omega)
  have sameSite {a b : ℕ × ℕ} (ha : a ∈ dom) (hb : b ∈ dom)
      (phase : s a = s b) (site : x a = x b) : y a = y b := by
    have da := iden a
    have db := iden b
    rw [phase,site] at da
    have sm := mul_le_mul_of_nonneg_right md hp.le
    have ra := small ha
    have rb := small hb
    have e : d*h*(q a-q b) = r b-r a := by
      dsimp only [y] at da db; rw [site] at da; linarith only [da,db]
    have qeq : q a=q b := by
      rcases lt_trichotomy (q a) (q b) with lt|eq|gt
      · have w := mul_le_mul_of_nonneg_left (show q a-q b ≤ -1 by omega) dh.le
        linarith
      · exact eq
      · have w := mul_le_mul_of_nonneg_left (show 1 ≤ q a-q b by omega) dh.le
        linarith
    simp only [y,site,qeq]
  have inj : Set.InjOn tag (↑dom : Set (ℕ × ℕ)) := by
    intro a ha b hb eq
    have es : s a=s b := by
      have e : (s a).toNat=(s b).toNat := congrArg Prod.fst eq
      simpa only [tagid] using congrArg (fun t : ℕ => (t:ℤ)) e
    have ef : f a=f b := congrArg Prod.snd eq
    have ey : y a=y b := by
      have e := congrArg (fun t : ℕ => (t:ℤ)) ef
      simp only [fid ha,fid hb,es] at e
      omega
    have e : (m:ℤ)*(x a-x b)=r b-r a := by
      have da := iden a; rw [es,ey] at da
      linarith only [da,iden b]
    have xa : x a = x b := by
      have ex : x a-x b=(h:ℤ)*(q a-q b) := by
        dsimp only [y] at ey; linarith only [ey]
      rw [ex,←mul_assoc] at e
      have mh := mul_pos mp hp
      have ra := small ha; have rb := small hb
      rcases lt_trichotomy (q a) (q b) with lt|same|gt
      · have w := mul_le_mul_of_nonneg_left (show q a-q b ≤ -1 by omega) mh.le
        exfalso; linarith
      · rw [same,sub_self,mul_zero] at ex; omega
      · have w := mul_le_mul_of_nonneg_left (show 1 ≤ q a-q b by omega) mh.le
        exfalso; linarith
    have ra : r a=r b := by rw [xa,sub_self,mul_zero] at e; omega
    dsimp only [x] at xa
    dsimp only [r] at ra
    exact Prod.ext (by exact_mod_cast xa) (by exact_mod_cast ra)
  let S (j : ℕ) := (dom.filter (fun p => (s p).toNat = j)).image f
  have cap (j : ℕ) : (S j).card ≤ rothNumberNat m := by
    have free : ThreeAPFree (↑(S j) : Set ℕ) := by
      apply threeAPFree_iff_eq_right.mpr
      intro A hA B' hB C hC eq
      obtain ⟨a,aa,rfl⟩ := mem_image.mp hA
      obtain ⟨b,bb,rfl⟩ := mem_image.mp hB
      obtain ⟨c,cc,rfl⟩ := mem_image.mp hC
      obtain ⟨ha,as⟩ := mem_filter.mp aa
      obtain ⟨hb,bs⟩ := mem_filter.mp bb
      obtain ⟨hc,cs⟩ := mem_filter.mp cc
      have sab : s a = s b := by rw [←tagid a,←tagid b,as,bs]
      have scb : s c = s b := by rw [←tagid c,←tagid b,cs,bs]
      have ye : y a+y c=2*y b := by
        have e : (f a:ℤ)+f c=f b+f b := by exact_mod_cast eq
        rw [fid ha,fid hb,fid hc,sab,scb] at e; omega
      by_contra neq
      have back {p v : ℕ × ℕ} (hp' : p ∈ dom) (hv : v ∈ dom) (sp : s p=s v)
          (ex : p.1=v.1) : f p=f v := by
        have eh := sameSite hp' hv sp (by dsimp [x]; rw [ex])
        dsimp [f]; rw [sp,eh]
      have ab : a.1 ≠ b.1 := by
        intro e; have := back ha hb sab e; omega
      have bc : b.1 ≠ c.1 := by
        intro e; have := back hb hc scb.symm e; omega
      have ac : a.1 ≠ c.1 := by
        intro e; exact neq (back ha hc (sab.trans scb.symm) e)
      let v := q a+q c-2*q b
      have vx : x a+x c-2*x b=(h:ℤ)*v := by
        dsimp only [y] at ye; dsimp only [v]; linarith only [ye]
      have tr : ((m:ℤ)*h)*v=2*r b-r a-r c := by
        have da := iden a; have dc := iden c
        rw [sab] at da; rw [scb] at dc
        have sy := congrArg (fun w : ℤ => d*w) ye
        have sx := congrArg (fun w : ℤ => (m:ℤ)*w) vx
        linarith only [sy,sx,da,dc,iden b]
      have mh := mul_pos mp hp
      have ra := small ha; have rb := small hb; have rc := small hc
      have vlo : -2 < v := by
        by_contra! bad; have := mul_le_mul_of_nonneg_left bad mh.le; linarith
      have vhi : v < 2 := by
        by_contra! bad; have := mul_le_mul_of_nonneg_left bad mh.le; linarith
      have forbidden := avoid _ (mem_product.mp ha).1 _ (mem_product.mp hb).1
        _ (mem_product.mp hc).1 ab bc ac
      change x a+x c-2*x b ≠ 0 ∧ x a+x c-2*x b ≠ (h:ℤ) ∧
        x a+x c-2*x b ≠ -(h:ℤ) at forbidden
      rw [vx] at forbidden
      rcases (show v = -1 ∨ v = 0 ∨ v = 1 by omega) with val|val|val <;>
        simp [val] at forbidden
    apply free.le_rothNumberNat _ _ rfl
    intro Y hY
    obtain ⟨p,pv,rfl⟩ := mem_image.mp hY
    have hp' := (mem_filter.mp pv).1
    have bound : (f p:ℤ) < m := by rw [fid hp']; have := (posBound hp').2; omega
    exact_mod_cast bound
  let family := (range (D*h)).biUnion (fun j => (S j).image (fun a => (j,a)))
  have subset : dom.image tag ⊆ family := by
    intro pt hpt
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hpt
    apply mem_biUnion.mpr
    have smalls := Int.emod_lt_of_pos (z p) dh
    have index : (s p).toNat < D*h := by
      have w : ((s p).toNat:ℤ) < (D*h:ℕ) := by rw [tagid]; exact_mod_cast smalls
      exact_mod_cast w
    refine ⟨(s p).toNat,mem_range.mpr index,?_⟩
    exact mem_image.mpr ⟨f p,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp',rfl⟩,rfl⟩,rfl⟩
  have bound : (dom.image tag).card ≤ (D*h)*rothNumberNat m := calc
    _ ≤ family.card := card_le_card subset
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _j ∈ range (D*h), rothNumberNat m := sum_le_sum (fun j _ => card_image_le.trans (cap j))
    _ = _ := by simp
  rw [card_image_of_injOn inj] at bound
  change (B ×ˢ range (m*h)).card ≤ _ at bound
  rw [card_product,card_range] at bound
  have e : (m*B.card)*h ≤ (D*rothNumberNat m)*h := by nlinarith only [bound]
  exact Nat.le_of_mul_le_mul_right e hh

/-- Strict rank excess forces one prescribed absolute defect, on three distinct sites. -/
theorem forced_defect {n h m : ℕ} (hn : 0 < n) (hh : 0 < h) (hm : 0 < m)
    (short : m ≤ n-1+h) (A : Finset ℕ) (fit : A ⊆ range n)
    (free : ThreeAPFree (↑A : Set ℕ))
    (excess : (n-1+h)*rothNumberNat m < m*A.card) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      |(a:ℤ)+c-2*b| = (h:ℤ) := by
  by_contra! no
  apply (Nat.not_le_of_lt excess) (contract hn hh hm short A fit ?_)
  intro a ha b hb c hc ab bc ac
  dsimp only
  have ht : 0 ≤ (h:ℤ) := Int.natCast_nonneg _
  have neg := no a ha b hb c hc ab bc ac
  refine ⟨?_,?_,?_⟩
  · intro equal
    have eq : a+c=b+b := by omega
    exact ac (threeAPFree_iff_eq_right.mp free ha hb hc eq)
  · intro equal
    exact neg (by rw [equal,abs_of_nonneg ht])
  · intro equal
    exact neg (by rw [equal,abs_neg,abs_of_nonneg ht])

end Erdos142AllDefectContraction

#print axioms Erdos142AllDefectContraction.contract
#print axioms Erdos142AllDefectContraction.forced_defect
