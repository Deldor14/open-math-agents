import Stack
namespace FixedPoly
open OMA.S_arxiv_2211_14909

def top (s : Shape) := s.filter (fun a => a.2=height s)
def tipX (s : Shape) : ℤ := if h : (top s).Nonempty then (top s).sup' h Prod.fst else 0
def tip (s : Shape) : Cell := (tipX s,height s)

theorem top_nonempty {s : Shape} (hs : s.Nonempty) : (top s).Nonempty := by
  obtain ⟨p,hp,e⟩ := s.exists_mem_eq_sup' hs Prod.snd
  exact ⟨p,Finset.mem_filter.mpr ⟨hp,by rw [height,dif_pos hs,e]⟩⟩
theorem tip_mem {s : Shape} (hs : s.Nonempty) : tip s ∈ s := by
  obtain ⟨p,hp,e⟩ := (top s).exists_mem_eq_sup' (top_nonempty hs) Prod.fst
  obtain ⟨ps,py⟩ := Finset.mem_filter.mp hp
  have eq : tip s=p := by
    apply Prod.ext
    · exact (dif_pos (top_nonempty hs)).trans e
    · exact py.symm
  exact eq ▸ ps

theorem le_tip_at_top {s : Shape} {p : Cell} (hp : p∈s) (hy : p.2=height s) :
    p.1 ≤ tipX s := by
  rw [tipX,dif_pos (top_nonempty ⟨p,hp⟩)]
  exact Finset.le_sup' _ (Finset.mem_filter.mpr ⟨hp,hy⟩)

def fresh (s : Shape) (up : Bool) : Cell :=
  if up then (tipX s,height s+1) else (tipX s+1,height s)
def extend (s : Shape) (up : Bool) := insert (fresh s up) s

private theorem dominant {s : Shape} (b : Bool) {p : Cell} (h : p∈s) :
    p.2 < (fresh s b).2 ∨ p.2 = (fresh s b).2 ∧ p.1 < (fresh s b).1 := by
  have le := le_height h
  cases b
  · simp only [fresh,Bool.false_eq_true,if_false]
    rcases lt_or_eq_of_le le with lt|eq
    · exact Or.inl lt
    · exact Or.inr ⟨eq,by have := le_tip_at_top h eq; omega⟩
  · exact Or.inl (by change _ < height s+1; omega)

theorem new_cell {s : Shape} (b : Bool) : fresh s b ∉ s := by
  intro h
  have := dominant b h
  omega

theorem tip_extend (s : Shape) (b : Bool) : tip (extend s b) = fresh s b := by
  let z := fresh s b
  let t := extend s b
  have zt : z ∈ t := Finset.mem_insert_self _ _
  have topmem : tip t ∈ t := tip_mem ⟨z,zt⟩
  rcases Finset.mem_insert.mp topmem with yes|old
  · exact yes
  · have dom := dominant b old
    have le := le_height zt
    change z.2 ≤ (tip t).2 at le
    rcases dom with bad|⟨eq,lt⟩
    · exact False.elim ((not_lt_of_ge le) bad)
    · have lx := le_tip_at_top zt eq.symm
      exact False.elim ((not_lt_of_ge lx) lt)

theorem extend_poly {s : Shape} (hs : IsPoly s) (b : Bool) : IsPoly (extend s b) := by
  have mem := tip_mem (show s.Nonempty from ⟨0,hs.1⟩)
  have old := hs.2.1 (tip s) mem
  refine poly_insert hs ?_ mem ?_
  · cases b <;> simp only [good,fresh,tip,Bool.false_eq_true,if_false,if_true] at old ⊢ <;> omega
  · apply mem_neighbors.mp
    cases b <;> simp [neighbors,fresh,tip]

theorem extend_inj (p q : Shape × Bool) (eq : extend p.1 p.2=extend q.1 q.2) : p=q := by
  rcases p with ⟨s,a⟩
  rcases q with ⟨t,b⟩
  change extend s a=extend t b at eq
  have z := congrArg tip eq
  rw [tip_extend,tip_extend] at z
  have erase (u : Shape) (c : Bool) : (extend u c).erase (fresh u c)=u := by simp [extend,new_cell]
  have same : s=t := by calc
    s = (extend s a).erase (fresh s a) := (erase ..).symm
    _ = (extend t b).erase (fresh t b) := by rw [eq,z]
    _ = t := erase ..
  subst t
  cases a <;> cases b <;> simp_all [fresh]

def residual (n : ℕ) := layer (n+1) \ ((layer n) ×ˢ (Finset.univ : Finset Bool)).image
  (fun p => extend p.1 p.2)

theorem residual_count (n : ℕ) :
    (P (n+2) : ℤ) - 2*P (n+1) = ((residual n).card : ℤ) := by
  let domain := (layer n) ×ˢ (Finset.univ : Finset Bool)
  let f := fun p : Shape × Bool => extend p.1 p.2
  have subset : domain.image f ⊆ layer (n+1) := by
    intro t ht
    obtain ⟨⟨s,b⟩,hp,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨cs,ps⟩ := (mem_layer ..).mp (Finset.mem_product.mp hp).1
    exact (mem_layer ..).mpr ⟨by change (insert (fresh s b) s).card=_; rw [Finset.card_insert_of_notMem (new_cell _),cs],extend_poly ps _⟩
  have H := Finset.card_sdiff_add_card_eq_card subset
  have inj : Function.Injective f := fun p q h => extend_inj p q h
  rw [Finset.card_image_of_injective _ inj] at H
  change (residual n).card+domain.card = (layer (n+1)).card at H
  simp only [domain,Finset.card_product,Finset.card_univ,Fintype.card_bool] at H
  rw [number (n+1),number n]
  omega
end FixedPoly
