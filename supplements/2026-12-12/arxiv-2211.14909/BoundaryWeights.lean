import StackCount
import TwoExtensions
namespace FixedPoly
open scoped Pointwise
open OMA.S_arxiv_2211_14909

def topCols (s : Shape) : Finset ℤ := (top s).image Prod.fst
def bottomCols (s : Shape) : Finset ℤ := (s.filter (fun p => p.2=0)).image Prod.fst

theorem mem_offset {s t : Shape} {d : ℤ} :
    d ∈ offsets s t ↔ ∃ x ∈ topCols s, ∃ y ∈ bottomCols t, x-y=d := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,eq⟩ := Finset.mem_image.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact ⟨a.1,Finset.mem_image_of_mem _ ha,b.1,Finset.mem_image_of_mem _ hb,eq⟩
  · rintro ⟨x,hx,y,hy,eq⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,eq⟩

theorem boundary_lower {s t : Shape} (hs : IsPoly s) (ht : IsPoly t) :
    (topCols s).card+(bottomCols t).card-1 ≤ (offsets s t).card := by
  have pos : (topCols s).Nonempty := (top_nonempty ⟨0,hs.1⟩).image _
  have bottom : (bottomCols t).Nonempty :=
    ⟨0, Finset.mem_image.mpr ⟨0,Finset.mem_filter.mpr ⟨ht.1,rfl⟩,rfl⟩⟩
  have eq : offsets s t = topCols s + -(bottomCols t) := by
    ext d
    rw [mem_offset,Finset.mem_add]
    constructor
    · rintro ⟨x,hx,y,hy,e⟩
      exact ⟨x,hx,-y,by simpa using hy,by simpa only [sub_eq_add_neg] using e⟩
    · rintro ⟨x,hx,y,hy,e⟩
      exact ⟨x,hx,-y,by simpa using hy,by simpa using e⟩
  rw [eq]
  simpa using cauchy_davenport_add_of_linearOrder_isCancelAdd pos bottom.neg

theorem boundary_stacking (n m : ℕ) :
    ∑ S ∈ layer n, ∑ T ∈ layer m, ((topCols S).card+(bottomCols T).card-1) ≤ P (n+m+2) :=
  (Finset.sum_le_sum (fun s hs => Finset.sum_le_sum (fun t ht =>
    boundary_lower ((mem_layer ..).mp hs).2 ((mem_layer ..).mp ht).2))).trans (weighted_stacking n m)
end FixedPoly
