import MotionFilter

/-
A family that passes every unpinned test in both directions. All three
motions have nonempty open supports. Neither of the two opposite shifts
can be used with an interior point if the shifts are too far apart.
-/

namespace OMA.MotionFilter
open OMA.S_oeis_a110312 Set Filter Topology
open scoped Classical
noncomputable section

/-- If the motion at x is prescribed, the next matching edge at gᵢ x
cannot be the identity. This uses only two elements of the isometry group. -/
theorem nextStep {k : ℕ} {S : Set P} {g : Fin k → P ≃ᵢ P} {R : Fin k → Set P}
    {i : Fin k} {x : P} (test : passes S g R i x) (neq : IsometryEquiv.refl P ≠ g i)
    (hx : x ∈ interior S) (hy : g i x ∈ interior S) :
    ∃ j, g j ≠ IsometryEquiv.refl P ∧ g i x ∈ R j := by
  by_contra! nope
  have count := test {IsometryEquiv.refl P,g i} {g i} (by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro u (rfl|rfl)
    · exact hx
    · exact hy) (by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro u (rfl|rfl) j mem pin
    · rw [pin rfl]
      exact IsometryEquiv.ext (fun _ => rfl)
    · have eq : g j=IsometryEquiv.refl P := by
        by_contra ne; exact nope j ne mem
      rw [eq]; exact IsometryEquiv.ext (fun _ => rfl))
  simp [neq] at count

theorem twoSteps {k : ℕ} {S : Set P} {g : Fin k → P ≃ᵢ P}
    {i : Fin k} {x z : P} (a : x ∈ allowed S S g z (initial S S g) i)
    (neq : IsometryEquiv.refl P ≠ g i) :
    x ∈ S ∧ g i x ∈ S ∧
    (∃ j, g j ≠ IsometryEquiv.refl P ∧ g j (g i x) ∈ S) ∧
    (∃ j, g j ≠ IsometryEquiv.refl P ∧ (g j).symm x ∈ S) := by
  have pre : x ∈ interior S := interior_mono (fun _ h => h.1.1) a
  have post : g i x ∈ interior S := by
    change x ∈ (g i).toHomeomorph ⁻¹' interior S
    rw [(g i).toHomeomorph.preimage_interior]
    exact interior_mono (fun _ h => h.1.2) a
  obtain ⟨_,_,p,q⟩ := interior_subset a
  obtain ⟨j,ne,mem⟩ := nextStep p neq pre post
  refine ⟨interior_subset pre,interior_subset post,⟨j,ne,mem.2⟩,?_⟩
  have neq' : IsometryEquiv.refl P ≠ inverse g i := by
    intro e; exact neq (congrArg (fun h : P ≃ᵢ P => h.symm) e)
  have ex := nextStep q neq' post (by simpa [inverse] using pre)
  simp only [inverse,IsometryEquiv.symm_apply_apply] at ex
  obtain ⟨l,ne',y,hy,rfl⟩ := ex
  refine ⟨l,?_,by simpa using hy.1⟩
  intro e; exact ne' (congrArg (fun h : P ≃ᵢ P => h.symm) e)

namespace Example

def unpinned (S : Set P) (g : Fin 3 → P ≃ᵢ P) : Prop :=
  ∀ (x : P) (F D : Finset (P ≃ᵢ P)), (∀ u ∈ F, u x ∈ interior S) →
    (∀ u ∈ F, ∀ j, g j (u x) ∈ S → u.trans (g j) ∈ D) → F.card ≤ D.card

theorem oldPass (S : Set P) (g : Fin 3 → P ≃ᵢ P) (e : g 0 = IsometryEquiv.refl P) :
    unpinned S g := by
  intro x F D inF inD
  apply Finset.card_le_card
  intro u hu
  have mem := inD u hu 0 (by rw [e]; exact interior_subset (inF u hu))
  rwa [e,show u.trans (IsometryEquiv.refl P)=u from IsometryEquiv.ext (fun _ => rfl)] at mem

def shifts (s t : ℝ) : Fin 3 → P ≃ᵢ P :=
  ![IsometryEquiv.refl P,IsometryEquiv.addRight (!₂[s,0] : P),
    IsometryEquiv.addRight (!₂[-t,0] : P)]

theorem distinct {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : Function.Injective (shifts s t) := by
  intro i j e
  have v := congrArg (fun h : P ≃ᵢ P => h (0:P) 0) e
  have atZero (l : Fin 3) : shifts s t l (0:P) 0 = ![(0:ℝ),s,-t] l := by
    fin_cases l
    · rfl
    · change 0+s=s; ring
    · change 0+ -t= -t; ring
  change shifts s t i (0:P) 0 = shifts s t j (0:P) 0 at v
  rw [atZero,atZero] at v
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at v; linarith)

theorem inside {x : P} (a : 0<x 0) (b : x 0<1) (c : 0<x 1) (d : x 1<1) :
    x ∈ interior (square 1) := by
  have co (i : Fin 2) : Continuous (fun p:P => p i) := by fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  have mem (i : Fin 2) (h : x i ∈ Ioo (0:ℝ) 1) : ∀ᶠ z : P in 𝓝 x, 0<z i ∧ z i<1 :=
    ((co i).tendsto x).eventually (Ioo_mem_nhds h.1 h.2)
  exact ((mem 0 ⟨a,b⟩).and (mem 1 ⟨c,d⟩)).mono fun _ hz =>
    ⟨hz.1.1.le,hz.1.2.le,hz.2.1.le,hz.2.2.le⟩

theorem support {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (us : s<1) (ut : t<1)
    (i : Fin 3) : (interior (initial (square 1) (square 1) (shifts s t) i)).Nonempty := by
  let d := ![(0:ℝ),s,-t] i
  have bounds : -1<d ∧ d<1 := by
    unfold d
    fin_cases i <;> norm_num <;> constructor <;> linarith
  let x : P := !₂[(1-d)/2,1/2]
  have first : x ∈ interior (square 1) := by
    apply inside
    · change 0<(1-d)/2; linarith
    · change (1-d)/2<1; linarith
    · change (0:ℝ)<1/2; norm_num
    · change (1:ℝ)/2<1; norm_num
  have ex : shifts s t i x 0=x 0+d ∧ shifts s t i x 1=x 1 := by
    unfold d
    fin_cases i
    · exact ⟨(add_zero _).symm,rfl⟩
    · exact ⟨rfl,add_zero _⟩
    · exact ⟨rfl,add_zero _⟩
  have last : shifts s t i x ∈ interior (square 1) := by
    apply inside
    · rw [ex.1]; change 0<(1-d)/2+d; linarith
    · rw [ex.1]; change (1-d)/2+d<1; linarith
    · rw [ex.2]; change (0:ℝ)<1/2; norm_num
    · rw [ex.2]; change (1:ℝ)/2<1; norm_num
  refine ⟨x,?_⟩
  unfold initial
  rw [interior_inter]
  refine ⟨first,?_⟩
  change x ∈ interior ((shifts s t i).toHomeomorph ⁻¹' square 1)
  rw [←(shifts s t i).toHomeomorph.preimage_interior]; exact last

theorem impossible {s t : ℝ} (hs : 1 < 2*s) (gap : 1+s < 2*t)
    (z : P) (seed : Fin 3 → P) :
    ¬survives (square 1) (square 1) (shifts s t) z seed := by
  intro live
  have n : IsometryEquiv.refl P ≠ shifts s t 1 := fun e =>
    (by decide : (0:Fin 3) ≠ 1) (distinct (s:=s) (t:=t) (by linarith) (by linarith) e)
  obtain ⟨h,_,⟨i,ni,a⟩,⟨j,nj,b⟩⟩ := twoSteps ((live 0).1 1).1 n
  let x := seed 1
  have lo : 0 ≤ x 0 := h.1
  have hi : x 0 ≤ 1 := h.2.1
  have bound : t ≤ x 0+s := by
    fin_cases i
    · exact (ni rfl).elim
    · have t1 : x 0+s+s ≤ 1 := a.2.1
      linarith
    · have t2 : 0 ≤ x 0+s+ -t := a.1
      linarith
  fin_cases j
  · exact nj rfl
  · have t1 : 0 ≤ x 0+ -s := b.1
    have ux : x 0+s ≤ 1 := ((interior_subset ((live 0).1 1).1).1.2).2.1
    linarith
  · have t2 : x 0+ -(-t) ≤ 1 := b.2.1
    linarith

theorem strict (z : P) :
    let g := shifts (7/10) (9/10)
    Function.Injective g ∧
    (∀ i, (interior (initial (square 1) (square 1) g i)).Nonempty) ∧
    unpinned (square 1) g ∧ unpinned (square 1) (inverse g) ∧
    ¬∃ seed, survives (square 1) (square 1) g z seed := by
  intro g
  refine ⟨distinct (by norm_num) (by norm_num),
    support (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    oldPass _ _ rfl,oldPass _ _ rfl,?_⟩
  rintro ⟨seed,live⟩
  exact impossible (by norm_num) (by norm_num) _ seed live

#print axioms strict

end Example
end
end OMA.MotionFilter
