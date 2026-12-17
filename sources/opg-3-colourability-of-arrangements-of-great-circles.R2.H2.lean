import OMAReductions.R_opg_3_colourability_of_arrangements_of_great_circles_R2
/-!
The common sign cell of finitely many nonzero minors is open. Rational density
and a common positive dilation then give an integer representative.
The denominator lemma adapts @Deldor14's mo-314983.R2.H1 to dimension three.
-/
open scoped Matrix Topology
open Filter
namespace IntegerNormals

theorem clear_denoms {m} (A : Fin m → (Fin 3 → ℚ)) :
    ∃ (t : ℚ) (P : Fin m → (Fin 3 → ℤ)), 0<t ∧ ∀ i c, ((P i c : ℤ):ℚ)=t*A i c := by
  let den (u : Fin m × Fin 3) := (A u.1 u.2).den
  let D := ∏ u, den u
  have pos : 0<D := Finset.prod_pos (fun u _ => (A u.1 u.2).den_pos)
  have dvd (i c) : (A i c).den ∣ D := Finset.dvd_prod_of_mem den (Finset.mem_univ (i,c))
  choose k hk using dvd
  refine ⟨D,fun i c => (k i c : ℤ)*(A i c).num,by exact_mod_cast pos,?_⟩
  intro i c
  have nz : ((A i c).den:ℚ) ≠ 0 := by exact_mod_cast (A i c).den_nz
  have frac := (div_eq_iff nz).mp (A i c).num_div_den
  rw [hk i c]
  push_cast
  linear_combination (k i c:ℚ)*frac


lemma tcont {k : ℕ} (i j l : Fin k) :
    Continuous (fun v : Fin k → Fin 3 → ℝ => v l ⬝ᵥ (v i ⨯₃ v j)) := by
  simp [cross_apply, dotProduct, Fin.sum_univ_succ]
  fun_prop

end IntegerNormals
open IntegerNormals

theorem OMA.solution : OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2.H2 := by
  intro k v gen
  have pos : ∀ᶠ u in 𝓝 v, ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      0 < (v l ⬝ᵥ (v i ⨯₃ v j)) * (u l ⬝ᵥ (u i ⨯₃ u j)) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    rw [Filter.eventually_all]
    intro l
    by_cases h : i ≠ j ∧ i ≠ l ∧ j ≠ l
    · have hpos : ∀ᶠ u in 𝓝 v, 0 < (v l ⬝ᵥ (v i ⨯₃ v j)) * (u l ⬝ᵥ (u i ⨯₃ u j)) :=
        (isOpen_lt continuous_const (continuous_const.mul (tcont i j l))).mem_nhds
          (mul_self_pos.mpr (gen i j l h.1 h.2.1 h.2.2))
      exact hpos.mono (fun _ hu _ _ _ => hu)
    · exact Eventually.of_forall (fun _ hij hil hjl => (h ⟨hij,hil,hjl⟩).elim)
  have hQ : DenseRange (fun A : Fin k → Fin 3 → ℚ => fun i j => (A i j : ℝ)) :=
    DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => Rat.denseRange_cast))
  obtain ⟨U,hU,hOpen,hv⟩ := mem_nhds_iff.mp pos
  obtain ⟨A,hA⟩ := hQ.exists_mem_open hOpen ⟨v,hv⟩
  obtain ⟨t,z,ht,hz⟩ := clear_denoms A
  have hzR : ∀ i j, (z i j : ℝ) = (t : ℝ)*(A i j : ℝ) := by
    intro i j
    exact_mod_cast hz i j
  refine ⟨z,?_⟩
  intro i j l hij hil hjl
  let a := fun i j => (A i j : ℝ)
  have eq : ((z l ⬝ᵥ (z i ⨯₃ z j) : ℤ) : ℝ) = (t : ℝ)^3 * (a l ⬝ᵥ (a i ⨯₃ a j)) := by
    simp [cross_apply, dotProduct, Fin.sum_univ_succ, a, hzR]
    ring
  rw [eq,mul_left_comm]
  exact mul_pos (by positivity) (hU hA i j l hij hil hjl)
