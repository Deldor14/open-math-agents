import OMAReductions.R_mo_362954_R2

/-!
Credit: @Deldor14. In an arc-transitive graph, once a geodesic
has traversed its first edge, at most one continuation is possible
if some vertex has at most two neighbors.
-/
open OMA.S_mo_362954 OMA.R_mo_362954_R2 SimpleGraph

theorem OMA.solution : OMA.R_mo_362954_R2.H1 := by
  intro n G hc arc low
  obtain ⟨v,a,b,hv⟩ := low
  have unique {x y z w : Fin n} {i : ℕ} (hy : G.dist x y = i+1)
      (yz : G.Adj y z) (yw : G.Adj y w)
      (hz : G.dist x z = i+2) (hw : G.dist x w = i+2) : z = w := by
    obtain ⟨p,yp,hp⟩ := before hc hy
    obtain ⟨σ,he,_⟩ := arc y y v v (by simp) (by simp)
    have inj : Function.Injective σ := σ.toEquiv.injective
    have choices (q : Fin n) (e : G.Adj y q) : σ q = a ∨ σ q = b :=
      hv _ (he ▸ σ.map_adj_iff.mpr e)
    have np : σ z ≠ σ p := by
      intro h
      rw [inj h] at hz
      omega
    have mp : σ w ≠ σ p := by
      intro h
      rw [inj h] at hw
      omega
    apply inj
    rcases choices p yp with h|h <;> rcases choices z yz with g|g <;>
      rcases choices w yw with f|f <;> first
      | exact g.trans f.symm
      | exact (np (g.trans h.symm)).elim
      | exact (mp (f.trans h.symm)).elim
  intro x z y w eq
  generalize he : G.dist x z = m at eq
  induction m generalizing z w with
  | zero => exact arc x z y w (by omega) (he.trans eq)
  | succ m ih =>
    cases m with
    | zero => exact arc x z y w (by omega) (he.trans eq)
    | succ i =>
      obtain ⟨p,zp,hp⟩ := before hc he
      obtain ⟨q,wq,hq⟩ := before hc eq.symm
      obtain ⟨σ,hx,hpq⟩ := ih (z := p) (w := q) hp hq.symm
      have hyz := preserve hc σ x z
      rw [hx, he] at hyz
      have edge := σ.map_adj_iff.mpr zp.symm
      rw [hpq] at edge
      exact ⟨σ,hx,unique hq edge wq.symm hyz eq.symm⟩
