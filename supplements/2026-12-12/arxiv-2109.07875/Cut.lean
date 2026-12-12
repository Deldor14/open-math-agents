import Seam
namespace GridSeam
open SimpleGraph
def hit {m n} (E : Set (Sym2 (V m n))) (q : Fin (n+3)) : Prop :=
  ∃ x y : V m n, s(x,y) ∈ E ∧ x.2=q ∧ y.2=q+1
private theorem same_side {α : Type} {G : SimpleGraph α} {x y : α} (w : G.Walk x y)
    (side : α → Prop) (h : ∀ a b, s(a,b) ∈ w.edgeSet → (side a ↔ side b)) :
    ∀ z ∈ w.support, side x ↔ side z := by
  induction w with
  | nil => simp
  | @cons a b c adj p ih =>
    have ab := h a b (by simp)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · rfl
    · exact ab.trans (ih (fun u v hv => h u v (by simp [hv])) z hz)
private theorem next_val {n} (q : Fin (n+3)) (hq : q.val+1<n+3) :
    (q+1).val=q.val+1 := by rw [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt hq]
theorem hit_iff {m n} {v : V m n} (w : (R m n).Walk v v) (hw : w.IsHamiltonianCycle)
    (q : Fin (n+3)) : hit w.edgeSet q ↔ q.val+1<n+3 := by
  constructor
  · rintro ⟨a,b,he,ha,hb⟩
    by_contra! h
    have top : q.val+1=n+3 := by omega
    have zero : (q+1).val=0 := by rw [Fin.val_add,Fin.val_one,top,Nat.mod_self]
    have adj := boxProd_adj.mp (w.adj_of_mem_edges he)
    rcases adj with ⟨_,eq⟩|⟨adj,_⟩
    · rw [ha,hb] at eq
      have := congrArg Fin.val eq
      omega
    · have h' := pathGraph_adj.mp adj
      rw [ha,hb,zero] at h'; omega
  · intro hq
    have hnext := next_val q hq
    by_contra no
    let side (a : V m n) := a.2.val ≤ q.val
    have go (a b : V m n) (he : s(a,b) ∈ w.edgeSet) : side a ↔ side b := by
      have adj := boxProd_adj.mp (w.adj_of_mem_edges he)
      rcases adj with ⟨_,eq⟩|⟨adj,_⟩
      · simp only [side,eq]
      have h := pathGraph_adj.mp adj
      constructor <;> intro ha <;> by_contra hb
      · exact no ⟨a,b,he,Fin.ext (by unfold side at *; omega),Fin.ext (by unfold side at *; omega)⟩
      · exact no ⟨b,a,by rwa [Sym2.eq_swap],Fin.ext (by unfold side at *; omega),Fin.ext (by unfold side at *; omega)⟩
    have allside := same_side w side go
    let lo : V m n := (0,q)
    let hi : V m n := (0,q+1)
    have h₀ : side lo := le_rfl
    have h₁ := (allside hi (hw.mem_support hi)).mp ((allside lo (hw.mem_support lo)).mpr h₀)
    change (q+1).val ≤ q.val at h₁
    omega
def spun {m n} (k : Fin (n+3)) (E : Set (Sym2 (V m n))) := Sym2.map (rot k) '' E
theorem hit_spun {m n} (E : Set (Sym2 (V m n))) (q k : Fin (n+3)) :
    hit (spun k E) (q+k) ↔ hit E q := by
  constructor
  · rintro ⟨a,b,⟨e,he,eq⟩,ha,hb⟩
    induction e using Sym2.ind with
    | h u v =>
      rcases (Sym2.mk_eq_mk_iff (p:=(rot k u,rot k v)) (q:=(a,b))).mp eq with eq|eq
      · have au := congrArg Prod.fst eq
        have bv := congrArg Prod.snd eq
        change rot k u = a at au
        change rot k v = b at bv
        subst a; subst b
        exact ⟨u,v,he,add_right_cancel ha,add_right_cancel (by simpa only [rot_apply,add_right_comm q k 1] using hb : v.2+k=(q+1)+k)⟩
      · have av := congrArg Prod.snd eq
        have bu := congrArg Prod.fst eq
        change rot k v = a at av
        change rot k u = b at bu
        subst a; subst b
        exact ⟨v,u,by rwa [Sym2.eq_swap],add_right_cancel ha,add_right_cancel (by simpa only [rot_apply,add_right_comm q k 1] using hb : u.2+k=(q+1)+k)⟩
  · rintro ⟨u,v,he,hu,hv⟩
    refine ⟨rot k u,rot k v,⟨s(u,v),he,rfl⟩,?_,?_⟩
    · change u.2+k=q+k; rw [hu]
    · change v.2+k=q+k+1; rw [hv,add_right_comm]
end GridSeam
