import VoltTables
namespace VoltSeven
open TwoPages OMA.S_arxiv_1804_10336
def edge_compatibleAt (t : T) : Prop := valid t = true → ∀ e,
    agrees (sendV t (edge t e).1, sendV t (edge t e).2)
      (edge (repT (base t)) (sendE t e))
instance (t : T) : Decidable (edge_compatibleAt t) := by unfold edge_compatibleAt; infer_instance
set_option maxRecDepth 8192 in
private theorem block0 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (0+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block1 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (64+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block2 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (128+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block3 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (192+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block4 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (256+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block5 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (320+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block6 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (384+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block7 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (448+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block8 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (512+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block9 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (576+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block10 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (640+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block11 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (704+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block12 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (768+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block13 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (832+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block14 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (896+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block15 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (960+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block16 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (1024+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block17 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (1088+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block18 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (1152+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block19 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (1216+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block20 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (1280+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block21 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (1344+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block22 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (1408+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block23 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (1472+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block24 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (1536+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block25 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (1600+i.val)) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block26 : ∀ i : Fin 64, edge_compatibleAt (Fin.ofNat 1715 (1664+i.val)) := by decide +kernel
theorem edge_compatible (t : T) : edge_compatibleAt t := by
  let q : Fin 27 := ⟨t.val/64, by have := t.isLt; omega⟩
  let i : Fin 64 := ⟨t.val%64, Nat.mod_lt _ (by decide)⟩
  have he : Fin.ofNat 1715 (64*q.val+i.val) = t := by
    apply Fin.ext
    change (64*(t.val/64)+t.val%64)%1715=t.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt t.isLt]
  rw [← he]
  suffices hh : ∀ j : Fin 27, edge_compatibleAt (Fin.ofNat 1715 (64*j.val+i.val)) by exact hh q
  intro j
  fin_cases j
  · exact block0 i
  · exact block1 i
  · exact block2 i
  · exact block3 i
  · exact block4 i
  · exact block5 i
  · exact block6 i
  · exact block7 i
  · exact block8 i
  · exact block9 i
  · exact block10 i
  · exact block11 i
  · exact block12 i
  · exact block13 i
  · exact block14 i
  · exact block15 i
  · exact block16 i
  · exact block17 i
  · exact block18 i
  · exact block19 i
  · exact block20 i
  · exact block21 i
  · exact block22 i
  · exact block23 i
  · exact block24 i
  · exact block25 i
  · exact block26 i
end VoltSeven
