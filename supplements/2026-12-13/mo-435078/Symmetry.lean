import Mirror
open OMA.S_mo_435078
open scoped RealInnerProductSpace
noncomputable section
namespace Caps

def X := point 2 0 0
def Y := point 0 2 0
def Z := point (-p) (-1) (p-1)

lemma flipSign {s : ℝ} (h : s=1 ∨ s= -1) : -s=1 ∨ -s= -1 := by
  rcases h with rfl|rfl <;> norm_num

lemma stableX : stable X := by
  rintro v ⟨s,t,hs,ht,e⟩
  change v = point 0 s (t*p) ∨ v = point (t*p) 0 s ∨ v = point s (t*p) 0 at e
  unfold vertices
  change _ ∈ {v | ∃ s t : ℝ, (s=1 ∨ s= -1) ∧ (t=1 ∨ t= -1) ∧
    (v = point 0 s (t*p) ∨ v = point (t*p) 0 s ∨ v = point s (t*p) 0)}
  rcases e with rfl|rfl|rfl
  · refine ⟨s,t,hs,ht,Or.inl ?_⟩
    apply coord <;> simp [mir,X,point_dot]
  · refine ⟨s,-t,hs,flipSign ht,Or.inr (Or.inl ?_)⟩
    apply coord <;> simp [mir,X,point_dot]; ring
  · refine ⟨-s,t,flipSign hs,ht,Or.inr (Or.inr ?_)⟩
    apply coord <;> simp [mir,X,point_dot]; ring

lemma stableY : stable Y := by
  rintro v ⟨s,t,hs,ht,e⟩
  change v = point 0 s (t*p) ∨ v = point (t*p) 0 s ∨ v = point s (t*p) 0 at e
  change _ ∈ {v | ∃ s t : ℝ, (s=1 ∨ s= -1) ∧ (t=1 ∨ t= -1) ∧
    (v = point 0 s (t*p) ∨ v = point (t*p) 0 s ∨ v = point s (t*p) 0)}
  rcases e with rfl|rfl|rfl
  · refine ⟨-s,t,flipSign hs,ht,Or.inl ?_⟩
    apply coord <;> simp [mir,Y,point_dot]; ring
  · refine ⟨s,t,hs,ht,Or.inr (Or.inl ?_)⟩
    apply coord <;> simp [mir,Y,point_dot]
  · refine ⟨s,-t,hs,flipSign ht,Or.inr (Or.inr ?_)⟩
    apply coord <;> simp [mir,Y,point_dot]; ring

set_option maxHeartbeats 2400000 in
lemma stableZ : stable Z := by
  have cube : p^3 = 2*p+1 := by linear_combination (p+1)*golden
  rintro v ⟨s,t,hs,ht,e⟩
  change v = point 0 s (t*p) ∨ v = point (t*p) 0 s ∨ v = point s (t*p) 0 at e
  change _ ∈ {v | ∃ s t : ℝ, (s=1 ∨ s= -1) ∧ (t=1 ∨ t= -1) ∧
    (v = point 0 s (t*p) ∨ v = point (t*p) 0 s ∨ v = point s (t*p) 0)}
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> rcases e with rfl|rfl|rfl
  · refine ⟨1,1,by norm_num,by norm_num,Or.inl ?_⟩
    apply coord <;> simp only [mir,Z,point_dot,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,zero,one,two] <;> ring_nf <;> (try simp only [cube,golden]) <;> ring
  · refine ⟨-1,1,by norm_num,by norm_num,Or.inl ?_⟩
    apply coord <;> simp only [mir,Z,point_dot,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,zero,one,two] <;> ring_nf <;> (try simp only [cube,golden]) <;> ring
  · refine ⟨1,-1,by norm_num,by norm_num,Or.inr (Or.inl ?_)⟩
    apply coord <;> simp only [mir,Z,point_dot,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,zero,one,two] <;> ring_nf <;> (try simp only [golden]) <;> ring
  · refine ⟨-1,-1,by norm_num,by norm_num,Or.inr (Or.inl ?_)⟩
    apply coord <;> simp only [mir,Z,point_dot,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,zero,one,two] <;> ring_nf <;> (try simp only [cube,golden]) <;> ring
  · refine ⟨1,1,by norm_num,by norm_num,Or.inr (Or.inr ?_)⟩
    apply coord <;> simp only [mir,Z,point_dot,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,zero,one,two] <;> ring_nf <;> (try simp only [cube,golden]) <;> ring
  · refine ⟨1,-1,by norm_num,by norm_num,Or.inr (Or.inr ?_)⟩
    apply coord <;> simp only [mir,Z,point_dot,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,zero,one,two] <;> ring_nf
  · refine ⟨1,1,by norm_num,by norm_num,Or.inr (Or.inl ?_)⟩
    apply coord <;> simp only [mir,Z,point_dot,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,zero,one,two] <;> ring_nf <;> (try simp only [cube,golden]) <;> ring
  · refine ⟨-1,-1,by norm_num,by norm_num,Or.inr (Or.inr ?_)⟩
    apply coord <;> simp only [mir,Z,point_dot,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,zero,one,two] <;> ring_nf <;> (try simp only [cube,golden]) <;> ring
  · refine ⟨-1,1,by norm_num,by norm_num,Or.inr (Or.inr ?_)⟩
    apply coord <;> simp only [mir,Z,point_dot,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,zero,one,two] <;> ring_nf
  · refine ⟨-1,-1,by norm_num,by norm_num,Or.inl ?_⟩
    apply coord <;> simp only [mir,Z,point_dot,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,zero,one,two] <;> ring_nf <;> (try simp only [cube,golden]) <;> ring
  · refine ⟨1,-1,by norm_num,by norm_num,Or.inl ?_⟩
    apply coord <;> simp only [mir,Z,point_dot,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,zero,one,two] <;> ring_nf <;> (try simp only [cube,golden]) <;> ring
  · refine ⟨-1,1,by norm_num,by norm_num,Or.inr (Or.inl ?_)⟩
    apply coord <;> simp only [mir,Z,point_dot,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,zero,one,two] <;> ring_nf <;> (try simp only [golden]) <;> ring
end Caps
