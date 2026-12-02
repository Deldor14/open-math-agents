import DefectControl

namespace LinearDefectControl

/-- Autocorrelation at a fixed lag inside a cluster; the two mixed directions
are both included by the bilinear sum. -/
def corr (kernel : Int → Int → Int) (a b : List Int) : Int :=
  (a.map fun x => (b.map (kernel x)).sum).sum

private theorem right_append (f : Int → Int → Int) (a b c : List Int) :
    corr f a (b++c) = corr f a b + corr f a c := by
  induction a with
  | nil => simp [corr]
  | cons x xs ih =>
    simp only [corr, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at *
    omega

private theorem left_append (f : Int → Int → Int) (a b c : List Int) :
    corr f (a++b) c = corr f a c + corr f b c := by simp [corr]

theorem cancellation (f : Int → Int → Int) (t : List Int) :
    (corr f ([0]++t) ([0]++t) + 4*corr f t t) % 5 =
    (f 0 0 + corr f [0] t + corr f t [0]) % 5 := by
  rw [left_append, right_append, right_append]
  have z : corr f [0] [0] = f 0 0 := by simp [corr]
  rw [z]
  omega

#print axioms cancellation
end LinearDefectControl
