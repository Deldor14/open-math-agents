import Reverse
import Approx
import Targets
import Guard

theorem SignedCircles.exact_reduction :
    (type_of% @OMA.S_opg_3_colourability_of_arrangements_of_great_circles.main) ↔ OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2.H3 :=
  ⟨SignedCircles.reverse_colouring, OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2.main
     OMA.solution IntegerNormals.approximate⟩

#oma_guard proof SignedCircles.exact_reduction SignedCircleTargets.equivalent
#print axioms SignedCircles.exact_reduction
#print axioms SignedCircles.reverse_colouring
#print axioms SignedCircles.arc_of_signs
