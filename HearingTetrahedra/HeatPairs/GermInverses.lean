import HearingTetrahedra.HeatPairs.SingleInsertionInverse

/-!
# The inverse theorems for the types `triangle false` and `single false`

The coefficient sequences of the bridge moments determine the Gram matrix of the area vectors. The
two hypotheses give the coefficient sequences as explicit functions of the tetrahedron.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram CumulativeOrders ContactTypes

/-- Equal volumes and face-area products give equal normalized products. -/
private theorem normalizedAreaProduct_congr {v w : Face → Point} (hV : volume v = volume w)
    (hP : faceAreaProduct v = faceAreaProduct w) :
    Rigidity.normalizedAreaProduct v = Rigidity.normalizedAreaProduct w := by
  rw [Rigidity.normalizedAreaProduct, Rigidity.normalizedAreaProduct, hV, hP]

/-- The formula for the coefficients of the type `triangle false` implies the inverse theorem for
this type. -/
theorem singleInsertionGramInverse_of_formula (hT : SingleInsertionGermFormula) :
    Rigidity.SingleInsertionGramInverse := by
  intro v w c hv hw hvT hwT hvc hwc hV hS hR hE
  exact singleInsertion_gram_of_germ hv hw (hT v c hv hvT hvc) (hT w c hw hwT hwc) hV hS hR hE

/-- The formula for the coefficients of the type `single false` implies the inverse theorem for this
type. -/
theorem acuteSingletonGramInverse_of_formula (hC : AcuteSingletonGermFormula) :
    Rigidity.AcuteSingletonGramInverse := by
  intro v w c hv hw hvC hwC hvc hwc hV _ hR
  exact acuteSingleton_gram_of_germ hv hw (hC v c hv hvC hvc) (hC w c hw hwC hwc) hV hR

/-- The two formulas imply that a tetrahedron of type `triangle false` and one of type `single
false` with the same coefficient sequence have the same normalized area product. -/
theorem singleInsertionAcuteProduct_of_formulas (hT : SingleInsertionGermFormula)
    (hC : AcuteSingletonGermFormula) : Rigidity.SingleInsertionAcuteProduct := by
  intro v w c hv hw hvT hwC hvc hwc hV hR
  exact normalizedAreaProduct_congr hV
    (areaProduct_eq_of_mixed_germ hv hw (hT v c hv hvT hvc) (hC w c hw hwC hwc) hV hR)

end HearingTetrahedra.HeatPairs
