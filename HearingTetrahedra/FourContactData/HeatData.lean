import HearingTetrahedra.FourContactData.Core
import HearingTetrahedra.FourContactData.Multiplicity
import HearingTetrahedra.FourContactData.IntegerSpecs

/-!
# The heat invariants of a tetrahedron with four contacts

The Gaussian multiplicity of each type is computed from the cones at its contacts. Together with the
formulas for the coefficients of the two insertion types and the vanishing of the first integer
coefficient for the other seven types, this gives `FourContactHeatData` for every type.
-/

noncomputable section

namespace HearingTetrahedra.FourContactData

open HeatPairs CumulativeOrders ContactTypes TetraGram

/-- The formulas for the coefficients of the types `triangle false` and `single false`, the
vanishing of the first integer coefficient for the other seven types, and the multiplicities of the
pair and singleton types together give the heat invariants of every type. -/
theorem fourContactHeat_of_formulas
    (hT : SingleInsertionGermFormula) (hC : AcuteSingletonGermFormula)
    (hZ : ZeroIntegerGermFormula)
    (hP : ∀ (v : Face → Point) (zero : Bool) (hv : AffineIndependent ℝ v), Pair v zero →
      Rigidity.MultiplicitySpec (.pair zero) (BridgeGerm.coneMultiplicity v hv).toReal)
    (hS : ∀ (v : Face → Point) (all : Bool) (hv : AffineIndependent ℝ v), Single v all →
      Rigidity.MultiplicitySpec (.single all) (BridgeGerm.coneMultiplicity v hv).toReal) :
    Rigidity.FourContactHeat := by
  intro v l hv hl
  apply exists_fourContactHeatData_of_specs hv hl
  · cases l with
    | interior k => exact multiplicitySpec_strict hv hl
    | triangle b => exact multiplicitySpec_triangle hv hl
    | pair b => exact hP v b hv hl
    | single b => exact hS v b hv hl
  · intro c hc
    exact integerCoefficientSpec_of_formulas hT hC hZ hv hl hc

end HearingTetrahedra.FourContactData
