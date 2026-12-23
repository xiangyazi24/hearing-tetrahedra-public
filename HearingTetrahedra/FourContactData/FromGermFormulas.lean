import HearingTetrahedra.Rigidity.Statements
import HearingTetrahedra.FourContactData.HeatData
import HearingTetrahedra.FourContactZero.ZeroCoefficient
import HearingTetrahedra.FourContactZero.DiameterMultiplicity

/-!
# Heat data at contact number four

The heat data of every four-contact type follow from the two explicit germ
formulas, because the first integer coefficient of the other seven types
vanishes and all multiplicities are known.
-/

namespace HearingTetrahedra.Rigidity

/-- The four-contact heat data from the two explicit germ formulas. -/
theorem fourContactHeat_of_germs (hT : HeatPairs.SingleInsertionGermFormula)
    (hC : HeatPairs.AcuteSingletonGermFormula) : FourContactHeat :=
  FourContactData.fourContactHeat_of_formulas hT hC
    FourContactZero.zeroIntegerGermFormula
    (fun _ _ hv h => FourContactZero.multiplicitySpec_pair hv h)
    (fun _ _ hv h => FourContactZero.multiplicitySpec_singleton hv h)

end HearingTetrahedra.Rigidity
