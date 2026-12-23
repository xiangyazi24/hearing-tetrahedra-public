import HearingTetrahedra.LowContactGerm.Leading
import HearingTetrahedra.LowContactGerm.ProfileReading

/-!
# The low-contact inverse from the coefficient formulas

One explicit coefficient formula for each contact geometry implies the inverse
statement with at most three contacts.
-/

namespace HearingTetrahedra.LowContactGerm

/-- **The low-contact inverse from explicit formulas.** The inputs are the coefficient
formulas for two complementary pairs, for a singleton diameter, and for three contacts. -/
theorem lowContactInverse_of_formulas (hP : PairMeanFormula) (hS : SingletonPoleFormula)
    (hT : LowContact.TripleGermExpansion) :
    Rigidity.LowContactInverse :=
  LowContact.lowContactInverse leadingGerm hT (wallGermReading_of_formulas hP hS)
    (profileGermReading_of_formula hP)

end HearingTetrahedra.LowContactGerm
