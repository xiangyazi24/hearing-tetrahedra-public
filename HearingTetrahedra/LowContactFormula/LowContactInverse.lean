import HearingTetrahedra.GermFormula.BlockPlanarRecordLimit
import HearingTetrahedra.LowContactFormula.SingletonFormula
import HearingTetrahedra.LowContactFormula.TripleFormula
import HearingTetrahedra.LowContactGerm.Inverse

/-!
# The low-contact inverse from the planar kernel limit

The record side of the planar crossing is evaluated without hypotheses, so the three
coefficient formulas (two complementary pairs, a singleton diameter, three contacts), and
with them the inverse statement with at most three contacts, follow from the limit of the
wedge kernel alone.
-/

namespace HearingTetrahedra.LowContactFormula

open GermFormula.BlockAmplitude

/-- The limit formula for two adjacent faces implies the inverse theorem for tetrahedra without four
contacts. -/
theorem lowContactInverse_of_planarKernelLimit (hk : PlanarKernelLimit) :
    Rigidity.LowContactInverse :=
  LowContactGerm.lowContactInverse_of_formulas
    (pairMeanFormula_of_limits planarRecordLimit hk)
    (singletonPoleFormula_of_limits planarRecordLimit hk)
    (tripleGermExpansion_of_limits planarRecordLimit hk)

end HearingTetrahedra.LowContactFormula
