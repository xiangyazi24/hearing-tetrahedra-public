import HearingTetrahedra.GermFormula.GaussianCone
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic
import HearingTetrahedra.HeatPairs.GermData
import HearingTetrahedra.HeatPairs.GermDataKernel
import Mathlib.Analysis.Analytic.Order
import HearingTetrahedra.HeatPairs.SingleInsertionTerm
import HearingTetrahedra.HeatPairs.SingleInsertionGram
import HearingTetrahedra.ContactTypes.WinnerCounts

/-! # The physical oriented gap charts for a single insertion and a singleton diameter -/

noncomputable section
namespace HearingTetrahedra.GermFormula.InsertionRay

open TetraGram CumulativeOrders ContactTypes HeatPairs
open scoped BigOperators InnerProductSpace

/-- The normalized area step which occurs in the Fourier column. -/
def stepAt (v : Face → Point) (σ : Equiv.Perm Face) (i : Face) : Point :=
  (3 * volume v)⁻¹ • steps v (σ i)

end HearingTetrahedra.GermFormula.InsertionRay
