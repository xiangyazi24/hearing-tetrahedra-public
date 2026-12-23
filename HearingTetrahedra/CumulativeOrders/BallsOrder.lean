import HearingTetrahedra.CumulativeOrders.BallsAngles
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.GroupTheory.Perm.Sign

/-!
# Relabeling the cumulative orders

The three unoriented cumulative orders are intrinsic to the four balanced vectors. Hence this condition does not depend on the chosen return frame.
-/

noncomputable section

namespace HearingTetrahedra.CumulativeOrders

open TetraGram
open scoped BigOperators

/-- The three unoriented cumulative orders of a four-step balanced polygon. -/
def cumulativeOrdersOfSteps (u : Face → Point) : Fin 3 → Fin 4 → Point :=
  cumulativeOrders (u 0 + u 1) (u 0) (-u 2)

end HearingTetrahedra.CumulativeOrders
