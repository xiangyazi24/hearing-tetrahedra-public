import HearingTetrahedra.Rigidity.Statements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Normalized cumulative radius and dilation

The certificate radii belong to raw outward area vectors.  The bridge-moment
radius is normalized by `3V`, and therefore scales by the inverse length.
The comparison domain of the type `pair false` is invariant under positive dilation.
-/

noncomputable section

open OpenProblems.QEDM009
open HearingTetrahedra
open TetraGram
open CumulativeOrders
open ContactTypes
open Matrix AreaNormals WithLp
open scoped BigOperators
open Classical

namespace HearingTetrahedra.Rigidity

/-- The maximum certificate radius before division by `3V`. -/
def rawCumulativeRadius (v : Fin 4 → E3) : ℝ :=
  max (certificate v 0).radius (max (certificate v 1).radius (certificate v 2).radius)

end HearingTetrahedra.Rigidity
