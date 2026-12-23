import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkRay
import HearingTetrahedra.Wave.RowEvaluation.PlanarRow

/-!
# The evaluation of the carriers of planar rows

Each directed orbit of the carrier of a planar row reads half of the circle integral of the row,
so the carrier evaluates to the row.
-/

namespace HearingTetrahedra.Wave.RowEvaluation

open PeriodicTrace

/-- **The carriers of planar rows** have the evaluation of their rows. -/
theorem evaluationOf_planarRow : EvaluationOf PlanarRow :=
  evaluationOf_planarRow_of_direction planar_direction_read

end HearingTetrahedra.Wave.RowEvaluation
