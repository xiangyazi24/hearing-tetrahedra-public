import HearingTetrahedra.Wave.PoleMoment.MirrorCircle
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorPoleReading

/-!
# The evaluation of the carriers of regular two-mirror rows

At an optical centre the two marks at the base point read half of the circle integral of the row
and a multiple of the oscillation at the length, so the carriers of all regular two-mirror rows
have the circle integral of the row.
-/

namespace HearingTetrahedra.Wave.RowEvaluation

open PeriodicTrace

/-- **The carriers of regular two-mirror rows** have the evaluation of their rows. -/
theorem evaluationOf_regularTwoMirror : EvaluationOf RegularTwoMirror :=
  evaluationOf_regularTwoMirror_of_circleValue PoleMoment.mirrorCircleValue

end HearingTetrahedra.Wave.RowEvaluation
