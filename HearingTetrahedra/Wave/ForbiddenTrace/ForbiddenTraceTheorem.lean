import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPeriod
import HearingTetrahedra.Wave.ContactMesh.TurnLimit
import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Cell
import HearingTetrahedra.Wave.ForbiddenTrace.CutBox.SeparatedPairs
import HearingTetrahedra.Wave.RowEvaluation.RetracedRow

/-! # The forbidden trace statement

The separated pair estimate, the contact cell bound at strict turns and the local
readings give the forbidden trace statement, and with it the evaluation of the rows of
retraced perpendiculars. -/

noncomputable section

namespace HearingTetrahedra.Wave.ForbiddenTrace

open PeriodicTrace CutBox ContactMesh

/-- A localized wave trace decays faster than every power of the frequency if all delays in the
support of its weight are positive and no tuple of points in the support is visited by a periodic
ray whose period is the sum of the delays. -/
theorem forbiddenTrace : ForbiddenTrace :=
  forbiddenTrace_of_contact ContactDecay.contactCellBound_strictTurn
    localStrictReadings_strictTurn

/-- The evaluation of the rows of retraced perpendiculars. -/
theorem evaluationOf_retracedPerpendicular :
    EvaluationOf RetracedPerpendicular :=
  RowEvaluation.retracedPerpendicular_evaluation forbiddenTrace finiteCarriers periodIsolation

end HearingTetrahedra.Wave.ForbiddenTrace
