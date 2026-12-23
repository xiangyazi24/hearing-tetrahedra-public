import HearingTetrahedra.Wave.RowEvaluation.AltitudeApexTieEndChain
import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndEvaluation
import HearingTetrahedra.Wave.RowEvaluation.VertexImageAltitudeRemainder

/-!
# The evaluation of the altitude rows

The chains at the two ends of an altitude band and the remainder of the band are theorems, so the
carriers of altitude rows are evaluated.
-/

namespace HearingTetrahedra.Wave.RowEvaluation

open PeriodicTrace

/-- The evaluation of the altitude rows. -/
theorem evaluationOf_altitudeRow : EvaluationOf AltitudeRow :=
  evaluationOf_altitudeRow_of_ends ForbiddenTrace.forbiddenTrace LocalModel.localComparison
    (modelsRegular_of_wedge LocalModel.wedgeModesRegular) periodIsolation
    altitudeTiedEndChain_closed altitudeApexEndChain altitudeEndRemainder

end HearingTetrahedra.Wave.RowEvaluation
