import HearingTetrahedra.Wave.ForbiddenTrace.ForbiddenTraceTheorem
import HearingTetrahedra.Wave.LocalModel.LocalComparison
import HearingTetrahedra.Wave.RowEvaluation.MirrorEndEvaluation
import HearingTetrahedra.Wave.WedgeFrontPole.FrontPoleTheorem

/-!
# The end sections of an optical band

The local comparison, the regularity of the local models, the estimate of the trace without rays
and the front of a wedge at an optical azimuth are theorems. So the end sections of an optical
band are read without further hypotheses.
-/

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The end sections of an optical band are read**, without further hypotheses. -/
theorem opticalEndReading_holds : OpticalEndReading :=
  optical_endReading LocalModel.localComparison
    (PeriodicTrace.modelsRegular_of_wedge LocalModel.wedgeModesRegular) ForbiddenTrace.forbiddenTrace
    WedgeFrontPole.wedgeFrontPole

end HearingTetrahedra.Wave.RowEvaluation
