import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPeriod
import HearingTetrahedra.Wave.ForbiddenTrace.ForbiddenTraceTheorem
import HearingTetrahedra.Wave.ImageEvaluation.ImageBands
import HearingTetrahedra.Wave.ImageEvaluation.ImageBoundary
import HearingTetrahedra.Wave.ImageEvaluation.ImageLawVertex
import HearingTetrahedra.Wave.ImageEvaluation.RapidFamilyDecay

/-!
# The evaluation of the carriers without least contact sets

Up to the first active time the trace localized near a carrier that traces no least contact set is
a constant multiple of a pure oscillation, up to rapid decay.
-/

noncomputable section

namespace HearingTetrahedra.Wave.ImageEvaluation

/-- **Carriers without least contact sets.** The statement `ImageEvaluation` holds. -/
theorem imageEvaluation : PeriodicTrace.ImageEvaluation :=
  imageEvaluation_of_silent imageRaysTransversal silentRaysOffEdges
    (silentCarriersWithoutBands imageLawClosed) imageLawOpen imageLawClosed
    (rapidWithoutImages ForbiddenTrace.forbiddenTrace) PeriodicTrace.finiteCarriers
    ForbiddenTrace.forbiddenTrace PeriodicTrace.periodIsolation

end HearingTetrahedra.Wave.ImageEvaluation
