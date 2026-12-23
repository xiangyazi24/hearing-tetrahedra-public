import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctTheorem
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndEvaluation
import HearingTetrahedra.Wave.RowEvaluation.OpticalBandRemainder
import HearingTetrahedra.Wave.RowEvaluation.OpticalRow
import HearingTetrahedra.Wave.RowEvaluation.OpticalTightSections

/-!
# The evaluation of the carriers of optical two-mirror rows

The straight cover, the tight end sections, the remainder of the band and the reading of the end
sections give the evaluation of the carriers of optical two-mirror rows.
-/

namespace HearingTetrahedra.Wave.RowEvaluation

open PeriodicTrace OrbitCover

/-- **The carriers of optical two-mirror rows** have the evaluation of their rows. -/
theorem evaluationOf_opticalTwoMirror : EvaluationOf OpticalTwoMirror :=
  evaluationOf_opticalTwoMirror_of_sections opticalStraightCover opticalTightSections opticalBandRemainder
    opticalEndReading_holds

end HearingTetrahedra.Wave.RowEvaluation
