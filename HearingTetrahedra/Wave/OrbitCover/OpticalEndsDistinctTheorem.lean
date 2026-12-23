import HearingTetrahedra.Wave.OrbitCover.OpticalBandCover
import HearingTetrahedra.Wave.OrbitCover.OpticalIncoming

/-!
# The straight cover of an optical carrier

The carrier of an optical two-mirror row is a straight band with its reversed band, and its two
ends trace optical rows.
-/

open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

/-- **The straight cover of an optical carrier.** -/
theorem opticalStraightCover : OpticalStraightCover :=
  opticalStraightCover_of_ends opticalBandCover opticalEndCharts opticalIncomingWindows

end HearingTetrahedra.Wave.OrbitCover
