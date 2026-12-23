import HearingTetrahedra.Wave.OrbitCover.OpticalBandKinds
import HearingTetrahedra.Wave.OrbitCover.OpticalBandParity

/-! # The optical band cover -/

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

/-- At a member which carries no row the holonomy reverses orientation and the period is
primitive. -/
theorem opticalInteriorFacts : OpticalInteriorFacts := by
  intro v hv hs L hL clock n rows census proper i hi y₀ hy₀ hcar y hy hno
  refine orientation_and_period_of_no_row hs clock census proper hi hy₀ hcar
    (fun z hz j hj => ?_) hy hno
  exact optical_of_member hs clock census proper hi hy₀ hcar hz hj

/-- **The optical local charts.** -/
theorem opticalLocalCharts : OpticalLocalCharts :=
  opticalLocalCharts_of_interiorFacts opticalInteriorFacts

/-- **The optical band cover.** -/
theorem opticalBandCover : RowEvaluation.OpticalBandCover :=
  opticalBandCover_of_localCharts opticalLocalCharts

end HearingTetrahedra.Wave.OrbitCover
