import HearingTetrahedra.Wave.OrbitCover.PlanarRowCoverHull
import HearingTetrahedra.Wave.OrbitCover.PlanarCoverTheorem

/-!
# The planar census hulls

Every planar row of a complete first-active census of a wave-type tetrahedron has a contact hull
carrying the planar hinge certificate.
-/

noncomputable section

open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

/-- Every planar row of a complete census of a wave-type tetrahedron has a
certified planar contact hull. -/
theorem planarCensusHull : PlanarCensusHull :=
  fun _ hv hs _ hL clock _ rows _ i planar =>
    planar_census_certificate hv hs hL clock (rows i) planar

end HearingTetrahedra.Wave.RowEvaluation
