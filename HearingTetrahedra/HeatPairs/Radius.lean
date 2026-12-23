import HearingTetrahedra.ContactTypes.Certificates

/-!
# The raw cumulative radius

The certificate radii are measured on the raw outward area vectors.  Their maximum is the common
four-contact radius `3VR`, before division by `3V`.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram ContactTypes

/-- Maximum raw certificate radius over the three cumulative rows. -/
def rawMaximum (v : Face → Point) : ℝ :=
  max (certificate v 0).radius (max (certificate v 1).radius (certificate v 2).radius)

end HearingTetrahedra.HeatPairs
