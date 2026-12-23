import HearingTetrahedra.Wave.WedgeKernel.TraceBoundTotal
import HearingTetrahedra.Wave.LocalModel.WedgeParseval

/-!
# Regularity of the wedge modes

The explicit modes of wedges and cut wedges are regular in every placement: the Parseval
identities give Bessel's inequality and the representation of the Dirichlet form, and the radial
mass estimates give the local trace bound.
-/

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace WedgeKernel

/-- The modes of every wedge and cut wedge with opening in `(0, π)` are regular in every
placement. -/
theorem wedgeModesRegular : WedgeModesRegular :=
  wedgeModesRegular_of_parseval (fun _ hβ => parsevalOn_wedge hβ)
    (fun _ hβ => parsevalOn_edgeProduct hβ)
    (fun _ hβ => localTraceBound_standardWedge hβ)
    (fun _ hβ => localTraceBound_standardEdgeProduct hβ)

end HearingTetrahedra.Wave.LocalModel
