import HearingTetrahedra.Wave.LocalModel.WedgeParseval

/-!
# The local comparison of wave cosines with the models

Every valid local model agrees with the tetrahedron for waves which stay in the region where the
two domains coincide.
-/

noncomputable section

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

/-- Finite propagation speed, for the half-space, the wedge and the whole space as local models: if
the tetrahedron and a model agree in an open set that contains the closed `r`-neighbourhood of a
compact set `C`, then up to time `r` their wave cosines agree on functions supported in `C`. -/
theorem localComparison : LocalComparison :=
  localComparison_of_parseval (fun _ hβ => parsevalOn_wedge hβ)
    (fun _ hβ => parsevalOn_edgeProduct hβ)

end HearingTetrahedra.Wave.LocalModel
