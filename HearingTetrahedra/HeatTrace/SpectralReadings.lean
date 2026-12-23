import HearingTetrahedra.BridgeReading.TetraMoments
import HearingTetrahedra.HeatTrace.BridgeReading

/-!
# Volume, surface area and the edge coefficient from the Dirichlet spectrum

The heat readings of a tetrahedron return its volume and its surface area.
The edge reading returns the edge heat coefficient once the mean product of two
bridge maxima is known.  The readings depend only on the spectrum.
-/

noncomputable section

open HearingTetrahedra.HeatReadings HearingTetrahedra.TetraGram HearingTetrahedra.BridgeLaw
open OpenProblems.QEDM009

namespace HearingTetrahedra.HeatTrace

/-- The heat function of a tetrahedron is the truncated cubic moment of its bridge maximum. -/
theorem isCubicHeat_heat {v : Fin 4 → Point} (hv : AffineIndependent ℝ v) :
    IsCubicHeat (heat v) (TetraGram.volume v) (bridgeProb Point) (tetraMax v) :=
  fun _ ht => heat_eq_bridge hv ht

/-- The area reading of the heat function is the surface area. -/
theorem readArea_heat {v : Fin 4 → Point} (hv : AffineIndependent ℝ v) :
    readArea (heat v) = surfaceArea v :=
  readArea_eq_surfaceArea v hv (isCubicHeat_heat hv)

/-- The edge reading of the heat function is the edge heat coefficient. -/
theorem readEdges_heat (hB : BridgeCrossMoment) {v : Fin 4 → Point}
    (hv : AffineIndependent ℝ v) : readEdges (heat v) = heatEdge v :=
  readEdges_eq_heatEdge hB v hv (isCubicHeat_heat hv)

/-- Equal Dirichlet spectra give equal surface areas. -/
theorem surfaceArea_of_spectrum {v w : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w)
    (hs : ∀ k : ℕ, 1 ≤ k → dirichletEigenvalue (interior (tetra v)) k =
      dirichletEigenvalue (interior (tetra w)) k) : surfaceArea v = surfaceArea w := by
  rw [← readArea_heat hv, ← readArea_heat hw, heat_eq_of_eigenvalues hs]

/-- Equal Dirichlet spectra give equal edge heat coefficients. -/
theorem heatEdge_of_spectrum (hB : BridgeCrossMoment) {v w : Fin 4 → Point}
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (hs : ∀ k : ℕ, 1 ≤ k → dirichletEigenvalue (interior (tetra v)) k =
      dirichletEigenvalue (interior (tetra w)) k) : heatEdge v = heatEdge w := by
  rw [← readEdges_heat hB hv, ← readEdges_heat hB hw, heat_eq_of_eigenvalues hs]

end HearingTetrahedra.HeatTrace
