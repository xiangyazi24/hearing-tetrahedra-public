import HearingTetrahedra.BridgeLaw.Tetrahedron
import HearingTetrahedra.HeatTrace.GaussianTrace

/-!
# The Dirichlet heat function and the bridge maximum

The dyadic cyclic Gaussian integrals over a tetrahedron converge to its Dirichlet
heat function.  They also converge to a truncated cubic moment of the maximum of a
Gaussian bridge.  Comparing the two limits expresses the heat function through the
volume and the law of that maximum, and equal spectra give equal volumes and laws.
-/

noncomputable section

open Filter MeasureTheory
open HearingTetrahedra.HeatReadings HearingTetrahedra.TetraGram HearingTetrahedra.BridgeLaw
open OpenProblems.QEDM009
open scoped Topology

namespace HearingTetrahedra.HeatTrace

/-- The two normalizations of the finite cyclic Gaussian integral agree. -/
theorem cyclicGaussianIntegral_eq (U : Set Point) (s : ℝ) (n : ℕ) :
    cyclicGaussianIntegral U s n = cyclicIntegral U s n := by
  unfold cyclicGaussianIntegral cyclicIntegral
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussKernel_point, gaussian, norm_sub_rev]

/-- The Dirichlet heat function of a tetrahedron is the limit of the cyclic integrals
used in the bridge readings. -/
theorem tendsto_cyclicIntegral_heat {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ => cyclicIntegral (interior (tetra v)) (t / (2 ^ k : ℕ)) (2 ^ k)) atTop
      (𝓝 (HeatReadings.heat v t)) := by
  refine (tendsto_cyclicGaussianIntegral_heat hv ht).congr fun k => ?_
  rw [cyclicGaussianIntegral_eq]
  push_cast
  rfl

/-- The heat trace of a tetrahedron at the time `t` is `(4πt)^(-3/2) · V · E[max(1 - √t · M, 0)³]`,
where `V` is the volume and `M` is the functional `tetraMax` of the maxima of the Brownian bridge
with covariance `2 (min s s' - s s')` in each coordinate. -/
theorem heat_eq_bridge {v : Fin 4 → Point} (hv : AffineIndependent ℝ v) {t : ℝ} (ht : 0 < t) :
    HeatReadings.heat v t = (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * (TetraGram.volume v *
      ∫ ω, max (1 - √t * tetraMax v ω) 0 ^ 3 ∂bridgeProb Point) :=
  tendsto_nhds_unique (tendsto_cyclicIntegral_heat hv ht) (tendsto_cyclicIntegral_tetra v hv ht)

/-- The heat readings return the volume, the distribution function and the exponential
moments of the bridge maximum. -/
theorem heat_readings {v : Fin 4 → Point} (hv : AffineIndependent ℝ v) :
    readVolume (heat v) = TetraGram.volume v ∧
      (∀ u : ℝ, readCdf (heat v) u = (bridgeProb Point).real {ω | tetraMax v ω ≤ u}) ∧
      ∀ N : ℕ, readMoment (heat v) N =
        ∫ ω, Real.exp (√(N : ℝ) * tetraMax v ω) ∂bridgeProb Point :=
  readings_of_cyclic_limit v hv fun _ ht => tendsto_cyclicIntegral_heat hv ht

/-- Equal Dirichlet spectra give equal volumes and equal laws of the bridge maximum. -/
theorem volume_and_law_of_spectrum {v w : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w)
    (hs : ∀ k : ℕ, 1 ≤ k → dirichletEigenvalue (interior (tetra v)) k =
      dirichletEigenvalue (interior (tetra w)) k) :
    TetraGram.volume v = TetraGram.volume w ∧
      (bridgeProb Point).map (tetraMax v) = (bridgeProb Point).map (tetraMax w) := by
  refine volume_and_law_eq v w hv hw fun t ht => ?_
  have h := congrFun (heat_eq_of_eigenvalues hs) t
  rw [heat_eq_bridge hv ht, heat_eq_bridge hw ht] at h
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne' h

end HearingTetrahedra.HeatTrace
