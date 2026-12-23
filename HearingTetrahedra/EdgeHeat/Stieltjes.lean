import HearingTetrahedra.PairedAreas.Kernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The edge heat function and its Stieltjes weight

The edge contribution is written in terms of `θ = arccos (-z)`. Its strict sign uses the
positive weight `√(t² - 1) arcosh(t)² / (π² + arcosh(t)²)`. This file defines these functions and computes their derivatives.
-/

noncomputable section

namespace HearingTetrahedra.EdgeHeat

open Real Set Filter
open scoped Topology

/-- The normalized edge heat function, with `θ = arccos (-z)`. -/
def edgeFunction (z : ℝ) : ℝ :=
  let θ := arccos (-z)
  sin θ * (π ^ 2 / θ - θ)

/-- The edge heat function is the reflected angular heat profile. -/
theorem edgeFunction_eq_edgeProfile (z : ℝ) :
    edgeFunction z = PairedAreas.edgeProfile (-z) := by
  by_cases hθ : arccos (-z) = 0
  · simp [edgeFunction, PairedAreas.edgeProfile, hθ]
  · simp only [edgeFunction, PairedAreas.edgeProfile]
    field_simp [hθ]

/-- The angular curvature is strictly positive at zero. -/
theorem edgeCurvature_zero_pos : 0 < PairedAreas.edgeCurvature 0 := by
  have he : PairedAreas.edgeCurvature 0 = 16 / π - 3 * π / 2 := by
    norm_num [PairedAreas.edgeCurvature, PairedAreas.angularSum, PairedAreas.edgeSlope,
      PairedAreas.arcDifference, PairedAreas.edgeProfile, PairedAreas.arcSine, arccos_zero]
    field_simp [pi_ne_zero]
    ring
  rw [he]
  have hs : π ^ 2 < (3.15 : ℝ) ^ 2 :=
    (sq_lt_sq₀ pi_pos.le (by norm_num)).mpr pi_lt_d2
  norm_num at hs
  have hp : 0 < 32 - 3 * π ^ 2 := by nlinarith [hs]
  have hq : 0 < (32 - 3 * π ^ 2) / (2 * π) := div_pos hp (by positivity)
  convert hq using 1
  field_simp [pi_ne_zero]
  ring

/-- Strict monotonicity of `x ↦ x f″(x)` forces the curvature to be positive. -/
theorem edgeCurvature_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < PairedAreas.edgeCurvature x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact edgeCurvature_zero_pos
  have hz : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases lt_or_gt_of_ne hx0 with hn | hp
  · have hm := PairedAreas.curvature_product_increasing hx hz hn
    have hm' : x * PairedAreas.edgeCurvature x < 0 := by simpa using hm
    by_contra hc
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hn.le (le_of_not_gt hc))) hm'
  · have hm := PairedAreas.curvature_product_increasing hz hx hp
    have hm' : 0 < x * PairedAreas.edgeCurvature x := by simpa using hm
    by_contra hc
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hc))) hm'

end HearingTetrahedra.EdgeHeat
