import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scalar transport of a collinear Gaussian bridge

The heat generator is `Δ`. All statements here are deterministic identities.
For the killed process, tangent starting positions can be discarded by Fubini:
for a fixed path each face gives at most one affine line of such positions. -/

noncomputable section

namespace HearingTetrahedra.CrossMoment.OUBridge

/-- Mean scale of a bridge with endpoints y and c y. -/
def scale (c u : ℝ) : ℝ := 1 - u + c * u

/-- Increasing reparametrization after division by the mean scale. -/
def clock (c u : ℝ) : ℝ := c * u / scale c u

theorem scale_pos {c u : ℝ} (hc : 0 < c) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < scale c u := by
  by_cases hz : u = 0
  · simp [hz, scale]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu.2)
      (mul_pos hc (lt_of_le_of_ne hu.1 (Ne.symm hz)))

theorem clock_strictMonoOn {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (clock c) (Set.Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  apply (div_lt_div_iff₀ (scale_pos hc hu) (scale_pos hc hv)).2
  unfold scale
  nlinarith only [mul_pos hc (sub_pos.mpr huv)]

/-- Brownian duration before division by the mean scale. -/
def brownTime (c : ℝ) : ℝ := (c^2 - 1) / 2

/-- Brownian duration of the constant-mean loop. -/
def loopTime (c : ℝ) : ℝ := brownTime c / c

/-- Gaussian radial parameter of the Abel regulator. -/
def abelParam (c : ℝ) : ℝ := (c-1)^2 / (2*c)

theorem brownTime_pos {c : ℝ} (hc : 1 < c) : 0 < brownTime c := by
  unfold brownTime
  nlinarith only [mul_pos (sub_pos.mpr hc) (show 0 < c+1 by linarith)]

theorem loopTime_exp (τ : ℝ) : loopTime (Real.exp τ) = Real.sinh τ := by
  rw [Real.sinh_eq, Real.exp_neg]
  unfold loopTime brownTime
  field_simp [(Real.exp_pos τ).ne']

theorem abelParam_exp (τ : ℝ) : abelParam (Real.exp τ) = Real.cosh τ - 1 := by
  rw [Real.cosh_eq, Real.exp_neg]
  unfold abelParam
  field_simp [(Real.exp_pos τ).ne']; ring

/-- Free planar density at a point of squared displacement r2. -/
def planarDensity (t r2 : ℝ) : ℝ := (1 / (4 * Real.pi * t)) * Real.exp (-r2 / (4*t))

end HearingTetrahedra.CrossMoment.OUBridge
