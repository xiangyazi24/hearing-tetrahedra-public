import HearingTetrahedra.GermFormula.BlockPlanarCrossing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A cosine saddle in its Gaussian coordinate

The angular displacement is twice the Gaussian coordinate divided by the square root of the
radial parameter. This normalization is used at both ends of the planar crossing.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Filter
open scoped Topology

/-- The rescaled cosine weight written without subtracting two close
values of the cosine. -/
def angularWeight (R x : ℝ) : ℝ := exp (-(R * sin (x/R))^2)

/-- The angular weight is nonnegative at every radial scale. -/
theorem angularWeight_nonneg (R x : ℝ) : 0 ≤ angularWeight R x :=
  (exp_pos _).le

/-- The exact correspondence to the original angular exponent. -/
theorem angularWeight_cos (R x : ℝ) :
    angularWeight R x = exp (-(R^2/2) * (1-cos (2*x/R))) := by
  unfold angularWeight
  congr 1
  have h := Real.sin_sq_eq_half_sub (x/R)
  rw [show 2*(x/R) = 2*x/R by ring] at h
  linear_combination -(R^2)*h

/-- The sinc identity avoids a Taylor remainder at the central angle. -/
theorem angular_sin_eq (R x : ℝ) (hR : R ≠ 0) :
    R * sin (x/R) = x * sinc (x/R) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinc_of_ne_zero (div_ne_zero hx hR)]
    field_simp

/-- Pointwise Gaussian limit along any diverging sequence of radial
scales. -/
theorem angularWeight_tendsto {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (x : ℝ) :
    Tendsto (fun n => angularWeight (R n) x) atTop (𝓝 (exp (-x^2))) := by
  have hz : Tendsto (fun n => x/R n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hR
  have hs : Tendsto (fun n => sinc (x/R n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,sinc_zero] using
      continuous_sinc.continuousAt.tendsto.comp hz
  have ht : Tendsto (fun n => x * sinc (x/R n)) atTop (𝓝 x) := by
    simpa using hs.const_mul x
  have he : Tendsto (fun n => Real.exp (-(x * sinc (x/R n))^2)) atTop
      (𝓝 (Real.exp (-x^2))) := by
    simpa only [Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp (ht.pow 2).neg
  refine he.congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  rw [angularWeight, angular_sin_eq _ _ hn.ne']

/-- A fixed integrable Gaussian dominates the angular weights on every
strict optical angular window, independently of the radial scale. -/
theorem angularWeight_bound {R x : ℝ} (hR : 0 < R) (hx : |x/R| ≤ π/2) :
    angularWeight R x ≤ exp (-(4/π^2)*x^2) := by
  have hh := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hx) hR.le
  have hcancel : |x / R| * R = |x| := by
    rw [abs_div,abs_of_pos hR,div_mul_cancel₀ _ hR.ne']
  have hh' : (2/π)*|x| ≤ R * |sin (x/R)| := by
    calc
      _ = R * ((2/π) * |x/R|) := by
        rw [show R * ((2/π) * |x/R|) = (2/π) * (|x/R| * R) by ring,hcancel]
      _ ≤ _ := hh
  have hh0 : 0 ≤ (2/π)*|x| := by positivity
  have hsq := pow_le_pow_left₀ hh0 hh' 2
  rw [mul_pow, sq_abs, mul_pow, sq_abs] at hsq
  unfold angularWeight
  apply exp_le_exp.mpr
  calc
    _ = -(R^2 * sin (x/R)^2) := by ring
    _ ≤ -((2/π)^2*x^2) := neg_le_neg hsq
    _ = _ := by rw [div_pow]; norm_num

end HearingTetrahedra.GermFormula.BlockAmplitude
