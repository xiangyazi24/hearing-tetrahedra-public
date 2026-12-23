import HearingTetrahedra.EdgeHeat.AngleBounds
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Vanishing horizontal angle-contour sides

On a horizontal line at height at least three, the angular Cauchy integrand
has a linear-times-exponential-decay bound. The corresponding interval
integrals over `[-π, π]` therefore tend to zero at both heights.
-/

noncomputable section

namespace HearingTetrahedra.EdgeHeat

open Complex MeasureTheory Real Filter
open scoped Topology Interval

/-- The heat numerator has linear-exponential growth on a horizontal line. -/
theorem norm_angleHeat_add_ofReal_mul_I_le (x y : ℝ)
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hy : 1 ≤ y) :
    ‖angleHeat ((x : ℂ) + y * Complex.I)‖ ≤
      (Real.pi ^ 2 + Real.pi + 1) * y * Real.exp y := by
  have hy0 : 0 < y := by linarith
  let θ : ℂ := (x : ℂ) + y * Complex.I
  have hθ : θ ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [θ] at hi
    linarith
  have hnorm_lower : y ≤ ‖θ‖ := by
    have h := abs_im_le_norm θ
    simpa [θ, abs_of_pos hy0] using h
  have hnorm_upper : ‖θ‖ ≤ Real.pi + y := by
    calc
      ‖θ‖ ≤ |θ.re| + |θ.im| := Complex.norm_le_abs_re_add_abs_im θ
      _ = |x| + y := by simp [θ, abs_of_pos hy0]
      _ ≤ Real.pi + y := by
        have habs : |x| ≤ Real.pi := abs_le.mpr ⟨hx.1, hx.2⟩
        linarith
  have hinv : ‖(Real.pi : ℂ) ^ 2 / θ‖ ≤ Real.pi ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc
      Real.pi ^ 2 / ‖θ‖ ≤ Real.pi ^ 2 / y :=
        div_le_div_of_nonneg_left (sq_nonneg Real.pi) hy0 hnorm_lower
      _ ≤ Real.pi ^ 2 := by
        apply (div_le_iff₀ hy0).mpr
        nlinarith [sq_nonneg Real.pi]
  have hbracket : ‖(Real.pi : ℂ) ^ 2 / θ - θ‖ ≤
      (Real.pi ^ 2 + Real.pi + 1) * y := by
    calc
      ‖(Real.pi : ℂ) ^ 2 / θ - θ‖ ≤ ‖(Real.pi : ℂ) ^ 2 / θ‖ + ‖θ‖ := norm_sub_le _ _
      _ ≤ Real.pi ^ 2 + (Real.pi + y) := add_le_add hinv hnorm_upper
      _ ≤ (Real.pi ^ 2 + Real.pi + 1) * y := by nlinarith [sq_nonneg Real.pi, Real.pi_pos]
  rw [angleHeat_of_ne hθ, norm_mul]
  calc
    ‖Complex.sin θ‖ * ‖(Real.pi : ℂ) ^ 2 / θ - θ‖ ≤
        Real.exp y * ((Real.pi ^ 2 + Real.pi + 1) * y) := by
      apply mul_le_mul (norm_sin_add_ofReal_mul_I_le_exp x y hy0.le) hbracket (norm_nonneg _)
      positivity
    _ = (Real.pi ^ 2 + Real.pi + 1) * y * Real.exp y := by ring

/-- The angular integrand has linear-exponential decay on a high horizontal line. -/
theorem norm_angleCauchyIntegrand_add_ofReal_mul_I_le (theta0 x y : ℝ)
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hy : 3 ≤ y) :
    ‖angleCauchyIntegrand theta0 ((x : ℂ) + y * Complex.I)‖ ≤
      512 * (Real.pi ^ 2 + Real.pi + 1) * y / Real.exp y := by
  have hy1 : 1 ≤ y := by linarith
  have hH := norm_angleHeat_add_ofReal_mul_I_le x y hx hy1
  have hs := norm_sin_add_ofReal_mul_I_le_exp x y (by linarith : 0 ≤ y)
  have hd := exp_div_eight_le_norm_cos_sub theta0 x y hy
  have hnum : ‖angleHeat ((x : ℂ) + y * Complex.I)‖ *
      ‖Complex.sin ((x : ℂ) + y * Complex.I)‖ ≤
        ((Real.pi ^ 2 + Real.pi + 1) * y * Real.exp y) * Real.exp y := by
    exact mul_le_mul hH hs (norm_nonneg _) (by positivity)
  have hdb : (Real.exp y / 8) ^ 3 ≤
      ‖(Real.cos theta0 : ℂ) - Complex.cos ((x : ℂ) + y * Complex.I)‖ ^ 3 := by
    gcongr
  unfold angleCauchyIntegrand
  rw [norm_div, norm_mul, norm_pow]
  calc
    ‖angleHeat ((x : ℂ) + y * Complex.I)‖ * ‖Complex.sin ((x : ℂ) + y * Complex.I)‖ /
        ‖(Real.cos theta0 : ℂ) - Complex.cos ((x : ℂ) + y * Complex.I)‖ ^ 3 ≤
      (((Real.pi ^ 2 + Real.pi + 1) * y * Real.exp y) * Real.exp y) /
        (Real.exp y / 8) ^ 3 := div_le_div₀ (by positivity) hnum (by positivity) hdb
    _ = 512 * (Real.pi ^ 2 + Real.pi + 1) * y / Real.exp y := by
      field_simp [Real.exp_ne_zero y]
      ring

/-- The same decay bound holds on the reflected lower horizontal line. -/
theorem norm_angleCauchyIntegrand_sub_ofReal_mul_I_le (theta0 x y : ℝ)
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hy : 3 ≤ y) :
    ‖angleCauchyIntegrand theta0 ((x : ℂ) - y * Complex.I)‖ ≤
      512 * (Real.pi ^ 2 + Real.pi + 1) * y / Real.exp y := by
  have hx' : -x ∈ Set.Icc (-Real.pi) Real.pi := by constructor <;> linarith [hx.1, hx.2]
  have h := norm_angleCauchyIntegrand_add_ofReal_mul_I_le theta0 (-x) y hx' hy
  have he : (x : ℂ) - y * Complex.I = -((-x : ℂ) + y * Complex.I) := by ring
  rw [he, angleCauchyIntegrand_neg, norm_neg, ← Complex.ofReal_neg]
  exact h

/-- The linear-exponential majorant tends to zero. -/
private theorem tendsto_horizontal_majorant :
    Tendsto (fun y : ℝ => (512 * (Real.pi ^ 2 + Real.pi + 1) * y / Real.exp y) *
      (2 * Real.pi)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have he : (fun y : ℝ => (512 * (Real.pi ^ 2 + Real.pi + 1) * y / Real.exp y) *
      (2 * Real.pi)) = fun y : ℝ =>
        (512 * (Real.pi ^ 2 + Real.pi + 1) * (2 * Real.pi)) * (y ^ 1 * Real.exp (-y)) := by
    funext y
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero y]
  rw [he]
  simpa using h.const_mul (512 * (Real.pi ^ 2 + Real.pi + 1) * (2 * Real.pi))

/-- The upper horizontal angular integral tends to zero. -/
theorem tendsto_integral_angleCauchyIntegrand_upper (theta0 : ℝ) :
    Tendsto (fun y : ℝ => ∫ x in -Real.pi..Real.pi,
      angleCauchyIntegrand theta0 ((x : ℂ) + y * Complex.I)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun y => norm_nonneg _))
    (eventually_atTop.mpr ⟨3, ?_⟩) tendsto_horizontal_majorant
  intro y hy
  calc
    ‖∫ x in -Real.pi..Real.pi, angleCauchyIntegrand theta0 ((x : ℂ) + y * Complex.I)‖ ≤
        (512 * (Real.pi ^ 2 + Real.pi + 1) * y / Real.exp y) * |Real.pi - -Real.pi| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hx
      exact norm_angleCauchyIntegrand_add_ofReal_mul_I_le theta0 x y ⟨hx.1.le, hx.2⟩ hy
    _ = (512 * (Real.pi ^ 2 + Real.pi + 1) * y / Real.exp y) * (2 * Real.pi) := by
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos (by positivity)]

/-- The lower horizontal angular integral tends to zero. -/
theorem tendsto_integral_angleCauchyIntegrand_lower (theta0 : ℝ) :
    Tendsto (fun y : ℝ => ∫ x in -Real.pi..Real.pi,
      angleCauchyIntegrand theta0 ((x : ℂ) - y * Complex.I)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun y => norm_nonneg _))
    (eventually_atTop.mpr ⟨3, ?_⟩) tendsto_horizontal_majorant
  intro y hy
  calc
    ‖∫ x in -Real.pi..Real.pi, angleCauchyIntegrand theta0 ((x : ℂ) - y * Complex.I)‖ ≤
        (512 * (Real.pi ^ 2 + Real.pi + 1) * y / Real.exp y) * |Real.pi - -Real.pi| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hx
      exact norm_angleCauchyIntegrand_sub_ofReal_mul_I_le theta0 x y ⟨hx.1.le, hx.2⟩ hy
    _ = (512 * (Real.pi ^ 2 + Real.pi + 1) * y / Real.exp y) * (2 * Real.pi) := by
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos (by positivity)]

end HearingTetrahedra.EdgeHeat
