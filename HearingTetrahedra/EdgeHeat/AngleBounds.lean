import HearingTetrahedra.EdgeHeat.BoundaryValues
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exponential bounds on horizontal angle lines

Complex sine and cosine on `x + iy` have exact norm-square formulas. These
give elementary exponential upper and lower bounds used to estimate the
horizontal sides of the angle-contour rectangles.
-/

noncomputable section

namespace HearingTetrahedra.EdgeHeat

open Complex MeasureTheory Real
open scoped Topology Interval

/-- Complex sine at `x + iy`, with real and imaginary parts made explicit. -/
theorem sin_add_ofReal_mul_I (x y : ℝ) :
    Complex.sin ((x : ℂ) + y * Complex.I) =
      (Real.sin x * Real.cosh y : ℂ) + (Real.cos x * Real.sinh y : ℂ) * Complex.I := by
  simp [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, Complex.ofReal_cosh,
    Complex.ofReal_sinh]
  ring

/-- Complex cosine at `x + iy`, with real and imaginary parts made explicit. -/
theorem cos_add_ofReal_mul_I (x y : ℝ) :
    Complex.cos ((x : ℂ) + y * Complex.I) =
      (Real.cos x * Real.cosh y : ℂ) + (-(Real.sin x * Real.sinh y) : ℂ) * Complex.I := by
  simp [Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I, Complex.ofReal_cosh,
    Complex.ofReal_sinh, sub_eq_add_neg]
  ring

/-- The squared norm of complex sine on a horizontal line. -/
theorem normSq_sin_add_ofReal_mul_I (x y : ℝ) :
    Complex.normSq (Complex.sin ((x : ℂ) + y * Complex.I)) =
      Real.sin x ^ 2 + Real.sinh y ^ 2 := by
  rw [sin_add_ofReal_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.normSq_add_mul_I]
  linear_combination (Real.sin x) ^ 2 * Real.cosh_sq_sub_sinh_sq y +
    (Real.sinh y) ^ 2 * Real.sin_sq_add_cos_sq x

/-- The squared norm of complex cosine on a horizontal line. -/
theorem normSq_cos_add_ofReal_mul_I (x y : ℝ) :
    Complex.normSq (Complex.cos ((x : ℂ) + y * Complex.I)) =
      Real.cos x ^ 2 + Real.sinh y ^ 2 := by
  rw [cos_add_ofReal_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    Complex.normSq_add_mul_I]
  linear_combination (Real.cos x) ^ 2 * Real.cosh_sq_sub_sinh_sq y +
    (Real.sinh y) ^ 2 * Real.sin_sq_add_cos_sq x

/-- The norm of complex sine is at most the exponential of the nonnegative height. -/
theorem norm_sin_add_ofReal_mul_I_le_exp (x y : ℝ) (hy : 0 ≤ y) :
    ‖Complex.sin ((x : ℂ) + y * Complex.I)‖ ≤ Real.exp y := by
  have hs : ‖Complex.sin ((x : ℂ) + y * Complex.I)‖ ≤ Real.cosh y := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).mp
    rw [← Complex.normSq_eq_norm_sq, normSq_sin_add_ofReal_mul_I]
    nlinarith [Real.sin_sq_le_one x, Real.cosh_sq_sub_sinh_sq y]
  have he : Real.cosh y ≤ Real.exp y := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
    linarith
  exact hs.trans he

/-- The norm of complex cosine is at least one quarter of the exponential above height one. -/
theorem exp_div_four_le_norm_cos_add_ofReal_mul_I (x y : ℝ) (hy : 1 ≤ y) :
    Real.exp y / 4 ≤ ‖Complex.cos ((x : ℂ) + y * Complex.I)‖ := by
  have hs : Real.exp y / 4 ≤ Real.sinh y := by
    rw [Real.sinh_eq]
    have he2 : (2 : ℝ) < Real.exp y := by
      apply Real.exp_one_gt_two.trans_le
      exact Real.exp_le_exp.mpr hy
    have hneg : Real.exp (-y) ≤ 1 := by
      have : -y ≤ 0 := by linarith
      simpa using Real.exp_le_exp.mpr this
    linarith
  apply hs.trans
  apply (sq_le_sq₀ (Real.sinh_nonneg_iff.mpr (by linarith : 0 ≤ y)) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, normSq_cos_add_ofReal_mul_I]
  nlinarith [sq_nonneg (Real.cos x)]

/-- Three is a point above the eighth-power scale of the exponential. -/
private theorem eight_lt_exp_three : (8 : ℝ) < Real.exp 3 := by
  have h := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (3 : ℕ) ≠ 0)
  calc
    (8 : ℝ) = 2 ^ 3 := by norm_num
    _ < (Real.exp 1) ^ 3 := h
    _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num

/-- The cosine denominator has an exponential lower bound on high horizontal lines. -/
theorem exp_div_eight_le_norm_cos_sub (theta0 x y : ℝ) (hy : 3 ≤ y) :
    Real.exp y / 8 ≤ ‖(Real.cos theta0 : ℂ) - Complex.cos ((x : ℂ) + y * Complex.I)‖ := by
  have hy1 : 1 ≤ y := by linarith
  have hc := exp_div_four_le_norm_cos_add_ofReal_mul_I x y hy1
  have he8 : (8 : ℝ) ≤ Real.exp y := by
    apply eight_lt_exp_three.le.trans
    exact Real.exp_le_exp.mpr hy
  have hcos : ‖(Real.cos theta0 : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one theta0
  calc
    Real.exp y / 8 ≤ Real.exp y / 4 - 1 := by
      have he := Real.exp_pos y
      linarith
    _ ≤ ‖Complex.cos ((x : ℂ) + y * Complex.I)‖ - ‖(Real.cos theta0 : ℂ)‖ :=
      sub_le_sub hc hcos
    _ ≤ ‖Complex.cos ((x : ℂ) + y * Complex.I) - (Real.cos theta0 : ℂ)‖ :=
      norm_sub_norm_le _ _
    _ = ‖(Real.cos theta0 : ℂ) - Complex.cos ((x : ℂ) + y * Complex.I)‖ :=
      norm_sub_rev _ _

end HearingTetrahedra.EdgeHeat
