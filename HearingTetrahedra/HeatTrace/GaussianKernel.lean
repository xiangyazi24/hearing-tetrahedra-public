import HearingTetrahedra.TetraGram.Geometry
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The Gaussian heat kernel of Euclidean three-space

The kernel is `g_s(x) = (4 π s)^(-3/2) exp (-‖x‖² / (4 s))`. This file proves that it is a
positive even bounded continuous function of integral one, that `g_s * g_s = g_(2 s)`, and that
convolution with `g_s` multiplies the plane wave of frequency `ξ` by `exp (-4 π² s ‖ξ‖²)`.
-/

noncomputable section
namespace HearingTetrahedra.HeatTrace

open TetraGram MeasureTheory
open scoped Real RealInnerProductSpace

/-- The Gaussian heat kernel `(4 π s)^(-3/2) exp (-‖x‖² / (4 s))` of Euclidean three-space. -/
def gaussian (s : ℝ) (x : Point) : ℝ :=
  (4 * π * s) ^ (-(3 / 2) : ℝ) * Real.exp (-‖x‖ ^ 2 / (4 * s))

/-- The heat kernel is positive. -/
theorem gaussian_pos {s : ℝ} (hs : 0 < s) (x : Point) : 0 < gaussian s x := by
  unfold gaussian
  positivity

/-- The heat kernel is even. -/
theorem gaussian_neg (s : ℝ) (x : Point) : gaussian s (-x) = gaussian s x := by
  simp only [gaussian, norm_neg]

/-- The heat kernel is symmetric in its two space variables. -/
theorem gaussian_sub_comm (s : ℝ) (x y : Point) : gaussian s (x - y) = gaussian s (y - x) := by
  rw [← gaussian_neg, neg_sub]

/-- The heat kernel is continuous. -/
theorem continuous_gaussian (s : ℝ) : Continuous (gaussian s) := by
  unfold gaussian
  fun_prop

/-- The heat kernel is bounded by its value at the origin. -/
theorem gaussian_le {s : ℝ} (hs : 0 < s) (x : Point) :
    gaussian s x ≤ (4 * π * s) ^ (-(3 / 2) : ℝ) := by
  unfold gaussian
  have h : Real.exp (-‖x‖ ^ 2 / (4 * s)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    exact neg_nonpos.mpr (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_one _)

/-- The integral of a Gaussian of exponent `b` on Euclidean three-space. -/
theorem integral_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ v : Point, Real.exp (-b * ‖v‖ ^ 2) = (π / b) ^ (3 / 2 : ℝ) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Point) hb
  rw [finrank_euclideanSpace_fin] at h
  exact_mod_cast h

/-- The heat kernel has integral one. -/
theorem integral_gaussian_eq_one {s : ℝ} (hs : 0 < s) : ∫ x : Point, gaussian s x = 1 := by
  have h := integral_exp_neg_mul_sq (b := (4 * s)⁻¹) (by positivity)
  have hc : (fun x : Point => gaussian s x) =
      fun x => (4 * π * s) ^ (-(3 / 2) : ℝ) * Real.exp (-(4 * s)⁻¹ * ‖x‖ ^ 2) := by
    funext x
    rw [gaussian]
    congr 2
    ring
  rw [hc, integral_const_mul, h, show π / (4 * s)⁻¹ = 4 * π * s by field_simp,
    ← Real.rpow_add (by positivity)]
  norm_num

/-- The heat kernel is integrable. -/
theorem integrable_gaussian {s : ℝ} (hs : 0 < s) : Integrable (gaussian s) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_gaussian_eq_one hs]
  exact one_ne_zero

/-- Convolving the heat kernel with itself doubles the time. -/
theorem integral_gaussian_mul_gaussian {s : ℝ} (hs : 0 < s) (x y : Point) :
    ∫ z : Point, gaussian s (x - z) * gaussian s (z - y) = gaussian (2 * s) (x - y) := by
  let m : Point := (2⁻¹ : ℝ) • (x + y)
  have hpar (z : Point) : ‖x - z‖ ^ 2 + ‖z - y‖ ^ 2 = 2 * ‖z - m‖ ^ 2 + ‖x - y‖ ^ 2 / 2 := by
    have h := parallelogram_law_with_norm ℝ (z - m) ((2⁻¹ : ℝ) • (x - y))
    have h1 : z - m + (2⁻¹ : ℝ) • (x - y) = z - y := by simp only [m]; module
    have h2 : z - m - (2⁻¹ : ℝ) • (x - y) = -(x - z) := by simp only [m]; module
    rw [h1, h2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at h
    linarith
  have hfun (z : Point) : gaussian s (x - z) * gaussian s (z - y) =
      ((4 * π * s) ^ (-(3 / 2) : ℝ) * (4 * π * s) ^ (-(3 / 2) : ℝ) *
        Real.exp (-‖x - y‖ ^ 2 / (4 * (2 * s)))) * Real.exp (-(2 * s)⁻¹ * ‖z - m‖ ^ 2) := by
    have he : -‖x - z‖ ^ 2 / (4 * s) + -‖z - y‖ ^ 2 / (4 * s) =
        -‖x - y‖ ^ 2 / (4 * (2 * s)) + -(2 * s)⁻¹ * ‖z - m‖ ^ 2 := by
      have h := hpar z
      have hsne : s ≠ 0 := hs.ne'
      field_simp
      linarith
    calc _ = (4 * π * s) ^ (-(3 / 2) : ℝ) * (4 * π * s) ^ (-(3 / 2) : ℝ) *
          (Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * Real.exp (-‖z - y‖ ^ 2 / (4 * s))) := by
            simp only [gaussian]; ring
      _ = _ := by rw [← Real.exp_add, he, Real.exp_add]; ring
  simp only [hfun]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun z : Point => Real.exp (-(2 * s)⁻¹ * ‖z‖ ^ 2)) m,
    integral_exp_neg_mul_sq (by positivity), gaussian]
  have hA : (0 : ℝ) < 4 * π * s := by positivity
  have h1 : π / (2 * s)⁻¹ = (4 * π * s) * 2⁻¹ := by field_simp; norm_num
  have h2 : 4 * π * (2 * s) = (4 * π * s) * 2 := by ring
  have h3 : (4 * π * s) ^ (-(3 / 2) : ℝ) * (4 * π * s) ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hA]; norm_num
  rw [h1, h2, Real.mul_rpow hA.le (by norm_num), Real.mul_rpow hA.le (by norm_num),
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  linear_combination ((4 * π * s) ^ (-(3 / 2) : ℝ) * 2 ^ (-(3 / 2) : ℝ) *
    Real.exp (-‖x - y‖ ^ 2 / (4 * (2 * s)))) * h3

/-- Convolution with the heat kernel multiplies the plane wave of frequency `ξ` by
`exp (-4 π² s ‖ξ‖²)`. -/
theorem integral_gaussian_mul_planeWave {s : ℝ} (hs : 0 < s) (x ξ : Point) :
    ∫ y : Point, (gaussian s (x - y) : ℂ) * Complex.exp (2 * π * Complex.I * ⟪ξ, y⟫) =
      Complex.exp (2 * π * Complex.I * ⟪ξ, x⟫) *
        (Real.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2) * s) : ℂ) := by
  have hb : 0 < (((4 * s)⁻¹ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Point) hb
    (-(2 * π * Complex.I)) ξ
  have h0 := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := Point) hb
  rw [← h0] at h1
  have hg (v : Point) : (gaussian s v : ℂ) = (((4 * π * s) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) *
      Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * ‖v‖ ^ 2) := by
    rw [gaussian, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have hone : (((4 * π * s) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) *
      ∫ v : Point, Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * ‖v‖ ^ 2) = 1 := by
    rw [← integral_const_mul]
    simp only [← hg]
    rw [integral_complex_ofReal, integral_gaussian_eq_one hs, Complex.ofReal_one]
  rw [← integral_sub_left_eq_self _ (volume : Measure Point) x]
  have hfun (v : Point) : (gaussian s (x - (x - v)) : ℂ) *
      Complex.exp (2 * π * Complex.I * ⟪ξ, x - v⟫) =
      (Complex.exp (2 * π * Complex.I * ⟪ξ, x⟫) * (((4 * π * s) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ)) *
        Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * ‖v‖ ^ 2 + -(2 * π * Complex.I) * ⟪ξ, v⟫) := by
    rw [sub_sub_cancel, hg, inner_sub_right, Complex.ofReal_sub, mul_sub, sub_eq_add_neg,
      Complex.exp_add, Complex.exp_add]
    ring_nf
  simp only [hfun]
  rw [integral_const_mul, h1]
  have hexp : (-(2 * π * Complex.I)) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (4 * (((4 * s)⁻¹ : ℝ) : ℂ)) =
      ((-(4 * π ^ 2 * ‖ξ‖ ^ 2) * s : ℝ) : ℂ) := by
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  rw [hexp, ← Complex.ofReal_exp]
  linear_combination (Complex.exp (2 * π * Complex.I * ⟪ξ, x⟫) *
    (Real.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2) * s) : ℂ)) * hone

end HearingTetrahedra.HeatTrace
