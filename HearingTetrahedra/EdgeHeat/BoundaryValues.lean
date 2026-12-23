import HearingTetrahedra.EdgeHeat.Stieltjes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Upper-bank values of the edge heat functions

The Stieltjes calculation in *Both roots of the restricted path–triangle
surface* evaluates the edge functions at `θ = π + i arcosh t`. This module
computes those values and their imaginary parts, including the constants in
*The edge heat distinguishes the two opposite-edge twists*.
-/

noncomputable section

namespace HearingTetrahedra.EdgeHeat

open Real Set
open scoped ComplexConjugate

/-- The entire sinc function, defined as the derivative slope of sine at zero. -/
def angleSinc (θ : ℂ) : ℂ := dslope Complex.sin 0 θ

/-- The entire angle form of the edge heat function. -/
def angleHeat (θ : ℂ) : ℂ := (π : ℂ) ^ 2 * angleSinc θ - θ * Complex.sin θ

/-- The entire sinc has value one at zero. -/
@[simp] theorem angleSinc_zero : angleSinc 0 = 1 := by
  rw [angleSinc, dslope_same, Complex.deriv_sin, Complex.cos_zero]

/-- Away from zero the entire sinc is sine divided by the angle. -/
theorem angleSinc_of_ne {θ : ℂ} (hθ : θ ≠ 0) : angleSinc θ = Complex.sin θ / θ := by
  simp [angleSinc, dslope_of_ne _ hθ, slope, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The entire sinc is complex differentiable everywhere. -/
theorem differentiable_angleSinc : Differentiable ℂ angleSinc := by
  have h : DifferentiableOn ℂ angleSinc Set.univ :=
    (Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ (0 : ℂ)))).mpr
      Complex.differentiable_sin.differentiableOn
  intro θ
  exact differentiableWithinAt_univ.mp (h θ (Set.mem_univ θ))

/-- The entire angle function has the quotient form away from zero. -/
theorem angleHeat_of_ne {θ : ℂ} (hθ : θ ≠ 0) :
    angleHeat θ = Complex.sin θ * ((π : ℂ) ^ 2 / θ - θ) := by
  rw [angleHeat, angleSinc_of_ne hθ]
  field_simp [hθ]

/-- The entire angle heat function is complex differentiable everywhere. -/
theorem differentiable_angleHeat : Differentiable ℂ angleHeat := by
  exact (differentiable_angleSinc.const_mul ((π : ℂ) ^ 2)).sub
    (differentiable_id.mul Complex.differentiable_sin)

/-- The angle heat function is even. -/
theorem angleHeat_neg (θ : ℂ) : angleHeat (-θ) = angleHeat θ := by
  by_cases hθ : θ = 0
  · subst θ
    simp only [neg_zero]
  have hs : angleSinc (-θ) = angleSinc θ := by
    rw [angleSinc_of_ne (neg_ne_zero.mpr hθ), angleSinc_of_ne hθ]
    simp only [Complex.sin_neg]
    field_simp [hθ]
  simp only [angleHeat, hs, Complex.sin_neg]
  ring

/-- The meromorphic Cauchy integrand in angle coordinates. -/
def angleCauchyIntegrand (θ₀ : ℝ) (θ : ℂ) : ℂ :=
  angleHeat θ * Complex.sin θ / ((Real.cos θ₀ : ℂ) - Complex.cos θ) ^ 3

/-- The angle Cauchy integrand is odd under angle negation. -/
theorem angleCauchyIntegrand_neg (θ₀ : ℝ) (θ : ℂ) :
    angleCauchyIntegrand θ₀ (-θ) = -angleCauchyIntegrand θ₀ θ := by
  simp only [angleCauchyIntegrand, angleHeat_neg, Complex.sin_neg, Complex.cos_neg]
  ring

/-- The bank angle with an arbitrary signed real hyperbolic parameter. -/
def boundaryAngle (s : ℝ) : ℂ := (π : ℂ) + (s : ℂ) * Complex.I

/-- The edge heat value with an arbitrary signed hyperbolic parameter. -/
def boundaryEdgeValue (s : ℝ) : ℂ :=
  Complex.sin (boundaryAngle s) * ((π : ℂ) ^ 2 / boundaryAngle s - boundaryAngle s)

/-- The real denominator `cosh s + cos θ₀` on a signed bank. -/
def boundaryCauchyDenominator (θ₀ s : ℝ) : ℝ := Real.cosh s + Real.cos θ₀

/-- The angle Cauchy integrand with an arbitrary signed hyperbolic parameter. -/
def boundaryCauchyValue (θ₀ s : ℝ) : ℂ := angleCauchyIntegrand θ₀ (boundaryAngle s)

/-- The real part of a signed bank angle. -/
@[simp] theorem boundaryAngle_re (s : ℝ) : (boundaryAngle s).re = π := by simp [boundaryAngle]

/-- The imaginary part of a signed bank angle. -/
@[simp] theorem boundaryAngle_im (s : ℝ) : (boundaryAngle s).im = s := by simp [boundaryAngle]

/-- The squared norm of a signed bank angle. -/
@[simp] theorem normSq_boundaryAngle (s : ℝ) :
    Complex.normSq (boundaryAngle s) = π ^ 2 + s ^ 2 := by
  simpa only [boundaryAngle] using Complex.normSq_add_mul_I π s

/-- The real part of `π²` divided by a signed bank angle. -/
@[simp] theorem boundaryAngle_pi_div_re (s : ℝ) :
    ((π : ℂ) ^ 2 / boundaryAngle s).re = π ^ 3 / (π ^ 2 + s ^ 2) := by
  simp [Complex.div_re, ← Complex.ofReal_pow]
  ring

/-- The imaginary part of `π²` divided by a signed bank angle. -/
@[simp] theorem boundaryAngle_pi_div_im (s : ℝ) :
    ((π : ℂ) ^ 2 / boundaryAngle s).im = -π ^ 2 * s / (π ^ 2 + s ^ 2) := by
  simp [Complex.div_im, ← Complex.ofReal_pow]
  rw [neg_div]

/-- The sine of a signed bank angle. -/
theorem sin_boundaryAngle (s : ℝ) :
    Complex.sin (boundaryAngle s) = -(Real.sinh s : ℂ) * Complex.I := by
  simp [boundaryAngle, Complex.sin_add, Complex.sin_mul_I, Complex.ofReal_sinh]

/-- The real part of a signed bank sine is zero. -/
@[simp] theorem sin_boundaryAngle_re (s : ℝ) : (Complex.sin (boundaryAngle s)).re = 0 := by
  rw [sin_boundaryAngle]
  simp

/-- The imaginary part of a signed bank sine is minus hyperbolic sine. -/
@[simp] theorem sin_boundaryAngle_im (s : ℝ) : (Complex.sin (boundaryAngle s)).im = -Real.sinh s := by
  rw [sin_boundaryAngle]
  simp [Complex.sinh_ofReal_re]

/-- The cosine of a signed bank angle. -/
theorem cos_boundaryAngle (s : ℝ) :
    Complex.cos (boundaryAngle s) = -(Real.cosh s : ℂ) := by
  simp [boundaryAngle, Complex.cos_add, Complex.cos_mul_I, Complex.ofReal_cosh]

/-- The real part of a signed bank edge value. -/
theorem boundaryEdgeValue_re (s : ℝ) :
    (boundaryEdgeValue s).re = -Real.sinh s * s * (s ^ 2 + 2 * π ^ 2) / (π ^ 2 + s ^ 2) := by
  simp only [boundaryEdgeValue]
  rw [Complex.mul_re, Complex.sub_re, Complex.sub_im, boundaryAngle_pi_div_re,
    boundaryAngle_pi_div_im, sin_boundaryAngle_re, sin_boundaryAngle_im,
    boundaryAngle_re, boundaryAngle_im]
  field_simp [show π ^ 2 + s ^ 2 ≠ 0 by positivity]
  ring

/-- The imaginary part of a signed bank edge value. -/
theorem boundaryEdgeValue_im (s : ℝ) :
    (boundaryEdgeValue s).im = π * Real.sinh s * s ^ 2 / (π ^ 2 + s ^ 2) := by
  simp only [boundaryEdgeValue]
  rw [Complex.mul_im, Complex.sub_re, Complex.sub_im, boundaryAngle_pi_div_re,
    boundaryAngle_pi_div_im, sin_boundaryAngle_re, sin_boundaryAngle_im,
    boundaryAngle_re, boundaryAngle_im]
  field_simp [show π ^ 2 + s ^ 2 ≠ 0 by positivity]
  ring

/-- The signed bank denominator is positive for an interior angle. -/
theorem boundaryCauchyDenominator_pos {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo 0 π) (s : ℝ) :
    0 < boundaryCauchyDenominator θ₀ s := by
  have hc : Real.cos π < Real.cos θ₀ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (x := θ₀) (y := π) hθ.1.le le_rfl hθ.2
  rw [Real.cos_pi] at hc
  have hct : 1 ≤ Real.cosh s := Real.one_le_cosh s
  unfold boundaryCauchyDenominator
  linarith

/-- The signed bank Cauchy value in terms of the edge value and real denominator. -/
theorem boundaryCauchyValue_eq (θ₀ s : ℝ) :
    boundaryCauchyValue θ₀ s =
      boundaryEdgeValue s * (-(Real.sinh s : ℂ) * Complex.I) /
        (boundaryCauchyDenominator θ₀ s : ℂ) ^ 3 := by
  have hd : (Real.cos θ₀ : ℂ) - Complex.cos (boundaryAngle s) =
      (boundaryCauchyDenominator θ₀ s : ℂ) := by
    rw [cos_boundaryAngle]
    unfold boundaryCauchyDenominator
    push_cast
    ring
  unfold boundaryCauchyValue angleCauchyIntegrand
  rw [angleHeat_of_ne (by
    intro h
    have hr := congrArg Complex.re h
    simp only [boundaryAngle_re, Complex.zero_re] at hr
    exact pi_ne_zero hr), sin_boundaryAngle, hd]
  unfold boundaryEdgeValue
  rw [sin_boundaryAngle]

/-- The real part of a signed bank Cauchy value. -/
theorem boundaryCauchyValue_re {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo 0 π) (s : ℝ) :
    (boundaryCauchyValue θ₀ s).re =
      π * Real.sinh s ^ 2 * s ^ 2 /
        ((π ^ 2 + s ^ 2) * boundaryCauchyDenominator θ₀ s ^ 3) := by
  rw [boundaryCauchyValue_eq]
  simp [Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im, boundaryEdgeValue_re,
    boundaryEdgeValue_im, Complex.sinh_ofReal_re, ← Complex.ofReal_pow]
  field_simp [show π ^ 2 + s ^ 2 ≠ 0 by positivity,
    (boundaryCauchyDenominator_pos hθ s).ne']

/-- The real bank projection is even in the signed parameter. -/
theorem boundaryCauchyValue_re_neg {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo 0 π) (s : ℝ) :
    (boundaryCauchyValue θ₀ (-s)).re = (boundaryCauchyValue θ₀ s).re := by
  rw [boundaryCauchyValue_re hθ, boundaryCauchyValue_re hθ]
  simp only [Real.sinh_neg, Real.cosh_neg, boundaryCauchyDenominator]
  ring

end HearingTetrahedra.EdgeHeat
