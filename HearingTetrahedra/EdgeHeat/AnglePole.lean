import HearingTetrahedra.EdgeHeat.AngleStrip
import HearingTetrahedra.EdgeHeat.Cubic

/-!
# Cleared angular poles on the two half-strips

The angular Cauchy integrand has one cubic pole on each half of the angle
strip. Clearing the cosine denominator gives a numerator holomorphic on the
corresponding open half-strip, so the rectangle cubic formula evaluates each
half-contour separately.
-/

noncomputable section

namespace HearingTetrahedra.EdgeHeat

open Complex MeasureTheory Real
open scoped Topology Interval

/-- The numerator remaining after clearing a cosine derivative-slope denominator. -/
def anglePoleNumerator (a θ : ℂ) : ℂ :=
  -angleHeat θ * Complex.sin θ / (dslope Complex.cos a θ) ^ 3

/-- Clearing a simple cosine zero converts the angular integrand to a cubic pole. -/
theorem angleCauchyIntegrand_eq_anglePoleNumerator (theta0 : ℝ) (a θ : ℂ)
    (ha : Complex.cos a = (Real.cos theta0 : ℂ)) (hθ : θ ≠ a)
    (_hs : dslope Complex.cos a θ ≠ 0) :
    angleCauchyIntegrand theta0 θ = anglePoleNumerator a θ / (θ - a) ^ 3 := by
  have hcos : (Real.cos theta0 : ℂ) - Complex.cos θ =
      -(θ - a) * dslope Complex.cos a θ := by
    have h : (θ - a) * ((Complex.cos θ - Complex.cos a) / (θ - a)) =
        Complex.cos θ - Complex.cos a := by
      field_simp [sub_ne_zero.mpr hθ]
    rw [dslope_of_ne _ hθ, slope_def_field, neg_mul, h, ha, neg_sub]
  unfold angleCauchyIntegrand anglePoleNumerator
  rw [hcos, div_div, show (-(θ - a) * dslope Complex.cos a θ) ^ 3 =
    -((dslope Complex.cos a θ) ^ 3 * (θ - a) ^ 3) by ring, div_neg, neg_mul, neg_div]

/-- The cleared numerator is holomorphic wherever the cosine slope is nonzero. -/
theorem differentiableOn_anglePoleNumerator {U : Set ℂ} (hU : IsOpen U) {a : ℂ}
    (ha : a ∈ U) (hs : ∀ θ ∈ U, dslope Complex.cos a θ ≠ 0) :
    DifferentiableOn ℂ (anglePoleNumerator a) U := by
  have hds : DifferentiableOn ℂ (dslope Complex.cos a) U :=
    differentiableOn_dslope_of_isOpen hU ha Complex.differentiable_cos.differentiableOn
  unfold anglePoleNumerator
  exact (differentiable_angleHeat.differentiableOn.neg.mul
    Complex.differentiable_sin.differentiableOn).div (hds.pow 3)
      (fun θ hθ => pow_ne_zero 3 (hs θ hθ))

/-- The right cleared-pole formula on its open angle strip. -/
theorem angleCauchyIntegrand_eq_rightAngleStrip {theta0 : ℝ}
    (htheta0 : theta0 ∈ Set.Ioo 0 Real.pi) {θ : ℂ}
    (hθ : θ ∈ rightAngleStrip theta0) (hne : θ ≠ (theta0 : ℂ)) :
    angleCauchyIntegrand theta0 θ =
      anglePoleNumerator (theta0 : ℂ) θ / (θ - (theta0 : ℂ)) ^ 3 :=
  angleCauchyIntegrand_eq_anglePoleNumerator theta0 _ _ (by simp) hne
    (dslope_cos_ne_zero_rightAngleStrip htheta0 hθ)

/-- The left cleared-pole formula on its open angle strip. -/
theorem angleCauchyIntegrand_eq_leftAngleStrip {theta0 : ℝ}
    (htheta0 : theta0 ∈ Set.Ioo 0 Real.pi) {θ : ℂ}
    (hθ : θ ∈ leftAngleStrip theta0) (hne : θ ≠ -(theta0 : ℂ)) :
    angleCauchyIntegrand theta0 θ =
      anglePoleNumerator (-(theta0 : ℂ)) θ / (θ - -(theta0 : ℂ)) ^ 3 :=
  angleCauchyIntegrand_eq_anglePoleNumerator theta0 _ _ (by simp) hne
    (dslope_cos_ne_zero_leftAngleStrip htheta0 hθ)

/-- The base angle lies in the right angle strip. -/
theorem realAngle_mem_rightAngleStrip {theta0 : ℝ} (htheta0 : theta0 ∈ Set.Ioo 0 Real.pi) :
    (theta0 : ℂ) ∈ rightAngleStrip theta0 := by
  change theta0 ∈ Set.Ioo (-theta0 / 2) (2 * Real.pi - theta0)
  constructor <;> linarith [htheta0.1, htheta0.2]

/-- The negative base angle lies in the left angle strip. -/
theorem neg_realAngle_mem_leftAngleStrip {theta0 : ℝ} (htheta0 : theta0 ∈ Set.Ioo 0 Real.pi) :
    -(theta0 : ℂ) ∈ leftAngleStrip theta0 := by
  change -theta0 ∈ Set.Ioo (-2 * Real.pi + theta0) (theta0 / 2)
  constructor <;> linarith [htheta0.1, htheta0.2]

/-- The right half-contour is the second slope of the cleared angular numerator. -/
theorem rectangleBoundary_angleCauchyIntegrand_right {theta0 : ℝ}
    (htheta0 : theta0 ∈ Set.Ioo 0 Real.pi) (T0 T1 : ℝ) (hT0 : T0 < 0) (hT1 : 0 < T1) :
    rectangleBoundary 0 Real.pi T0 T1 (angleCauchyIntegrand theta0) =
      2 * Real.pi * Complex.I * secondSlope (anglePoleNumerator (theta0 : ℂ)) (theta0 : ℂ) := by
  have hsub := rightRectangle_subset_rightAngleStrip htheta0 T0 T1
  have hQ := differentiableOn_anglePoleNumerator (isOpen_rightAngleStrip theta0)
    (realAngle_mem_rightAngleStrip htheta0)
    (fun θ hθ => dslope_cos_ne_zero_rightAngleStrip htheta0 hθ)
  have hσ : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hT : T0 ≤ T1 := hT0.le.trans hT1.le
  have hbot : ∀ x ∈ Set.uIcc 0 Real.pi,
      angleCauchyIntegrand theta0 (x + (T0 : ℂ) * Complex.I) =
        anglePoleNumerator (theta0 : ℂ) (x + (T0 : ℂ) * Complex.I) /
          ((x : ℂ) + (T0 : ℂ) * Complex.I - (theta0 : ℂ)) ^ 3 := by
    intro x hx
    rw [Set.uIcc_of_le hσ] at hx
    apply angleCauchyIntegrand_eq_rightAngleStrip htheta0
    · apply hsub
      rw [Complex.mem_reProdIm]
      exact ⟨by simpa using hx, by simpa using hT⟩
    · intro h
      have hi := congrArg Complex.im h
      simp at hi
      exact hT0.ne hi
  have htop : ∀ x ∈ Set.uIcc 0 Real.pi,
      angleCauchyIntegrand theta0 (x + (T1 : ℂ) * Complex.I) =
        anglePoleNumerator (theta0 : ℂ) (x + (T1 : ℂ) * Complex.I) /
          ((x : ℂ) + (T1 : ℂ) * Complex.I - (theta0 : ℂ)) ^ 3 := by
    intro x hx
    rw [Set.uIcc_of_le hσ] at hx
    apply angleCauchyIntegrand_eq_rightAngleStrip htheta0
    · apply hsub
      rw [Complex.mem_reProdIm]
      exact ⟨by simpa using hx, by simpa using hT⟩
    · intro h
      have hi := congrArg Complex.im h
      simp at hi
      exact hT1.ne' hi
  have hright : ∀ y ∈ Set.uIcc T0 T1,
      angleCauchyIntegrand theta0 ((Real.pi : ℂ) + y * Complex.I) =
        anglePoleNumerator (theta0 : ℂ) ((Real.pi : ℂ) + y * Complex.I) /
          ((Real.pi : ℂ) + y * Complex.I - (theta0 : ℂ)) ^ 3 := by
    intro y hy
    rw [Set.uIcc_of_le hT] at hy
    apply angleCauchyIntegrand_eq_rightAngleStrip htheta0
    · apply hsub
      rw [Complex.mem_reProdIm]
      exact ⟨by simp [Real.pi_pos.le], by simpa using hy⟩
    · intro h
      have hr := congrArg Complex.re h
      simp at hr
      linarith [htheta0.2]
  have hleft : ∀ y ∈ Set.uIcc T0 T1,
      angleCauchyIntegrand theta0 (((0 : ℝ) : ℂ) + y * Complex.I) =
        anglePoleNumerator (theta0 : ℂ) (((0 : ℝ) : ℂ) + y * Complex.I) /
          (((0 : ℝ) : ℂ) + y * Complex.I - (theta0 : ℂ)) ^ 3 := by
    intro y hy
    rw [Set.uIcc_of_le hT] at hy
    apply angleCauchyIntegrand_eq_rightAngleStrip htheta0
    · apply hsub
      rw [Complex.mem_reProdIm]
      exact ⟨by simp [Real.pi_pos.le], by simpa using hy⟩
    · intro h
      have hr := congrArg Complex.re h
      simp at hr
      linarith [htheta0.1]
  calc
    rectangleBoundary 0 Real.pi T0 T1 (angleCauchyIntegrand theta0) =
        rectangleBoundary 0 Real.pi T0 T1
          (fun θ => anglePoleNumerator (theta0 : ℂ) θ / (θ - (theta0 : ℂ)) ^ 3) :=
      rectangleBoundary_congr_sides 0 Real.pi T0 T1 hbot htop hright hleft
    _ = 2 * Real.pi * Complex.I * secondSlope (anglePoleNumerator (theta0 : ℂ)) (theta0 : ℂ) :=
      rectangleBoundary_cubic 0 Real.pi T0 T1 (theta0 : ℂ) (isOpen_rightAngleStrip theta0)
        (realAngle_mem_rightAngleStrip htheta0) hQ hsub (by simpa using htheta0.1)
        (by simpa using htheta0.2) (by simpa using hT0) (by simpa using hT1)

/-- The left half-contour is the second slope of the cleared angular numerator. -/
theorem rectangleBoundary_angleCauchyIntegrand_left {theta0 : ℝ}
    (htheta0 : theta0 ∈ Set.Ioo 0 Real.pi) (T0 T1 : ℝ) (hT0 : T0 < 0) (hT1 : 0 < T1) :
    rectangleBoundary (-Real.pi) 0 T0 T1 (angleCauchyIntegrand theta0) =
      2 * Real.pi * Complex.I * secondSlope (anglePoleNumerator (-(theta0 : ℂ))) (-(theta0 : ℂ)) := by
  have hsub := leftRectangle_subset_leftAngleStrip htheta0 T0 T1
  have hQ := differentiableOn_anglePoleNumerator (isOpen_leftAngleStrip theta0)
    (neg_realAngle_mem_leftAngleStrip htheta0)
    (fun θ hθ => dslope_cos_ne_zero_leftAngleStrip htheta0 hθ)
  have hσ : -Real.pi ≤ (0 : ℝ) := neg_nonpos.mpr Real.pi_pos.le
  have hT : T0 ≤ T1 := hT0.le.trans hT1.le
  have hbot : ∀ x ∈ Set.uIcc (-Real.pi) 0,
      angleCauchyIntegrand theta0 (x + (T0 : ℂ) * Complex.I) =
        anglePoleNumerator (-(theta0 : ℂ)) (x + (T0 : ℂ) * Complex.I) /
          ((x : ℂ) + (T0 : ℂ) * Complex.I - -(theta0 : ℂ)) ^ 3 := by
    intro x hx
    rw [Set.uIcc_of_le hσ] at hx
    apply angleCauchyIntegrand_eq_leftAngleStrip htheta0
    · apply hsub
      rw [Complex.mem_reProdIm]
      exact ⟨by simpa using hx, by simpa using hT⟩
    · intro h
      have hi := congrArg Complex.im h
      simp at hi
      exact hT0.ne hi
  have htop : ∀ x ∈ Set.uIcc (-Real.pi) 0,
      angleCauchyIntegrand theta0 (x + (T1 : ℂ) * Complex.I) =
        anglePoleNumerator (-(theta0 : ℂ)) (x + (T1 : ℂ) * Complex.I) /
          ((x : ℂ) + (T1 : ℂ) * Complex.I - -(theta0 : ℂ)) ^ 3 := by
    intro x hx
    rw [Set.uIcc_of_le hσ] at hx
    apply angleCauchyIntegrand_eq_leftAngleStrip htheta0
    · apply hsub
      rw [Complex.mem_reProdIm]
      exact ⟨by simpa using hx, by simpa using hT⟩
    · intro h
      have hi := congrArg Complex.im h
      simp at hi
      exact hT1.ne' hi
  have hright : ∀ y ∈ Set.uIcc T0 T1,
      angleCauchyIntegrand theta0 (((0 : ℝ) : ℂ) + y * Complex.I) =
        anglePoleNumerator (-(theta0 : ℂ)) (((0 : ℝ) : ℂ) + y * Complex.I) /
          (((0 : ℝ) : ℂ) + y * Complex.I - -(theta0 : ℂ)) ^ 3 := by
    intro y hy
    rw [Set.uIcc_of_le hT] at hy
    apply angleCauchyIntegrand_eq_leftAngleStrip htheta0
    · apply hsub
      rw [Complex.mem_reProdIm]
      exact ⟨by simp [Real.pi_pos.le], by simpa using hy⟩
    · intro h
      have hr := congrArg Complex.re h
      simp at hr
      linarith [htheta0.1]
  have hleft : ∀ y ∈ Set.uIcc T0 T1,
      angleCauchyIntegrand theta0 (((-Real.pi : ℝ) : ℂ) + y * Complex.I) =
        anglePoleNumerator (-(theta0 : ℂ)) (((-Real.pi : ℝ) : ℂ) + y * Complex.I) /
          (((-Real.pi : ℝ) : ℂ) + y * Complex.I - -(theta0 : ℂ)) ^ 3 := by
    intro y hy
    rw [Set.uIcc_of_le hT] at hy
    apply angleCauchyIntegrand_eq_leftAngleStrip htheta0
    · apply hsub
      rw [Complex.mem_reProdIm]
      exact ⟨by simp [Real.pi_pos.le], by simpa using hy⟩
    · intro h
      have hr := congrArg Complex.re h
      simp at hr
      linarith [htheta0.2]
  calc
    rectangleBoundary (-Real.pi) 0 T0 T1 (angleCauchyIntegrand theta0) =
        rectangleBoundary (-Real.pi) 0 T0 T1
          (fun θ => anglePoleNumerator (-(theta0 : ℂ)) θ / (θ - -(theta0 : ℂ)) ^ 3) :=
      rectangleBoundary_congr_sides (-Real.pi) 0 T0 T1 hbot htop hright hleft
    _ = 2 * Real.pi * Complex.I * secondSlope (anglePoleNumerator (-(theta0 : ℂ)))
        (-(theta0 : ℂ)) :=
      rectangleBoundary_cubic (-Real.pi) 0 T0 T1 (-(theta0 : ℂ)) (isOpen_leftAngleStrip theta0)
        (neg_realAngle_mem_leftAngleStrip htheta0) hQ hsub (by simpa using htheta0.2)
        (by simpa using htheta0.1) (by simpa using hT0) (by simpa using hT1)

end HearingTetrahedra.EdgeHeat
