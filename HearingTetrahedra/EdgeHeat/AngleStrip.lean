import HearingTetrahedra.EdgeHeat.BoundaryValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Angle strips with nonvanishing cosine slopes

The right and left angle strips contain the vertical rectangles used in the
angle-contour calculation. Their horizontal bounds exclude every non-base point
of the cosine level set through the base angle. Consequently, the derivative
slope of complex cosine from the corresponding real base point is nonzero
throughout each strip, including at the base point itself.
-/

noncomputable section

namespace HearingTetrahedra.EdgeHeat

open Real Set

/-- The open right angle strip with real part between `-theta0 / 2` and
`2 * pi - theta0`. -/
def rightAngleStrip (theta0 : ℝ) : Set ℂ :=
  Complex.re ⁻¹' Set.Ioo (-theta0 / 2) (2 * Real.pi - theta0)

/-- The open left angle strip with real part between `-2 * pi + theta0` and
`theta0 / 2`. -/
def leftAngleStrip (theta0 : ℝ) : Set ℂ :=
  Complex.re ⁻¹' Set.Ioo (-2 * Real.pi + theta0) (theta0 / 2)

/-- The right angle strip is open. -/
theorem isOpen_rightAngleStrip (theta0 : ℝ) : IsOpen (rightAngleStrip theta0) := by
  exact isOpen_Ioo.preimage Complex.continuous_re

/-- The left angle strip is open. -/
theorem isOpen_leftAngleStrip (theta0 : ℝ) : IsOpen (leftAngleStrip theta0) := by
  exact isOpen_Ioo.preimage Complex.continuous_re

/-- For `0 < theta0 < pi`, every closed rectangle with real part in `[0, pi]`
lies in the right angle strip, with no restriction on its vertical bounds. -/
theorem rightRectangle_subset_rightAngleStrip {theta0 : ℝ}
    (htheta0 : theta0 ∈ Set.Ioo 0 Real.pi) (T0 T1 : ℝ) :
    Set.Icc 0 Real.pi ×ℂ Set.Icc T0 T1 ⊆ rightAngleStrip theta0 := by
  intro theta htheta
  rw [Complex.mem_reProdIm] at htheta
  change theta.re ∈ Set.Ioo (-theta0 / 2) (2 * Real.pi - theta0)
  constructor
  · linarith [htheta.1.1, htheta0.1]
  · linarith [htheta.1.2, htheta0.2]

/-- For `0 < theta0 < pi`, every closed rectangle with real part in `[-pi, 0]`
lies in the left angle strip, with no restriction on its vertical bounds. -/
theorem leftRectangle_subset_leftAngleStrip {theta0 : ℝ}
    (htheta0 : theta0 ∈ Set.Ioo 0 Real.pi) (T0 T1 : ℝ) :
    Set.Icc (-Real.pi) 0 ×ℂ Set.Icc T0 T1 ⊆ leftAngleStrip theta0 := by
  intro theta htheta
  rw [Complex.mem_reProdIm] at htheta
  change theta.re ∈ Set.Ioo (-2 * Real.pi + theta0) (theta0 / 2)
  constructor
  · linarith [htheta.1.1, htheta0.2]
  · linarith [htheta.1.2, htheta0.1]

/-- The real part of a complex integer multiple of `2 * pi`. -/
private theorem two_mul_int_mul_pi_re (k : ℤ) :
    ((2 : ℂ) * (k : ℂ) * (Real.pi : ℂ)).re = 2 * (k : ℝ) * Real.pi := by
  simp [Complex.mul_re]

/-- A negative integer multiple of `2 * pi` is at most `-2 * pi`. -/
private theorem two_mul_int_mul_pi_le_of_neg {k : ℤ} (hk : k < 0) :
    2 * (k : ℝ) * Real.pi ≤ -2 * Real.pi := by
  have hk' : k ≤ -1 := by omega
  have hkR : (k : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hk'
  nlinarith [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hkR (by norm_num : (0 : ℝ) ≤ 2)) Real.pi_pos.le]

/-- A positive integer multiple of `2 * pi` is at least `2 * pi`. -/
private theorem two_mul_int_mul_pi_ge_of_pos {k : ℤ} (hk : 0 < k) :
    2 * Real.pi ≤ 2 * (k : ℝ) * Real.pi := by
  have hk' : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
  nlinarith [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hkR (by norm_num : (0 : ℝ) ≤ 2)) Real.pi_pos.le]

/-- The derivative slope of complex cosine based at `(theta0 : ℂ)` is nonzero
on the right angle strip whenever `0 < theta0 < pi`. -/
theorem dslope_cos_ne_zero_rightAngleStrip {theta0 : ℝ}
    (htheta0 : theta0 ∈ Set.Ioo 0 Real.pi) {theta : ℂ}
    (htheta : theta ∈ rightAngleStrip theta0) :
    dslope Complex.cos (theta0 : ℂ) theta ≠ 0 := by
  by_cases hbase : theta = (theta0 : ℂ)
  · subst theta
    rw [dslope_same, Complex.deriv_cos, ← Complex.ofReal_sin]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi htheta0.1 htheta0.2).ne')
  · rw [dslope_of_ne _ hbase, slope_def_field]
    refine div_ne_zero ?_ (sub_ne_zero.mpr hbase)
    intro hcos
    have hc : Complex.cos theta = Complex.cos (theta0 : ℂ) := sub_eq_zero.mp hcos
    change theta.re ∈ Set.Ioo (-theta0 / 2) (2 * Real.pi - theta0) at htheta
    obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.mp hc.symm
    · have hr := congrArg Complex.re hk
      simp only [Complex.add_re, two_mul_int_mul_pi_re, Complex.ofReal_re] at hr
      rcases lt_trichotomy k 0 with hkneg | hkzero | hkpos
      · have hkpi := two_mul_int_mul_pi_le_of_neg hkneg
        nlinarith [hr, hkpi, htheta.1, htheta0.1, htheta0.2, Real.pi_pos]
      · subst k
        apply hbase
        simpa using hk
      · have hkpi := two_mul_int_mul_pi_ge_of_pos hkpos
        nlinarith [hr, hkpi, htheta.2, htheta0.1]
    · have hr := congrArg Complex.re hk
      simp only [Complex.sub_re, two_mul_int_mul_pi_re, Complex.ofReal_re] at hr
      rcases lt_trichotomy k 0 with hkneg | hkzero | hkpos
      · have hkpi := two_mul_int_mul_pi_le_of_neg hkneg
        nlinarith [hr, hkpi, htheta.1, htheta0.1, Real.pi_pos]
      · subst k
        simp only [Int.cast_zero, mul_zero, zero_mul, zero_sub] at hr
        nlinarith [hr, htheta.1, htheta0.1]
      · have hkpi := two_mul_int_mul_pi_ge_of_pos hkpos
        nlinarith [hr, hkpi, htheta.2]

/-- The derivative slope of complex cosine based at `-(theta0 : ℂ)` is nonzero
on the left angle strip whenever `0 < theta0 < pi`. -/
theorem dslope_cos_ne_zero_leftAngleStrip {theta0 : ℝ}
    (htheta0 : theta0 ∈ Set.Ioo 0 Real.pi) {theta : ℂ}
    (htheta : theta ∈ leftAngleStrip theta0) :
    dslope Complex.cos (-(theta0 : ℂ)) theta ≠ 0 := by
  by_cases hbase : theta = -(theta0 : ℂ)
  · subst theta
    rw [dslope_same, Complex.deriv_cos, Complex.sin_neg, ← Complex.ofReal_sin]
    simp only [neg_neg]
    exact Complex.ofReal_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi htheta0.1 htheta0.2).ne'
  · rw [dslope_of_ne _ hbase, slope_def_field]
    refine div_ne_zero ?_ (sub_ne_zero.mpr hbase)
    intro hcos
    have hc : Complex.cos theta = Complex.cos (-(theta0 : ℂ)) := sub_eq_zero.mp hcos
    change theta.re ∈ Set.Ioo (-2 * Real.pi + theta0) (theta0 / 2) at htheta
    obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.mp hc.symm
    · have hr := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.neg_re, two_mul_int_mul_pi_re,
        Complex.ofReal_re] at hr
      rcases lt_trichotomy k 0 with hkneg | hkzero | hkpos
      · have hkpi := two_mul_int_mul_pi_le_of_neg hkneg
        nlinarith [hr, hkpi, htheta.1, htheta0.1]
      · subst k
        apply hbase
        simpa using hk
      · have hkpi := two_mul_int_mul_pi_ge_of_pos hkpos
        nlinarith [hr, hkpi, htheta.2, htheta0.2, Real.pi_pos]
    · have hr := congrArg Complex.re hk
      simp only [Complex.sub_re, Complex.neg_re, two_mul_int_mul_pi_re,
        Complex.ofReal_re] at hr
      rcases lt_trichotomy k 0 with hkneg | hkzero | hkpos
      · have hkpi := two_mul_int_mul_pi_le_of_neg hkneg
        nlinarith [hr, hkpi, htheta.1]
      · subst k
        simp only [Int.cast_zero, mul_zero, zero_mul, zero_sub, neg_neg] at hr
        nlinarith [hr, htheta.2, htheta0.1]
      · have hkpi := two_mul_int_mul_pi_ge_of_pos hkpos
        nlinarith [hr, hkpi, htheta.2, htheta0.1, Real.pi_pos]

end HearingTetrahedra.EdgeHeat
