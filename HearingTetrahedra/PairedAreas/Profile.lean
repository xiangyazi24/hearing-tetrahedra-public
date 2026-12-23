import HearingTetrahedra.PairedAreas.Trigonometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The angular profile of the heat edge coefficient

Put `x = cos θ` and let `f` be the angular profile. The function `J = (1-x²)f″ - xf′ + f` is
strictly concave. Its derivative and the rescaled curvature `Y = sin³ θ f″` obey
`Y′ = sin θ J′`. The rescaling makes both endpoint values zero.
-/

noncomputable section

namespace HearingTetrahedra.PairedAreas

open Real Set

/-- The edge contribution after dividing out the area product and the common scale. -/
def edgeProfile (x : ℝ) : ℝ :=
  sin (arccos x) * ((π ^ 2 - arccos x ^ 2) / arccos x)

/-- Positive sine of the angle whose cosine is x. -/
def arcSine (x : ℝ) : ℝ := sin (arccos x)

/-- The sine minus the angle times its cosine. -/
def arcDifference (x : ℝ) : ℝ := arcSine x - x * arccos x

/-- First derivative of the heat profile with respect to the cosine. -/
def edgeSlope (x : ℝ) : ℝ :=
  1 + x * arccos x / arcSine x + π ^ 2 * arcDifference x / (arccos x ^ 2 * arcSine x)

/-- The heat profile plus its second derivative in angle coordinates. -/
def angularSum (x : ℝ) : ℝ := 2 * π ^ 2 * arcDifference x / arccos x ^ 3 - 2 * x

/-- Second derivative of the heat profile with respect to the cosine. -/
def edgeCurvature (x : ℝ) : ℝ :=
  (angularSum x + x * edgeSlope x - edgeProfile x) / arcSine x ^ 2

/-- The cosine derivative of the angular sum. -/
def angularRate (x : ℝ) : ℝ :=
  2 * π ^ 2 * (3 * arcDifference x - arccos x ^ 2 * arcSine x) /
    (arccos x ^ 4 * arcSine x) - 2

variable {x : ℝ}

/-- The sine is positive in the open cosine interval. -/
theorem arcSine_pos (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < arcSine x :=
  sin_pos_of_pos_of_lt_pi (arccos_pos.mpr hx.2) (arccos_lt_pi.mpr hx.1)

/-- The cosine and the corresponding sine lie on the unit circle. -/
theorem arcSine_sq (hx : x ∈ Ioo (-1 : ℝ) 1) : arcSine x ^ 2 = 1 - x ^ 2 := by
  rw [arcSine, sin_sq, cos_arccos hx.1.le hx.2.le]

/-- In cosine coordinates the angle has derivative minus the cosecant. -/
private theorem angle_deriv (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt arccos (-(1 / arcSine x)) x := by
  rw [arcSine, sin_arccos]
  exact hasDerivAt_arccos hx.1.ne' hx.2.ne

/-- The derivative of the sine in cosine coordinates. -/
theorem arcSine_deriv (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt arcSine (-x / arcSine x) x := by
  refine (angle_deriv hx).sin.congr_deriv ?_
  rw [cos_arccos hx.1.le hx.2.le]
  ring

/-- The first-order terms from the sine and the angle cancel. -/
private theorem arcDifference_deriv (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt arcDifference (-arccos x) x := by
  refine ((arcSine_deriv hx).sub ((hasDerivAt_id' x).mul (angle_deriv hx))).congr_deriv ?_
  ring

/-- Differentiating the edge contribution in cosine coordinates gives the edge slope. -/
theorem edgeProfile_deriv (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt edgeProfile (edgeSlope x) x := by
  have ht := (arccos_pos.mpr hx.2).ne'
  have hs := (arcSine_pos hx).ne'
  have da := angle_deriv hx
  refine ((arcSine_deriv hx).mul (((da.fun_pow 2).const_sub (π ^ 2)).fun_div da ht)).congr_deriv ?_
  unfold edgeSlope arcDifference
  norm_num only [Nat.cast_ofNat, pow_one]
  field_simp
  ring

/-- The angular sum gives the second derivative after changing variables back to the cosine. -/
theorem edgeSlope_deriv (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt edgeSlope (edgeCurvature x) x := by
  have ht := (arccos_pos.mpr hx.2).ne'
  have hs := (arcSine_pos hx).ne'
  have da := angle_deriv hx
  have ds := arcSine_deriv hx
  have dp := (((hasDerivAt_id' x).fun_mul da).fun_div ds hs).const_add 1
  have dq := ((arcDifference_deriv hx).const_mul (π ^ 2)).fun_div ((da.fun_pow 2).fun_mul ds)
    (mul_ne_zero (pow_ne_zero 2 ht) hs)
  refine (dp.add dq).congr_deriv ?_
  unfold edgeCurvature angularSum edgeSlope arcDifference edgeProfile
  change _ = (_ + _ - arcSine x * _) / _
  norm_num only [Nat.cast_ofNat, pow_one]
  field_simp
  ring

/-- The cosine derivative of the angular sum is the indicated rate. -/
theorem angularSum_deriv (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt angularSum (angularRate x) x := by
  have ht := (arccos_pos.mpr hx.2).ne'
  have hs := (arcSine_pos hx).ne'
  have d := ((arcDifference_deriv hx).const_mul (2 * π ^ 2)).fun_div
    ((angle_deriv hx).fun_pow 3) (pow_ne_zero 3 ht)
  refine (d.sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv ?_
  unfold angularRate
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

/-- The angular numerator is positive after expressing the doubled angle by x and its sine. -/
private theorem angular_numerator (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < (5 * arccos x ^ 2 - 12) * arcSine x ^ 2 +
      9 * arccos x * arcSine x * x + 3 * arccos x ^ 2 * x ^ 2 := by
  have h := angular_sign (arccos_pos.mpr hx.2) (arccos_lt_pi.mpr hx.1)
  rw [cos_two_mul, sin_two_mul, cos_arccos hx.1.le hx.2.le] at h
  refine h.trans_eq ?_
  rw [show sin (arccos x) = arcSine x by rfl, arcSine_sq hx]
  ring

/-- Strict concavity of the angular sum in cosine coordinates, in differential form. -/
theorem angularRate_negative_deriv (hx : x ∈ Ioo (-1 : ℝ) 1) : deriv angularRate x < 0 := by
  have ht := arccos_pos.mpr hx.2
  have hs := arcSine_pos hx
  have da := angle_deriv hx
  have ds := arcSine_deriv hx
  have dn := ((arcDifference_deriv hx).const_mul 3).fun_sub ((da.fun_pow 2).fun_mul ds)
  have dd := (da.fun_pow 4).fun_mul ds
  have h := (((dn.const_mul (2 * π ^ 2)).fun_div dd
    (mul_ne_zero (pow_ne_zero 4 ht.ne') hs.ne')).sub_const 2)
  have hd : HasDerivAt angularRate
      (-(2 * π ^ 2) * ((5 * arccos x ^ 2 - 12) * arcSine x ^ 2 +
        9 * arccos x * arcSine x * x + 3 * arccos x ^ 2 * x ^ 2) /
        (arccos x ^ 5 * arcSine x ^ 3)) x := by
    refine h.congr_deriv ?_
    unfold arcDifference
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  rw [hd.deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (angular_numerator hx)) (by positivity)

/-- The rate decreases strictly throughout the cosine interval. -/
theorem angularRate_anti : StrictAntiOn angularRate (Ioo (-1 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ fun _ h =>
    angularRate_negative_deriv (interior_subset h)
  exact fun _ h => (differentiableAt_of_deriv_ne_zero
    (angularRate_negative_deriv h).ne).continuousAt.continuousWithinAt

end HearingTetrahedra.PairedAreas
