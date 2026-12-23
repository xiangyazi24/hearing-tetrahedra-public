import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angular curvature of the opposite-edge kernel

The coplanar inequality follows from strict concavity in the cosine variable. Its second
derivative has a negative factor times the angular expression below. We prove its sign by
differentiating up to order four.
-/

noncomputable section

namespace HearingTetrahedra.PairedAreas

open Real Set

/-- A function vanishing at zero with positive derivative in the open
interval is positive at the right endpoint. -/
private theorem positive_from_origin {f g : ℝ → ℝ} {b : ℝ}
    (d : ∀ x, HasDerivAt f (g x) x) (hz : f 0 = 0) (hb : 0 < b)
    (hp : ∀ x, 0 < x → x < b → 0 < g x) : 0 < f b := by
  have hm : StrictMonoOn f (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (d x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(d x).deriv]
    exact hp x hx.1 hx.2
  rw [← hz]
  exact hm (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb

/-- The sine remainder controlling the fourth derivative. -/
private def sineRemainder (x : ℝ) : ℝ := sin (2 * x) - 2 * x * cos (2 * x)

/-- The sine remainder grows while the doubled angle lies in the upper half-circle. -/
private theorem sineRemainder_deriv (x : ℝ) :
    HasDerivAt sineRemainder (4 * x * sin (2 * x)) x := by
  have d := (hasDerivAt_id' x).const_mul 2
  refine (d.sin.sub (d.mul d.cos)).congr_deriv ?_
  ring

/-- The sine remainder is positive up to the right angle. -/
private theorem sineRemainder_pos {x : ℝ} (hx : 0 < x) (hu : x ≤ π / 2) :
    0 < sineRemainder x := by
  refine positive_from_origin (g := fun t => 4 * t * sin (2 * t))
    sineRemainder_deriv (by norm_num [sineRemainder]) hx ?_
  intro t ht hl
  exact mul_pos (mul_pos (by norm_num) ht)
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- The numerator after removing the negative curvature factor. -/
private def angularValue (t : ℝ) : ℝ :=
  4 * t ^ 2 - 6 + (6 - t ^ 2) * cos (2 * t) + (9 * t / 2) * sin (2 * t)

/-- The first derivative of the angular numerator. -/
private def angularSlope (t : ℝ) : ℝ :=
  8 * t + 7 * t * cos (2 * t) + (2 * t ^ 2 - 15 / 2) * sin (2 * t)

/-- The second derivative of the angular numerator. -/
private def angularCurvature (t : ℝ) : ℝ :=
  8 + (4 * t ^ 2 - 8) * cos (2 * t) - 10 * t * sin (2 * t)

/-- The third derivative of the angular numerator. -/
private def angularThird (t : ℝ) : ℝ :=
  -12 * t * cos (2 * t) + (6 - 8 * t ^ 2) * sin (2 * t)

/-- Differentiation of the angular numerator. -/
private theorem angularValue_deriv (x : ℝ) :
    HasDerivAt angularValue (angularSlope x) x := by
  have d := hasDerivAt_id' x
  have q := d.fun_pow 2
  have e := d.const_mul 2
  refine (((((q.const_mul 4).sub_const 6).add ((q.const_sub 6).mul e.cos))).add
    (((d.const_mul 9).div_const 2).mul e.sin)).congr_deriv ?_
  unfold angularSlope
  ring

/-- Differentiation of the first derivative. -/
private theorem angularSlope_deriv (x : ℝ) :
    HasDerivAt angularSlope (angularCurvature x) x := by
  have d := hasDerivAt_id' x
  have e := d.const_mul 2
  refine (((d.const_mul 8).add ((d.const_mul 7).mul e.cos)).add
    ((((d.fun_pow 2).const_mul 2).sub_const (15 / 2)).mul e.sin)).congr_deriv ?_
  unfold angularCurvature
  ring

/-- Differentiation of the second derivative. -/
private theorem angularCurvature_deriv (x : ℝ) :
    HasDerivAt angularCurvature (angularThird x) x := by
  have d := hasDerivAt_id' x
  have e := d.const_mul 2
  have p := (((d.fun_pow 2).const_mul 4).sub_const 8).mul e.cos
  refine ((p.const_add 8).sub ((d.const_mul 10).mul e.sin)).congr_deriv ?_
  unfold angularThird
  ring

/-- The fourth derivative is a positive multiple of the sine remainder
at every positive angle. -/
private theorem angularThird_deriv (x : ℝ) :
    HasDerivAt angularThird (8 * x * sineRemainder x) x := by
  have d := hasDerivAt_id' x
  have e := d.const_mul 2
  refine (((d.const_mul (-12)).mul e.cos).add
    ((((d.fun_pow 2).const_mul 8).const_sub 6).mul e.sin)).congr_deriv ?_
  unfold sineRemainder
  ring

/-- The doubled angle has negative sine on the open obtuse interval. -/
private theorem double_sine_neg {t : ℝ} (hl : π / 2 < t) (hu : t < π) :
    sin (2 * t) < 0 := by
  have h := sin_pos_of_pos_of_lt_pi (show 0 < 2 * π - 2 * t by linarith) (by linarith)
  rw [sin_two_pi_sub] at h
  exact neg_pos.mp h

/-- The third derivative is positive up to three quarters of a half-turn.
After a right angle, the signs of both trigonometric terms suffice. -/
private theorem angularThird_pos {t : ℝ} (ht : 0 < t) (hu : t ≤ 3 * π / 4) :
    0 < angularThird t := by
  rcases le_or_gt t (π / 2) with h | h
  · refine positive_from_origin (g := fun x => 8 * x * sineRemainder x)
      angularThird_deriv (by norm_num [angularThird]) ht ?_
    intro x hx hxt
    exact mul_pos (mul_pos (by norm_num) hx) (sineRemainder_pos hx (hxt.le.trans h))
  have hc : cos (2 * t) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hs := double_sine_neg h (by linarith [pi_pos])
  have ht' : 1 < t := by linarith [two_le_pi]
  have hn : 6 - 8 * t ^ 2 < 0 := by nlinarith only [ht', sq_nonneg (t - 1)]
  exact add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos
    (show -12 * t ≤ 0 by linarith) hc) (mul_pos_of_neg_of_neg hn hs)

/-- Beyond three quarters of a half-turn the second derivative is positive
term by term. Before that point it increases from zero. -/
private theorem angularCurvature_pos {t : ℝ} (ht : 0 < t) (hu : t < π) :
    0 < angularCurvature t := by
  rcases le_or_gt t (3 * π / 4) with h | h
  · exact positive_from_origin angularCurvature_deriv (by norm_num [angularCurvature]) ht
      fun _ hx hxt => angularThird_pos hx (hxt.le.trans h)
  have hc : 0 ≤ cos (2 * t) := by
    rw [← cos_two_pi_sub (2 * t)]
    exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hs := double_sine_neg (by linarith [pi_pos]) hu
  have ht' : 3 / 2 < t := by linarith [two_le_pi]
  have hn : 0 ≤ 4 * t ^ 2 - 8 := by nlinarith only [ht', sq_nonneg (t - 3 / 2)]
  have hm := mul_neg_of_pos_of_neg (show 0 < 10 * t by linarith) hs
  unfold angularCurvature
  linarith only [mul_nonneg hn hc, hm]

/-- Strict positivity of the angular numerator in the opposite-edge
inequality for the slide flip, throughout the open half-turn. -/
theorem angular_sign {t : ℝ} (ht : 0 < t) (hp : t < π) :
    0 < 4 * t ^ 2 - 6 + (6 - t ^ 2) * cos (2 * t) + (9 * t / 2) * sin (2 * t) := by
  change 0 < angularValue t
  refine positive_from_origin angularValue_deriv (by norm_num [angularValue]) ht ?_
  intro x hx hxt
  exact positive_from_origin angularSlope_deriv (by norm_num [angularSlope]) hx
    fun _ hy hyx => angularCurvature_pos hy (hyx.trans (hxt.trans hp))

end HearingTetrahedra.PairedAreas
