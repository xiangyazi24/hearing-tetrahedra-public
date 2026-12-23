import HearingTetrahedra.PairedAreas.Profile
import Mathlib.Analysis.Convex.Deriv

/-!
# A strict inequality for the mixed derivative of the edge contribution

This proves the inequality for the kernel of the paired areas. For the coplanar boundary, the
symmetric difference is the error of the trapezoid rule for the strictly concave angular sum.
Away from that boundary one adds a positive multiple of the increase of `x f″(x)`. We prove this
last monotonicity by comparison at the two endpoints.
-/

noncomputable section

namespace HearingTetrahedra.PairedAreas

open Real Set Filter
open scoped Topology

/-- The sine remainder after division by the square of the angle. -/
private def remainderRatio (t : ℝ) : ℝ := (sin t - t * cos t) / t ^ 2

/-- A mean value estimate gives the removable value at the origin. -/
private theorem remainder_bound {t : ℝ} (ht : 0 ≤ t) (hp : t ≤ π) :
    0 ≤ remainderRatio t ∧ remainderRatio t ≤ t := by
  rcases ht.eq_or_lt with h | h
  · simp [← h, remainderRatio]
  have hd (x : ℝ) : HasDerivAt (fun y => sin y - y * cos y) (x * sin x) x := by
    refine ((hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x))).congr_deriv ?_
    ring
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope _ (fun z => z * sin z) h
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  simp only [sin_zero, zero_mul, sub_zero] at he
  have hn := sin_pos_of_pos_of_lt_pi hz.1 (hz.2.trans_le hp)
  have hu := mul_le_mul hz.2.le ((sin_le hz.1.le).trans hz.2.le) hn.le ht
  rw [remainderRatio, sq, ← div_div, ← he]
  exact ⟨div_nonneg (mul_nonneg hz.1.le hn.le) ht, (div_le_iff₀ h).mpr hu⟩

/-- The angle remainder is continuous even at the right endpoint of the cosine interval. -/
private theorem remainder_continuous : Continuous (fun x => remainderRatio (arccos x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : arccos x = 0
  · change Tendsto (fun y => remainderRatio (arccos y)) (𝓝 x)
      (𝓝 (remainderRatio (arccos x)))
    rw [h, show remainderRatio 0 = 0 by simp [remainderRatio]]
    have hlim := continuous_arccos.tendsto x
    rw [h] at hlim
    exact squeeze_zero (fun y => (remainder_bound (arccos_nonneg y) (arccos_le_pi y)).1)
      (fun y => (remainder_bound (arccos_nonneg y) (arccos_le_pi y)).2) hlim
  · unfold remainderRatio
    exact ((continuous_sin.comp continuous_arccos).sub
      (continuous_arccos.mul (continuous_cos.comp continuous_arccos))).continuousAt.div
        (continuous_arccos.pow 2).continuousAt (pow_ne_zero 2 h)

/-- The rescaled curvature, written with removable endpoint values. -/
private def scaledCurvature (x : ℝ) : ℝ :=
  let t := arccos x
  π ^ 2 * ((2 * sinc t + x) * remainderRatio t - sinc t * sin t) +
    t * (x ^ 2 + sin t ^ 2) - x * sin t

/-- Rescaling makes the curvature continuous on the closed cosine interval. -/
private theorem scaled_continuous : Continuous scaledCurvature := by
  have hs := continuous_sin.comp continuous_arccos
  have hc := continuous_sinc.comp continuous_arccos
  exact ((continuous_const.mul
    ((((continuous_const.mul hc).add continuous_id).mul remainder_continuous).sub
      (hc.mul hs))).add
        (continuous_arccos.mul ((continuous_id.pow 2).add (hs.pow 2)))).sub
          (continuous_id.mul hs)

/-- The rescaled curvature vanishes at the straight angle. -/
private theorem scaled_left : scaledCurvature (-1) = 0 := by
  simp only [scaledCurvature, arccos_neg_one, remainderRatio, sin_pi, cos_pi,
    sinc_of_ne_zero pi_ne_zero]
  field_simp
  ring

/-- The rescaled curvature vanishes at the zero angle. -/
private theorem scaled_right : scaledCurvature 1 = 0 := by
  simp [scaledCurvature, remainderRatio]

variable {x : ℝ}

/-- Inside the interval the rescaling is multiplication by the cubed sine. -/
private theorem scaled_eq (hx : x ∈ Ioo (-1 : ℝ) 1) :
    scaledCurvature x = arcSine x *
      (angularSum x + x * edgeSlope x - edgeProfile x) := by
  have ht := (arccos_pos.mpr hx.2).ne'
  have hs := (arcSine_pos hx).ne'
  simp only [scaledCurvature, remainderRatio, sinc_of_ne_zero ht, cos_arccos hx.1.le hx.2.le,
    angularSum, arcDifference, edgeSlope, edgeProfile, show sin (arccos x) = arcSine x by rfl]
  field_simp
  ring

/-- Differentiating the rescaled curvature cancels the edge slope and curvature terms. -/
private theorem scaled_deriv (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt scaledCurvature (arcSine x * angularRate x) x := by
  have hd := ((angularSum_deriv hx).fun_add
    ((hasDerivAt_id' x).fun_mul (edgeSlope_deriv hx))).fun_sub (edgeProfile_deriv hx)
  refine (((arcSine_deriv hx).fun_mul hd).congr_deriv ?_).congr_of_eventuallyEq ?_
  · have hs := (arcSine_pos hx).ne'
    unfold edgeCurvature
    field_simp
    ring
  · exact (isOpen_Ioo.eventually_mem hx).mono fun _ hy => scaled_eq hy

/-- Comparison function with a fixed angular derivative c. -/
private def comparison (c x : ℝ) : ℝ :=
  scaledCurvature x + c * x * arcSine x ^ 3 / (1 + 2 * x ^ 2)

/-- The comparison function is continuous through the two singular angles. -/
private theorem comparison_continuous (c : ℝ) : Continuous (comparison c) := by
  unfold comparison arcSine
  refine scaled_continuous.add (Continuous.div (by fun_prop) (by fun_prop) ?_)
  intro x
  positivity

/-- The derivative has a definite sign on one side of a point where the rate equals c. -/
private theorem comparison_deriv (hx : x ∈ Ioo (-1 : ℝ) 1) (c : ℝ) :
    HasDerivAt (comparison c)
      (arcSine x * (angularRate x - c + 2 * c * arcSine x ^ 2 / (1 + 2 * x ^ 2) ^ 2)) x := by
  have did := hasDerivAt_id' x
  have dnum := (did.const_mul c).fun_mul ((arcSine_deriv hx).fun_pow 3)
  have dden := ((did.fun_pow 2).const_mul 2).const_add 1
  have hp : 0 < 1 + 2 * x ^ 2 := by positivity
  refine ((scaled_deriv hx).add (dnum.fun_div dden hp.ne')).congr_deriv ?_
  have hs := (arcSine_pos hx).ne'
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  rw [arcSine_sq hx]
  ring

/-- At a nonnegative rate compare to the left endpoint, and at a negative
rate compare to the right endpoint. Both comparisons are strict. -/
private theorem comparison_pos (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < comparison (angularRate x) x := by
  rcases le_or_gt 0 (angularRate x) with h | h
  · have hm : StrictMonoOn (comparison (angularRate x)) (Icc (-1) x) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (comparison_continuous _).continuousOn
      intro y hy
      rw [interior_Icc] at hy
      have hy' : y ∈ Ioo (-1 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
      rw [(comparison_deriv hy' _).deriv]
      exact mul_pos (arcSine_pos hy') (add_pos_of_pos_of_nonneg
        (sub_pos.mpr (angularRate_anti hy' hx hy.2)) (by positivity))
    have he := hm (left_mem_Icc.mpr hx.1.le) (right_mem_Icc.mpr hx.1.le) hx.1
    rwa [show comparison (angularRate x) (-1) = 0 by
      simp [comparison, scaled_left, arcSine]] at he
  · have hm : StrictAntiOn (comparison (angularRate x)) (Icc x 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (comparison_continuous _).continuousOn
      intro y hy
      rw [interior_Icc] at hy
      have hy' : y ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1.trans hy.1, hy.2⟩
      rw [(comparison_deriv hy' _).deriv]
      exact mul_neg_of_pos_of_neg (arcSine_pos hy') (add_neg_of_neg_of_nonpos
        (sub_neg.mpr (angularRate_anti hx hy' hy.1)) (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg two_pos h).le
            (sq_nonneg _)) (sq_nonneg _)))
    have he := hm (left_mem_Icc.mpr hx.2.le) (right_mem_Icc.mpr hx.2.le) hx.2
    rwa [show comparison (angularRate x) 1 = 0 by
      simp [comparison, scaled_right, arcSine]] at he

/-- The derivative of the cosine times the edge curvature is positive. -/
private theorem curvature_product_deriv (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x => x * edgeCurvature x)
      ((1 + 2 * x ^ 2) * comparison (angularRate x) x / arcSine x ^ 5) x := by
  have hs := arcSine_pos hx
  have hp : 0 < 1 + 2 * x ^ 2 := by positivity
  have hd := ((hasDerivAt_id' x).fun_mul (scaled_deriv hx)).fun_div
    ((arcSine_deriv hx).fun_pow 3) (pow_ne_zero 3 hs.ne')
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold comparison
    norm_num only [Nat.cast_ofNat, Nat.reduceSub]
    field_simp
    linear_combination scaledCurvature x * (arcSine_sq hx)
  · filter_upwards [isOpen_Ioo.eventually_mem hx] with y hy
    rw [scaled_eq hy, edgeCurvature]
    have hs' := (arcSine_pos hy).ne'
    field_simp

/-- The function x times the curvature increases strictly on the full cosine interval. -/
theorem curvature_product_increasing :
    StrictMonoOn (fun x => x * edgeCurvature x) (Ioo (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ h =>
    (curvature_product_deriv h).continuousAt.continuousWithinAt) ?_
  intro y hy
  have h := interior_subset hy
  rw [(curvature_product_deriv h).deriv]
  exact div_pos (mul_pos (by positivity) (comparison_pos h)) (pow_pos (arcSine_pos h) _)

/-- A primitive of the angular sum, in cosine coordinates. -/
private def angularPrimitive (x : ℝ) : ℝ :=
  x * edgeProfile x + (1 - x ^ 2) * edgeSlope x

/-- The first derivative of the primitive is the angular sum. -/
private theorem primitive_deriv (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt angularPrimitive (angularSum x) x := by
  have h := hasDerivAt_id' x
  refine ((h.fun_mul (edgeProfile_deriv hx)).add
    (((h.fun_pow 2).const_sub 1).fun_mul (edgeSlope_deriv hx))).congr_deriv ?_
  norm_num only [Nat.cast_ofNat, pow_one]
  unfold edgeCurvature
  rw [← arcSine_sq hx]
  have hs := (arcSine_pos hx).ne'
  field_simp
  ring

/-- Strict concavity in the cosine variable follows from the rate inequality. -/
private theorem angular_concave : StrictConcaveOn ℝ (Ioo (-1 : ℝ) 1) angularSum := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo _ _)
    (fun _ h => (angularSum_deriv h).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioo.interior_eq]
  intro a ha b hb hab
  rw [(angularSum_deriv ha).deriv, (angularSum_deriv hb).deriv]
  exact angularRate_anti ha hb hab

/-- The primitive grows strictly more than predicted by the endpoint trapezoid. -/
private theorem trapezoid_lt {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    (hb : b ∈ Ioo (-1 : ℝ) 1) (hab : a < b) :
    (b - a) / 2 * (angularSum a + angularSum b) <
      angularPrimitive b - angularPrimitive a := by
  let F (z : ℝ) := (b - a) * angularPrimitive z +
    (b - z) ^ 2 / 2 * angularSum a - (z - a) ^ 2 / 2 * angularSum b
  have hd (z : ℝ) (hz : z ∈ Icc a b) : HasDerivAt F
      ((b - a) * angularSum z - (b - z) * angularSum a - (z - a) * angularSum b) z := by
    have h := hasDerivAt_id' z
    have h₁ := ((((h.const_sub b).fun_pow 2).div_const 2).mul_const (angularSum a))
    have h₂ := ((((h.sub_const a).fun_pow 2).div_const 2).mul_const (angularSum b))
    have h₀ := primitive_deriv (show z ∈ Ioo (-1 : ℝ) 1 from
      ⟨ha.1.trans_le hz.1, hz.2.trans_lt hb.2⟩)
    refine (((h₀.const_mul (b - a)).add h₁).sub h₂).congr_deriv ?_
    ring
  have hm : StrictMonoOn F (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun z hz =>
      (hd z hz).continuousAt.continuousWithinAt)
    intro z hz
    rw [interior_Icc] at hz
    rw [(hd z (Ioo_subset_Icc_self hz)).deriv]
    have hs := angular_concave.slope_anti_adjacent ha hb hz.1 hz.2
    rw [div_lt_div_iff₀ (sub_pos.mpr hz.2) (sub_pos.mpr hz.1)] at hs
    linarith only [hs]
  have hg := hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  dsimp only [F] at hg
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hab)).mp
  linarith only [hg]

/-- Mixed axial derivative for normalized axial projections a and b and cosine x. -/
def hessian (a b x : ℝ) : ℝ :=
  a * b * (edgeProfile x - x * edgeSlope x) + edgeSlope x +
    edgeCurvature x * (b - a * x) * (a - b * x)

/-- Isolate the coplanar term and the excess transverse Gram determinant. -/
private theorem hessian_eq (a b : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    hessian a b x = angularPrimitive x + (a * b - x) * angularSum x +
      ((1 - a ^ 2) * (1 - b ^ 2) - (x - a * b) ^ 2) * (x * edgeCurvature x) := by
  have h : (1 - x ^ 2) * edgeCurvature x =
      angularSum x + x * edgeSlope x - edgeProfile x := by
    rw [← arcSine_sq hx, edgeCurvature, mul_div_cancel₀ _ (pow_ne_zero 2 (arcSine_pos hx).ne')]
  unfold hessian angularPrimitive
  linear_combination (a * b - x) * h

/-- A nondegenerate transverse rectangle has a strictly positive difference
of the two mixed axial derivatives under reversal of the transverse dot product. -/
theorem hessian_lt {a b u : ℝ} (hu : 0 < u) (h : u ^ 2 < (1 - a ^ 2) * (1 - b ^ 2))
    (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) :
    hessian a b (a * b - u) < hessian a b (a * b + u) := by
  have h₁ : 0 < 1 - a * b := by nlinarith only [ha, hb, sq_nonneg (a - b)]
  have h₂ : 0 < 1 + a * b := by nlinarith only [ha, hb, sq_nonneg (a + b)]
  have h₃ : u < 1 - a * b := by nlinarith only [h, h₁, hu, sq_nonneg (a - b)]
  have h₄ : u < 1 + a * b := by nlinarith only [h, h₂, hu, sq_nonneg (a + b)]
  have hm : a * b - u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hp : a * b + u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hh : a * b - u < a * b + u := by linarith
  have hq := trapezoid_lt hm hp hh
  have hr := mul_lt_mul_of_pos_left (curvature_product_increasing hm hp hh) (sub_pos.mpr h)
  rw [hessian_eq a b hm, hessian_eq a b hp]
  linarith only [hq, hr]

end HearingTetrahedra.PairedAreas
