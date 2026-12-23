import HearingTetrahedra.Wave.RowEvaluation.EndLink
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkFront

/-!
# The numerator of a front across the hyperplane of its pole

The sum of the two azimuths of a front is a pole of the angular kernel. The numerator is the
density times the coordinate across the hyperplane of the pole. Its derivative across the
hyperplane is, up to the radial factor, the regular term of the other angle minus the finite
part of the kernel at the pole. The two sides of the hyperplane have the same regular term, and
the average of the singular terms tends to the finite part.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The finite part of the angular kernel at a simple pole. -/
def polePart (ν : ℝ) : ℝ :=
  -ν * Real.sin (Real.pi * ν) / (2 * Real.pi) * Real.cos (Real.pi * ν) /
    (2 * (1 - Real.cos (Real.pi * ν) ^ 2))

/-- **The finite part at a pole.** The sum of the kernel at symmetric distances from a pole tends to
twice the finite part. -/
theorem tendsto_angularKernel_symm {ν θ : ℝ} (hν : ν ≠ 0) (hsin : Real.sin (Real.pi * ν) ≠ 0)
    (hθ : Real.cos (ν * θ) = Real.cos (Real.pi * ν)) :
    Tendsto (fun x => angularKernel ν (θ + x) + angularKernel ν (θ - x)) (𝓝[≠] 0)
      (𝓝 (2 * polePart ν)) := by
  let C := Real.cos (Real.pi * ν)
  let S := Real.sin (ν * θ)
  let e := -ν * Real.sin (Real.pi * ν) / (2 * Real.pi)
  let m : ℝ → ℝ := fun x => 1 - Real.cos (ν * x)
  have hS : S ^ 2 = 1 - C ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (ν * θ)
    rw [hθ] at h1
    simp only [S, C]
    linarith
  have hC : 1 - C ^ 2 ≠ 0 := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * ν)
    have h2 : 1 - C ^ 2 = Real.sin (Real.pi * ν) ^ 2 := by simp only [C]; linarith
    rw [h2]
    exact pow_ne_zero 2 hsin
  have hm : Continuous m := by fun_prop
  have hm0 : m 0 = 0 := by simp [m]
  let q : ℝ → ℝ := fun x => C ^ 2 * m x - (1 - C ^ 2) * (2 - m x)
  have hq : Continuous q := by fun_prop
  have hq0 : q 0 = -(2 * (1 - C ^ 2)) := by simp only [q, hm0]; ring
  have hq0' : q 0 ≠ 0 := by rw [hq0]; exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hC)
  have hlim : Tendsto (fun x => -(2 * C * e) / q x) (𝓝[≠] 0) (𝓝 (2 * polePart ν)) := by
    have h1 : Tendsto (fun x => -(2 * C * e) / q x) (𝓝 0) (𝓝 (-(2 * C * e) / q 0)) :=
      (continuousAt_const.div hq.continuousAt hq0').tendsto
    have h2 : -(2 * C * e) / q 0 = 2 * polePart ν := by
      rw [hq0, polePart]
      change _ = 2 * (e * C / (2 * (1 - C ^ 2)))
      field_simp
    rw [← h2]
    exact h1.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), m x ≠ 0 := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), |ν * x| < 2 * Real.pi := by
      have h2 : Continuous fun x : ℝ => |ν * x| := by fun_prop
      exact h2.continuousAt.eventually_lt continuousAt_const (by simpa using Real.pi_pos)
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h2 h3 h4
    have h5 : Real.cos (ν * x) = 1 := by simp only [m] at h4; linarith
    have h6 := (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.mp h2).1 (abs_lt.mp h2).2).mp h5
    exact h3 ((mul_eq_zero.mp h6).resolve_left hν)
  filter_upwards [hne, (hq.continuousAt.eventually_ne hq0').filter_mono nhdsWithin_le_nhds]
    with x h1 h2
  have h3 : Real.sin (ν * x) ^ 2 = m x * (2 - m x) := by
    have := Real.sin_sq_add_cos_sq (ν * x)
    simp only [m]
    linear_combination this
  have h4 : Real.cos (ν * (θ + x)) - C = -(C * m x) - S * Real.sin (ν * x) := by
    rw [mul_add, Real.cos_add, hθ]
    simp only [m, C, S]
    ring
  have h5 : Real.cos (ν * (θ - x)) - C = -(C * m x) + S * Real.sin (ν * x) := by
    rw [mul_sub, Real.cos_sub, hθ]
    simp only [m, C, S]
    ring
  have h6 : (-(C * m x) - S * Real.sin (ν * x)) * (-(C * m x) + S * Real.sin (ν * x)) =
      m x * q x := by
    simp only [q]
    linear_combination (-(S ^ 2)) * h3 - m x * (2 - m x) * hS
  have h7 : (-(C * m x) - S * Real.sin (ν * x)) * (-(C * m x) + S * Real.sin (ν * x)) ≠ 0 := by
    rw [h6]
    exact mul_ne_zero h1 h2
  have h8 := left_ne_zero_of_mul h7
  have h9 := right_ne_zero_of_mul h7
  change _ = e / (Real.cos (ν * (θ + x)) - C) + e / (Real.cos (ν * (θ - x)) - C)
  rw [h4, h5, div_add_div _ _ h8 h9, h6]
  field_simp
  ring

/-- The tangent of the angle between a direction and the radial plane determines the component. -/
theorem angularTangent_injOn {η y y' : ℝ} (h : 0 < 1 - η ^ 2 - y ^ 2)
    (h' : 0 < 1 - η ^ 2 - y' ^ 2) (he : y / radialCosine η y = y' / radialCosine η y') :
    y = y' := by
  have r := Real.sqrt_pos.mpr h
  have r' := Real.sqrt_pos.mpr h'
  have q := Real.sq_sqrt h.le
  have q' := Real.sq_sqrt h'.le
  rw [radialCosine, radialCosine, div_eq_div_iff r.ne' r'.ne'] at he
  have h1 : y ^ 2 * (1 - η ^ 2 - y' ^ 2) = y' ^ 2 * (1 - η ^ 2 - y ^ 2) := by
    rw [← q, ← q', ← mul_pow, ← mul_pow, he]
  have h2 : y ^ 2 = y' ^ 2 := by
    have h3 : (1 - η ^ 2) * (y ^ 2 - y' ^ 2) = 0 := by linear_combination h1
    have h4 : 1 - η ^ 2 ≠ 0 := by nlinarith [sq_nonneg y]
    linarith [(mul_eq_zero.mp h3).resolve_left h4]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
  · exact h3
  · rw [h3] at he ⊢
    have h4 : y' * (Real.sqrt (1 - η ^ 2 - y' ^ 2) + Real.sqrt (1 - η ^ 2 - (-y') ^ 2)) = 0 := by
      linear_combination -he
    have h5 := (mul_eq_zero.mp h4).resolve_right (by
      rw [h3] at r
      positivity)
    rw [h5, neg_zero]

end HearingTetrahedra.Wave.RowEvaluation
