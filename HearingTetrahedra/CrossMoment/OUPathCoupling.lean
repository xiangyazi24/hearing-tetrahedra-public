import HearingTetrahedra.CrossMoment.OUPlanarNoise
import HearingTetrahedra.CrossMoment.OUSupMoment

/-! # The Brownian path uses the exact OU grid jump

The standardized increments on the increasing Brownian clock have the
independent tape law. This section identifies their pointwise
transition with the same jump used by the stopped Gaussian grid.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace HearingTetrahedra.CrossMoment.OUPathCoupling
open OUSupMoment OUNoiseLaw OUStopped

/-- The variance identity on a deterministic OU step. -/
theorem clock_delta {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) :
    (↑(ouTime (s+h)-ouTime s):ℝ) =
      Real.exp (2*s)*(Real.exp (2*h)-1)/2 := by
  have hnon (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (Real.exp (2*t)-1)/2 := by
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith))) (by norm_num)
  have hmono : ouTime s ≤ ouTime (s+h) := by
    unfold ouTime
    apply Real.toNNReal_le_toNNReal
    gcongr
    linarith
  rw [NNReal.coe_sub hmono]
  unfold ouTime
  rw [Real.coe_toNNReal _ (hnon _ (by linarith)),Real.coe_toNNReal _ (hnon _ hs),
    show 2*(s+h)=2*s+2*h by ring,Real.exp_add]
  ring

theorem time_strict {s r : ℝ} (hs : 0 ≤ s) (hr : s < r) : ouTime s < ouTime r := by
  have hp : 0 ≤ (Real.exp (2*s)-1)/2 := by
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith))) (by norm_num)
  have hq : 0 ≤ (Real.exp (2*r)-1)/2 := by
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith))) (by norm_num)
  change (Real.toNNReal ((Real.exp (2*s)-1)/2)) < Real.toNNReal ((Real.exp (2*r)-1)/2)
  exact_mod_cast (show (↑(Real.toNNReal ((Real.exp (2*s)-1)/2)):ℝ) <
      ↑(Real.toNNReal ((Real.exp (2*r)-1)/2)) by
    rw [Real.coe_toNNReal _ hp,Real.coe_toNNReal _ hq]
    exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mpr
      (sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith)) 1))

/-- Exact equality of the two positive standard deviations, not merely
a covariance match. -/
theorem deviation_scale {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) :
    Real.exp (-(s+h)) * Real.sqrt 2 *
      Real.sqrt (↑(ouTime (s+h)-ouTime s):ℝ) =
      Real.sqrt (1-Real.exp (-2*h)) := by
  have hd : 0 < (↑(ouTime (s+h)-ouTime s) : ℝ) := by
    rw [clock_delta hs hh]
    exact div_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))) (by norm_num)
  have hp : 0 ≤ 1-Real.exp (-2*h) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),
    Real.sq_sqrt hd.le,Real.sq_sqrt hp,clock_delta hs hh]
  have E : (Real.exp (-(s+h)))^2 * Real.exp (2*s) = Real.exp (-2*h) := by
    rw [pow_two,← Real.exp_add,← Real.exp_add]; congr 1; ring
  have H : Real.exp (-2*h)*Real.exp (2*h) = 1 := by
    rw [← Real.exp_add,show -2*h+2*h = 0 by ring,Real.exp_zero]
  calc
    _ = ((Real.exp (-(s+h)))^2 * Real.exp (2*s))*(Real.exp (2*h)-1) := by ring
    _ = _ := by rw [E,mul_sub,H,mul_one]

/-- Brownian OU path recursion on one time interval. -/
theorem scalar_jump {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (y : ℝ)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (ω : Ω) :
    OUSupMoment.coord B y (s+h) ω =
      Real.exp (-h)*OUSupMoment.coord B y s ω +
      Real.sqrt (1-Real.exp (-2*h)) *
        ((Real.sqrt (↑(ouTime (s+h)-ouTime s):ℝ))⁻¹ *
          (B (ouTime (s+h)) ω-B (ouTime s) ω)) := by
  let d := Real.sqrt (↑(ouTime (s+h)-ouTime s):ℝ)
  have hd : 0 < d := Real.sqrt_pos.mpr (by
    rw [clock_delta hs hh]
    exact div_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))) (by norm_num))
  have hscale := deviation_scale hs hh
  change Real.exp (-(s+h)) * Real.sqrt 2 * d = _ at hscale
  have hE : Real.exp (-h)*Real.exp (-s) = Real.exp (-(s+h)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold OUSupMoment.coord
  rw [← mul_assoc (Real.exp (-h)), hE, ← hscale]
  change _ = Real.exp (-(s+h))*(y+Real.sqrt 2*B (ouTime s) ω) +
    (Real.exp (-(s+h))*Real.sqrt 2*d)*(d⁻¹*(B (ouTime (s+h)) ω-B (ouTime s) ω))
  field_simp [hd.ne']; ring

end HearingTetrahedra.CrossMoment.OUPathCoupling
