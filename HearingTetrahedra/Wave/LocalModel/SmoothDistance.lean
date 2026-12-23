import HearingTetrahedra.TetraGram
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Smooth weights of slope at most one

For a nonempty set `C` and `0 ≤ r` there is a bounded smooth function of slope at most one that
is almost zero on `C` and almost `r` outside the closed `r`-neighborhood of `C`: the truncated
distance, averaged over small balls.
-/

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff Convolution
open HearingTetrahedra.TetraGram hiding volume

namespace HearingTetrahedra.Wave.LocalModel

/-- A smooth substitute for the distance to `C`, truncated at `r`. -/
theorem exists_smooth_distance {C : Set Point} (hC : C.Nonempty) {r ε : ℝ} (hr : 0 ≤ r)
    (hε : 0 < ε) : ∃ φ : Point → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, |φ x| ≤ r + ε) ∧
      (∀ x, ‖fderiv ℝ φ x‖ ≤ 1) ∧ (∀ x ∈ C, φ x ≤ ε) ∧
      ∀ x ∉ Metric.cthickening r C, r - ε ≤ φ x := by
  let d : Point → ℝ := fun x => min (Metric.infDist x C) r
  have hdl : LipschitzWith 1 d := (Metric.lipschitz_infDist_pt C).min_const r
  have hd0 (x : Point) : 0 ≤ d x := le_min Metric.infDist_nonneg hr
  have hdr (x : Point) : d x ≤ r := min_le_right _ _
  let χ : ContDiffBump (0 : Point) := ⟨ε / 2, ε, by positivity, by linarith⟩
  let ρ : Point → ℝ := χ.normed volume
  let φ : Point → ℝ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] d
  have hsm : ContDiff ℝ ∞ φ := χ.hasCompactSupport_normed.contDiff_convolution_left _
    χ.contDiff_normed hdl.continuous.locallyIntegrable
  have hnear (x : Point) : dist (φ x) (d x) ≤ ε := by
    apply χ.dist_normed_convolution_le hdl.continuous.aestronglyMeasurable
    intro y hy
    have h1 := hdl.dist_le_mul y x
    rw [NNReal.coe_one, one_mul] at h1
    exact h1.trans (Metric.mem_ball.mp hy).le
  have hnear' (x : Point) : |φ x - d x| ≤ ε := by
    have h := hnear x
    rwa [Real.dist_eq] at h
  have hi (x : Point) : Integrable fun t => ρ t * d (x - t) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact χ.continuous_normed.mul (hdl.continuous.comp (continuous_const.sub continuous_id))
    · exact χ.hasCompactSupport_normed.mul_right
  have hval (x : Point) : φ x = ∫ t, ρ t * d (x - t) := rfl
  have hlip : LipschitzWith 1 φ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, hval, hval, ← integral_sub (hi x) (hi y)]
    have h1 : ∫ t, ρ t * dist x y = dist x y := by
      rw [integral_mul_const, χ.integral_normed, one_mul]
    rw [← h1]
    refine norm_integral_le_of_norm_le (χ.integrable_normed.mul_const _) (.of_forall fun t => ?_)
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (χ.nonneg_normed t)]
    apply mul_le_mul_of_nonneg_left _ (χ.nonneg_normed t)
    have h2 := hdl.dist_le_mul (x - t) (y - t)
    rwa [NNReal.coe_one, one_mul, dist_sub_right, dist_eq_norm] at h2
  refine ⟨φ, hsm, fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := abs_le.mp (hnear' x)
    rw [abs_le]
    constructor <;> linarith [hd0 x, hdr x]
  · simpa using norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
  · have h1 := abs_le.mp (hnear' x)
    have h2 : d x ≤ 0 := (min_le_left _ _).trans (Metric.infDist_zero_of_mem hx).le
    linarith
  · have h1 := abs_le.mp (hnear' x)
    have h2 : r ≤ Metric.infDist x C := by
      by_contra h
      apply hx
      rw [Metric.mem_cthickening_iff, ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hC)]
      exact ENNReal.ofReal_le_ofReal (not_le.mp h).le
    have h3 : d x = r := min_eq_right h2
    linarith

end HearingTetrahedra.Wave.LocalModel
