import HearingTetrahedra.BridgeReading.LineLaw
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Scalar threshold integrals for a drifted exponential maximum

The forward log process has drift minus its half-variance. Write `u` for
half its variance at the observation time. The negative and the positive
drift endpoint laws have densities related by a unit exponential tilt.
This section evaluates the two reflected threshold contributions after
integrating the level, without assuming a large-time equivalent.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal Interval

/-- The variance parameter shared by the two terminal Gaussian laws. -/
def endVar (u : ℝ) : ℝ≥0 := (2 * u).toNNReal

/-- Endpoint densities for opposite unit log tilts. -/
def minusPdf (u x : ℝ) : ℝ := gaussianPDFReal (-u) (endVar u) x
def plusPdf (u x : ℝ) : ℝ := gaussianPDFReal u (endVar u) x

/-- The density with positive drift is the exponential tilt of that with negative drift. -/
theorem plusPdf_eq {u : ℝ} (hu : 0 < u) (x : ℝ) :
    plusPdf u x = exp x * minusPdf u x := by
  unfold plusPdf minusPdf
  simp only [gaussianPDFReal_def, endVar, Real.coe_toNNReal _ (by positivity : 0 ≤ 2*u)]
  have he : -(x-u)^2 / (2*(2*u)) = x + (-(x- -u)^2 / (2*(2*u))) := by
    field_simp
    ; ring
  rw [he, Real.exp_add]
  ring

/-- Spatial reflection interchanges the two endpoint densities. -/
theorem plusPdf_neg (u x : ℝ) : plusPdf u (-x) = minusPdf u x := by
  unfold plusPdf minusPdf
  simp only [gaussianPDFReal_def]
  rw [show (-x-u)^2 = (x- -u)^2 by ring]

/-- Tilting the direct density gives the negative-drift endpoint. -/
theorem drifted_direct {u : ℝ} (hu : 0 < u) (x : ℝ) :
    exp (-x/2-u/4) * gaussianPDFReal 0 (endVar u) x = minusPdf u x := by
  unfold minusPdf
  simp only [gaussianPDFReal_def,endVar,Real.coe_toNNReal _ (by positivity : 0 ≤ 2*u),sub_zero]
  have hx : -x/2-u/4 + (-x^2/(2*(2*u))) = -(x- -u)^2/(2*(2*u)) := by
    field_simp; ring
  rw [← hx,exp_add]
  ring

/-- Tilting the reflected image costs precisely the factor exp(-s).
The tilt is evaluated at the original endpoint, not at its mirror. -/
theorem drifted_image {u : ℝ} (hu : 0 < u) (s x : ℝ) :
    exp (-x/2-u/4) * gaussianPDFReal 0 (endVar u) (2*s-x) =
      exp (-s) * plusPdf u (2*s-x) := by
  unfold plusPdf
  simp only [gaussianPDFReal_def,endVar,Real.coe_toNNReal _ (by positivity : 0 ≤ 2*u),sub_zero]
  have h : -x/2-u/4 + (-(2*s-x)^2/(2*(2*u))) =
      -s + (-(2*s-x-u)^2/(2*(2*u))) := by field_simp; ring
  calc
    _ = (√(2*π*(2*u)))⁻¹ * exp (-x/2-u/4 + (-(2*s-x)^2/(2*(2*u)))) := by
      rw [exp_add]; ring
    _ = _ := by rw [h,exp_add]; ring

/-- Integrating out the independent, exponentially distributed backward maximum
reduces the positive record increment to this scalar payoff. -/
def payoff (h : ℝ) : ℝ := exp h - 1 - h

/-- The exponential-past integral on the only interval where the record can grow. -/
theorem past_integral (h : ℝ) :
    (∫ y in 0..h, (exp h - exp y) * exp (-y)) = payoff h := by
  have hf : ∀ y : ℝ, HasDerivAt (fun z : ℝ => -exp (h-z) - z)
      (exp (h-y)-1) y := by
    intro y
    exact ((((hasDerivAt_id y).const_sub h).exp.neg.sub (hasDerivAt_id y))).congr_deriv
      (by simp only [id_eq]; ring)
  calc
    _ = ∫ y in 0..h, (exp (h-y)-1) := by
      apply intervalIntegral.integral_congr
      intro y _
      show (exp h - exp y) * exp (-y) = exp (h-y) - 1
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, sub_eq_add_neg h y]
    _ = (-exp (h-h)-h) - (-exp (h-0)-0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf y)
        ((by fun_prop : Continuous fun y : ℝ => exp (h-y)-1).intervalIntegrable _ _)
    _ = payoff h := by simp [payoff]; ring

/-- The threshold derivative of the scalar payoff is the layer-cake weight. -/
theorem threshold_integral (h : ℝ) :
    (∫ s in 0..h, (exp s - 1)) = payoff h := by
  rw [intervalIntegral.integral_sub
    (Real.continuous_exp.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_exp, intervalIntegral.integral_const]
  simp [payoff]

/-- The complementary threshold primitive of the reflected image. -/
def imagePayoff (h : ℝ) : ℝ := h + exp (-h) - 1

theorem image_threshold_integral (h : ℝ) :
    (∫ s in 0..h, (1-exp (-s))) = imagePayoff h := by
  have hf : ∀ s : ℝ, HasDerivAt (fun y : ℝ => y + exp (-y)) (1-exp (-s)) s := by
    intro s
    exact ((hasDerivAt_id s).add ((hasDerivAt_id s).neg.exp)).congr_deriv
      (by simp only [id_eq, Pi.neg_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s)
    ((by fun_prop : Continuous fun s : ℝ => 1-exp (-s)).intervalIntegrable _ _)]
  simp [imagePayoff]

/-- Exact cancellation at each positive endpoint after the two level integrals. -/
theorem folded_payoff {u : ℝ} (hu : 0 < u) (x : ℝ) :
    payoff x * minusPdf u x + imagePayoff x * plusPdf u x =
      x * plusPdf u x + (-x) * plusPdf u (-x) := by
  rw [plusPdf_neg, plusPdf_eq hu]
  unfold payoff imagePayoff
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  ; ring

/-- The folded endpoint integral is exactly the positive-drift mean, not just
asymptotic to it. The integration region is the positive half-line. -/
theorem singleton_endpoint_integral {u : ℝ} (hu : 0 < u) :
    (∫ x in Ioi (0 : ℝ), payoff x * minusPdf u x + imagePayoff x * plusPdf u x) = u := by
  let f : ℝ → ℝ := fun x => x * plusPdf u x
  have hv : endVar u ≠ 0 := by
    unfold endVar
    exact ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  have hm : (∫ x, f x) = u := by
    simpa [f, plusPdf, smul_eq_mul, mul_comm] using
      (integral_gaussianReal_eq_integral_smul (μ := u) (f := fun x : ℝ => x) hv).symm.trans
        (integral_id_gaussianReal (μ := u) (v := endVar u))
  have hf : Integrable f := by
    by_contra hn
    rw [integral_undef hn] at hm
    exact hu.ne hm
  have hneg : IntegrableOn (fun x => f (-x)) (Ioi 0) := by
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hf).integrableOn
  calc
    _ = ∫ x in Ioi (0:ℝ), f x + f (-x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      exact fun x _ => folded_payoff hu x
    _ = (∫ x in Ioi (0:ℝ), f x) + ∫ x in Iic (0:ℝ), f x := by
      rw [integral_add hf.integrableOn hneg, integral_comp_neg_Ioi, neg_zero]
    _ = ∫ x, f x := by
      simpa using integral_add_compl (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi hf
    _ = u := hm

/-- The layer-cake identity for arbitrary nonnegative maxima, not just Gaussian ones. -/
theorem payoff_layercake {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {H : Ω → ℝ} (hn : 0 ≤ᵐ[μ] H) (hm : AEMeasurable H μ) :
    (∫⁻ ω, ENNReal.ofReal (payoff (H ω)) ∂μ) =
    ∫⁻ s in Ioi (0:ℝ), μ {ω | s < H ω} * ENNReal.ofReal (exp s-1) := by
  simp_rw [← threshold_integral]
  apply lintegral_comp_eq_lintegral_meas_lt_mul μ hn hm
  · exact fun _ _ =>
      (Real.continuous_exp.sub continuous_const).intervalIntegrable _ _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact sub_nonneg.mpr (by simpa using (Real.exp_le_exp.mpr (show 0 ≤ s from hs.le)))

end HearingTetrahedra.GermFormula.BlockAmplitude

