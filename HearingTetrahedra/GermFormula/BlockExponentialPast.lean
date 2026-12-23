import HearingTetrahedra.GermFormula.BlockMotionMaximum
import Mathlib.Probability.Distributions.Exponential

/-!
# The independent backward level and the scalar two-sided normalization

This file retains the independent backward level in the integral rather
than replacing the whole expectation by a formal payoff. A Gaussian tail
estimate gives the limiting exponential law from the finite-time crossing,
with an explicit error independent of the forward maximum.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Set Filter MeasureTheory ProbabilityTheory BridgeLaw
open scoped ENNReal Topology Interval

/-- Integrating the positive record increment against the exact unit
exponential distribution. -/
theorem exponential_past_record {h : ℝ} (hh : 0 ≤ h) :
    (∫⁻ y, ENNReal.ofReal (exp h-exp y) ∂expMeasure 1) = ENNReal.ofReal (payoff h) := by
  change (∫⁻ y, ENNReal.ofReal (exp h-exp y)
    ∂(volume.withDensity (exponentialPDF 1))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold exponentialPDF; fun_prop)
    (by fun_prop)]
  let f := fun y : ℝ => (exp h-exp y)*exp (-y)
  have hi : IntegrableOn f (Icc 0 h) := (by unfold f; fun_prop : Continuous f).integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 h)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hy.2)) (exp_nonneg _)
  have hp : (∫ y in Icc (0:ℝ) h, f y) = payoff h := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hh]
    exact past_integral h
  calc
    _ = ∫⁻ y in Icc (0:ℝ) h, ENNReal.ofReal (f y) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro y
      simp only [Pi.mul_apply]
      by_cases hy : y ∈ Icc 0 h
      · rw [indicator_of_mem hy, exponentialPDF_of_nonneg hy.1]
        simp only [one_mul]
        unfold f
        rw [ENNReal.ofReal_mul (sub_nonneg.mpr (exp_le_exp.mpr hy.2)),mul_comm]
      · rw [indicator_of_notMem hy]
        by_cases hneg : y < 0
        · rw [exponentialPDF_of_neg hneg,zero_mul]
        · have hy' : h ≤ y := by by_contra! hy'; exact hy ⟨le_of_not_gt hneg,hy'.le⟩
          rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr hy')),mul_zero]
    _ = _ := by rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,hp]

/-- Scalar record with the backward exponential level and the forward motion. No probability law in this statement is an input. -/
theorem independent_record_value {u : ℝ} (hu : 0 < u) :
    (∫⁻ z : BridgeSpace ℝ × ℝ,
      ENNReal.ofReal (exp (motionMax u z.1)-exp z.2)
        ∂((bridgeProb ℝ).prod (expMeasure 1))) = ENNReal.ofReal u := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [lintegral_prod _ (by
    exact (ENNReal.measurable_ofReal.comp
      (((Real.measurable_exp.comp (measurable_motionMax u)).comp measurable_fst).sub
        (Real.measurable_exp.comp measurable_snd))).aemeasurable)]
  simp_rw [exponential_past_record (motionMax_nonneg _ _)]
  exact motionMax_record_payoff hu

private theorem gaussian_deviation (a : ℝ) {u : ℝ} (hu : 0 < u) :
    (gaussianReal a (endVar u)).real {x | u/2 ≤ |x-a|} ≤ 8/u := by
  have h := meas_ge_le_variance_div_sq (μ := gaussianReal a (endVar u))
    (X := fun x:ℝ => x) (memLp_id_gaussianReal' 2 (by norm_num))
    (show 0 < u/2 by positivity)
  rw [integral_id_gaussianReal,variance_fun_id_gaussianReal] at h
  have hv : (endVar u:ℝ) = 2*u := Real.coe_toNNReal _ (by positivity)
  rw [hv,show 2*u/(u/2)^2 = 8/u by field_simp; ring] at h
  simpa [Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ 8/u)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- The two reflected Gaussian tails tend to the unit exponential tail
when the past horizon grows. The same bound covers both endpoints;
there is no interchange with an unbounded record weight. -/
theorem past_tail_error {u b : ℝ} (hu : 0 < u) (hb : 0 < b) (hub : 2*b ≤ u) :
    |(bridgeProb ℝ).real {ω | b < motionMax u ω}-exp (-b)| ≤ 8/u := by
  let P := gaussianReal u (endVar u)
  let M := gaussianReal (-u) (endVar u)
  have hm : M.real (Ioi b) ≤ 8/u := by
    refine le_trans (measureReal_mono ?_) (gaussian_deviation (-u) hu)
    intro x hx
    have := le_abs_self (x- -u)
    have hx' : b < x := hx
    change u/2 ≤ |x- -u|
    linarith
  have hp : P.real (Iic b) ≤ 8/u := by
    refine le_trans (measureReal_mono ?_) (gaussian_deviation u hu)
    intro x hx
    have := neg_le_abs (x-u)
    have hx' : x ≤ b := hx
    change u/2 ≤ |x-u|
    linarith
  have hP : P.real (Ioi b) = 1-P.real (Iic b) := by
    simpa only [compl_Iic] using probReal_compl_eq_one_sub (μ := P) (measurableSet_Iic (a:=b))
  have h := congrArg ENNReal.toReal (motionMax_tail hu hb)
  change (bridgeProb ℝ).real _ = _ at h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exp_nonneg _)] at h
  change (bridgeProb ℝ).real _ = M.real (Ioi b)+exp (-b)*P.real (Ioi b) at h
  rw [h,hP]
  have hpos : 0 ≤ exp (-b)*P.real (Iic b) := mul_nonneg (exp_nonneg _) measureReal_nonneg
  have hle : exp (-b)*P.real (Iic b) ≤ 8/u :=
    (mul_le_of_le_one_left measureReal_nonneg (exp_le_one_iff.mpr (by linarith))).trans hp
  have hm0 : 0 ≤ M.real (Ioi b) := measureReal_nonneg
  apply abs_le.mpr
  constructor <;> nlinarith

/-- Taking arbitrarily long finite past windows gives the requisite tail,
not a renewal approximation. -/
theorem infinite_horizon_tail {b : ℝ} (hb : 0 < b) :
    Tendsto (fun u : ℝ => (bridgeProb ℝ).real {ω | b < motionMax u ω})
      atTop (𝓝 (exp (-b))) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  have hsmall : Tendsto (fun u : ℝ => 8/u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop (2*b),hsmall.eventually (gt_mem_nhds he)] with u hu hs
  rw [Real.dist_eq]
  exact (past_tail_error (by linarith) hb hu).trans_lt hs

end HearingTetrahedra.GermFormula.BlockAmplitude

