import HearingTetrahedra.GermFormula.BlockSingleton

/-!
# Reflection-tail reduction for a scalar maximum

Only the path-to-endpoint identification is an input in
`singleton_of_reflection_tail`. No moment, growth constant, or limit of
expected maxima is assumed. Reflection of a killed Gaussian kernel is
treated at general endpoints in `BlockMirrorLimit`.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Interval

private theorem pay_nonneg (x : ℝ) : 0 ≤ payoff x := by
  unfold payoff
  linarith [Real.add_one_le_exp x]

private theorem img_nonneg (x : ℝ) : 0 ≤ imagePayoff x := by
  unfold imagePayoff
  linarith [Real.add_one_le_exp (-x)]

private lemma tail_meas (μ : Measure ℝ) : Measurable (fun s : ℝ => μ (Ioi s)) :=
  Antitone.measurable (fun _ _ h => measure_mono (Ioi_subset_Ioi h))

private theorem ray_layer {g G : ℝ → ℝ} (μ : Measure ℝ) (hc : Continuous g)
    (hn : ∀ t > (0:ℝ), 0 ≤ g t) (hp : ∀ h : ℝ, (∫ t in 0..h, g t) = G h) :
    (∫⁻ s in Ioi (0:ℝ), μ (Ioi s) * ENNReal.ofReal (g s)) =
    ∫⁻ x, ENNReal.ofReal (G (max x 0)) ∂μ := by
  have h := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (ae_of_all μ fun x : ℝ => le_max_right x 0)
    (show AEMeasurable (fun x : ℝ => max x 0) μ by fun_prop)
    (fun t _ => hc.intervalIntegrable _ _) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hn s hs)
  simp_rw [hp] at h
  rw [h]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs0 : (0:ℝ) < s := hs
  have he : {x : ℝ | s < max x 0} = Ioi s := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_Ioi, lt_max_iff, or_iff_left (not_lt.mpr hs0.le)]
  show μ (Ioi s) * ENNReal.ofReal (g s) = μ {x : ℝ | s < max x 0} * ENNReal.ofReal (g s)
  rw [he]

/-- Sum of the two folded Gaussian payoffs as an equality of expectations; positivity allows us to combine the two densities before
converting to a real integral. -/
theorem folded_gaussian_expectations {u : ℝ} (hu : 0 < u) :
    (∫⁻ x, ENNReal.ofReal (payoff (max x 0)) ∂gaussianReal (-u) (endVar u)) +
    (∫⁻ x, ENNReal.ofReal (imagePayoff (max x 0)) ∂gaussianReal u (endVar u)) =
      ENNReal.ofReal u := by
  have hv : endVar u ≠ 0 := by
    unfold endVar
    exact ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (by unfold payoff; fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (by unfold imagePayoff; fun_prop),
    ← lintegral_add_left (by unfold payoff; fun_prop)]
  let f := fun x : ℝ => payoff x * minusPdf u x + imagePayoff x * plusPdf u x
  have hfe : (∫ x in Ioi (0:ℝ), f x) = u := singleton_endpoint_integral hu
  have hfi : IntegrableOn f (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at hfe
    exact hu.ne hfe
  have hnn (x : ℝ) : 0 ≤ f x := add_nonneg
    (mul_nonneg (pay_nonneg x) (gaussianPDFReal_nonneg _ _ _))
    (mul_nonneg (img_nonneg x) (gaussianPDFReal_nonneg _ _ _))
  conv_rhs => rw [← hfe, ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hnn),
    ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hx]
    have hx0 : (0:ℝ) < x := hx
    simp only [Pi.mul_apply, max_eq_left hx0.le, f, plusPdf, minusPdf,
      ENNReal.ofReal_add (mul_nonneg (pay_nonneg x) (gaussianPDFReal_nonneg _ _ _))
        (mul_nonneg (img_nonneg x) (gaussianPDFReal_nonneg _ _ _)),
      ENNReal.ofReal_mul (pay_nonneg x), ENNReal.ofReal_mul (img_nonneg x), gaussianPDF]
    ac_rfl
  · have hx' : x ≤ 0 := le_of_not_gt hx
    simp [indicator_of_notMem hx, max_eq_right hx', payoff, imagePayoff]

/-- Any nonnegative maximum having the two reflected endpoint tails has
the exact record payoff `u`. The reflected tail contains `exp (-s)`,
not `exp s`; the layer-cake weight is `exp s - 1`. -/
theorem singleton_of_reflection_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {H : Ω → ℝ} (hm : AEMeasurable H μ) (hn : 0 ≤ᵐ[μ] H)
    {u : ℝ} (hu : 0 < u)
    (ht : ∀ s : ℝ, 0 < s → μ {ω | s < H ω} =
      gaussianReal (-u) (endVar u) (Ioi s) +
      ENNReal.ofReal (exp (-s)) * gaussianReal u (endVar u) (Ioi s)) :
    (∫⁻ ω, ENNReal.ofReal (payoff (H ω)) ∂μ) = ENNReal.ofReal u := by
  rw [payoff_layercake μ hn hm]
  calc
    _ = ∫⁻ s in Ioi (0:ℝ),
        (gaussianReal (-u) (endVar u) (Ioi s) * ENNReal.ofReal (exp s-1) +
        gaussianReal u (endVar u) (Ioi s) * ENNReal.ofReal (1-exp (-s))) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro s hs
      show μ {ω | s < H ω} * ENNReal.ofReal (exp s - 1) = _
      rw [ht s hs, add_mul]
      have hw : exp (-s)*(exp s-1) = 1-exp (-s) := by
        rw [mul_sub, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      beta_reduce
      rw [← hw, ENNReal.ofReal_mul (exp_nonneg _)]
      ac_rfl
    _ = _ := by
      rw [lintegral_add_left (f := fun s => gaussianReal (-u) (endVar u) (Ioi s) *
          ENNReal.ofReal (exp s - 1)) ((tail_meas _).mul (by fun_prop)),
        ray_layer (g := fun s => exp s - 1) (G := payoff) _
          (Real.continuous_exp.sub continuous_const)
          (fun s hs => sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr hs.le)) threshold_integral,
        ray_layer (g := fun s => 1 - exp (-s)) (G := imagePayoff) _
          (by fun_prop : Continuous fun s : ℝ => 1-exp (-s))
          (fun s hs => sub_nonneg.mpr (by simpa using
            (Real.exp_le_exp.mpr (neg_nonpos.mpr hs.le)))) image_threshold_integral]
      exact folded_gaussian_expectations hu

end HearingTetrahedra.GermFormula.BlockAmplitude

