import HearingTetrahedra.Wave.RowEvaluation.TraceValue

/-!
# The reading of a superposition of oscillations

The law of the total delay multiplies every oscillation of a superposition by the value of the
law at its length.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

variable {γ : ℝ → ℂ} {Ψ : ℝ → ℝ} {H : ℝ → ℂ}

/-- The transform of a law is integrable. -/
theorem integrable_timeTransform (hγ : ContDiff ℝ ∞ γ) (hc : HasCompactSupport γ) :
    Integrable (timeTransform γ) := by
  obtain ⟨C, _, h⟩ := exists_timeTransform_decay hγ hc 2
  have h1 : Integrable fun τ : ℝ => (1 + ‖τ‖) ^ (-(2 : ℝ)) := integrable_one_add_norm (by simp)
  refine (h1.const_mul C).mono' (continuous_timeTransform hγ.continuous hc).aestronglyMeasurable
    (ae_of_all _ fun τ => (h τ).trans_eq ?_)
  rw [Real.rpow_neg (by positivity), Real.norm_eq_abs, div_eq_mul_inv]
  norm_cast

/-- A superposition of oscillations is measurable and bounded in the frequency. -/
theorem superposed_facts (hΨ : Continuous Ψ) (hH : Integrable H) :
    Measurable (fun l : ℝ => ∫ v, wave l (Ψ v) * H v) ∧
      ∀ l : ℝ, ‖∫ v, wave l (Ψ v) * H v‖ ≤ ∫ v, ‖H v‖ := by
  constructor
  · have hw : Continuous fun q : ℝ × ℝ => wave q.1 (Ψ q.2) := by
      unfold wave
      fun_prop
    have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ => wave q.1 (Ψ q.2) * H q.2)
        ((volume : Measure ℝ).prod volume) := hw.aestronglyMeasurable.mul hH.1.comp_snd
    have h2 : Continuous fun l : ℝ => ∫ v, wave l (Ψ v) * H v := by
      refine continuous_of_dominated (bound := fun v => ‖H v‖) (fun l => ?_)
        (fun l => ae_of_all _ fun v => by rw [norm_mul, RowEvaluation.norm_wave, one_mul]) hH.norm
          (ae_of_all _ fun v => ?_)
      · exact ((hw.comp (Continuous.prodMk continuous_const
          continuous_id)).aestronglyMeasurable).mul hH.1
      · exact (hw.comp (Continuous.prodMk continuous_id continuous_const)).mul continuous_const
    exact h2.measurable
  · intro l
    exact norm_integral_le_of_norm_le hH.norm
      (ae_of_all _ fun v => by rw [norm_mul, RowEvaluation.norm_wave, one_mul])

/-- **The reading of a superposition** multiplies the density by the law at the length. -/
theorem delayReading_superposed (hγ : ContDiff ℝ ∞ γ) (hc : HasCompactSupport γ)
    (hΨ : Continuous Ψ) (hH : Integrable H) (b : ℂ) (t k : ℝ) :
    delayReading γ (fun l => (∫ v, wave l (Ψ v) * H v) + b * wave l t) k =
      1 / (2 * Real.pi) * (∫ v, wave k (Ψ v) * (γ (Ψ v) * H v)) +
        1 / (2 * Real.pi) * (b * (γ t * wave k t)) := by
  have hT := integrable_timeTransform hγ hc
  have hadd (l s x : ℝ) : wave (l + s) x = wave l x * wave s x := by
    simp only [wave, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    ring_nf
  obtain ⟨m, hb⟩ := superposed_facts hΨ hH
  have i1 : Integrable fun τ => timeTransform γ τ * ∫ v, wave (k + τ) (Ψ v) * H v :=
    (hT.norm.mul_const (∫ v, ‖H v‖)).mono' (hT.1.mul
      (m.comp (measurable_const_add k)).aestronglyMeasurable) (ae_of_all _ fun τ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
  have i2 : Integrable fun τ => timeTransform γ τ * (b * wave (k + τ) t) := by
    have hw : Continuous fun τ : ℝ => b * wave (k + τ) t := by
      unfold wave
      fun_prop
    refine (hT.norm.mul_const ‖b‖).mono' (hT.1.mul hw.aestronglyMeasurable)
      (ae_of_all _ fun τ => ?_)
    rw [norm_mul, norm_mul, RowEvaluation.norm_wave, mul_one]
  have hprod : Integrable (fun q : ℝ × ℝ => timeTransform γ q.1 * (wave (k + q.1) (Ψ q.2) * H q.2))
      ((volume : Measure ℝ).prod volume) := by
    have hw : Continuous fun q : ℝ × ℝ => wave (k + q.1) (Ψ q.2) := by
      unfold wave
      fun_prop
    refine (hT.mul_prod hH).mono (hT.1.comp_fst.mul (hw.aestronglyMeasurable.mul hH.1.comp_snd))
      (ae_of_all _ fun q => ?_)
    simp only [norm_mul, RowEvaluation.norm_wave, one_mul, le_refl]
  have h1 : (∫ τ, timeTransform γ τ * ∫ v, wave (k + τ) (Ψ v) * H v) =
      2 * Real.pi * ∫ v, wave k (Ψ v) * (γ (Ψ v) * H v) := by
    simp only [← integral_const_mul]
    rw [integral_integral_swap hprod]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    beta_reduce
    have h2 (τ : ℝ) : timeTransform γ τ * (wave (k + τ) (Ψ v) * H v) =
        wave k (Ψ v) * H v * (timeTransform γ τ * wave τ (Ψ v)) := by
      rw [hadd]
      ring
    simp only [h2]
    rw [integral_const_mul, integral_timeTransform hγ hc]
    ring
  have h3 := delayReading_wave hγ hc b t k
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← h3, delayReading, delayReading]
  simp only [mul_add]
  rw [integral_add i1 i2, mul_add, h1]
  congr 1
  field_simp

end HearingTetrahedra.Wave.PoleMoment
