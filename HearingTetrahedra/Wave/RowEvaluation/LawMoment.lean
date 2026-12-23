import HearingTetrahedra.Wave.RowEvaluation.DelaySplit
import HearingTetrahedra.Wave.RowEvaluation.UniformNonstationary

/-!
# The short delay of a joint law

The joint law of the short delay and the total delay is transformed in the total delay. The
first moment in the short delay is the transform of the law of the total delay, and the
transform is integrable in the short delay with decay in the dual frequency.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {g : ℝ × ℝ → ℂ}

/-- The first moment of a joint law in the first delay. -/
def lawMoment (g : ℝ × ℝ → ℂ) (S : ℝ) : ℂ := ∫ s : ℝ, (s : ℂ) * g (s, S)

/-- The first moment of the transform is the transform of the first moment. -/
theorem integral_mul_lawTransform (hg : Continuous g) (hc : HasCompactSupport g) (τ : ℝ) :
    ∫ s : ℝ, (s : ℂ) * lawTransform g s τ = timeTransform (lawMoment g) τ := by
  let G : ℝ × ℝ → ℂ := fun z => (z.1 : ℂ) * (wave 1 (-(τ * z.2)) * g z)
  have hG : Continuous G := (Complex.continuous_ofReal.comp continuous_fst).mul
    (((contDiff_wave 1).continuous.comp (by fun_prop)).mul hg)
  have hi : Integrable G ((volume : Measure ℝ).prod volume) :=
    hG.integrable_of_hasCompactSupport hc.mul_left.mul_left
  have h1 := integral_integral_swap (f := fun s S : ℝ => G (s, S)) hi
  simp only [G, integral_const_mul] at h1
  refine h1.trans (integral_congr_ae (ae_of_all _ fun S => ?_))
  simp only [lawMoment]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  ring

/-- The transform decays in the dual frequency, uniformly in the short delay. -/
theorem exists_lawTransform_decay (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s τ : ℝ, ‖lawTransform g s τ‖ ≤ C * (1 + τ ^ 2)⁻¹ := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_slice_bound volume hg.continuous hc
  have hψ (a : ℝ) : ContDiff ℝ ∞ fun z : ℝ × ℝ => a * z.2 := by fun_prop
  have hd (a : ℝ) (ha : a ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p K : ℝ), 0 < K →
      ‖∫ S, wave K (a * S) * g (p, S)‖ ≤ C / K ^ 2 := by
    refine exists_uniform_decay volume (hψ a) (v := fun _ : ℝ => (1 : ℝ)) contDiff_const 2 hg hc
      fun z _ => ?_
    rw [← fderiv_slice (fun _ : ℝ => (1 : ℝ)) (hψ a) z.1 z.2]
    have h1 : HasDerivAt (fun q : ℝ => a * q) a z.2 := by
      simpa using (hasDerivAt_id z.2).const_mul a
    have h2 : fderiv ℝ (fun q : ℝ => a * q) z.2 1 = a := by
      rw [h1.hasFDerivAt.fderiv]
      simp
    rw [h2]
    exact ha
  obtain ⟨C₁, hC₁, h1⟩ := hd (-1) (by norm_num)
  obtain ⟨C₂, hC₂, h2⟩ := hd 1 one_ne_zero
  refine ⟨C₀ + (C₁ + C₂), by positivity, fun s τ => ?_⟩
  have ht : 0 < 1 + τ ^ 2 := by positivity
  have h3 : ‖lawTransform g s τ‖ ≤ C₀ := h0 s (fun S => wave 1 (-(τ * S))) fun S => norm_wave _ _
  have h4 : τ ^ 2 * ‖lawTransform g s τ‖ ≤ C₁ + C₂ := by
    rcases lt_trichotomy τ 0 with h | h | h
    · have h5 := h2 s (-τ) (by linarith)
      have h6 : ∫ S, wave (-τ) (1 * S) * g (s, S) = lawTransform g s τ := by
        refine integral_congr_ae (ae_of_all _ fun S => ?_)
        simp only [wave]
        congr 4
        ring
      rw [h6, neg_sq, le_div_iff₀ (by nlinarith)] at h5
      linarith
    · rw [h]
      simpa using add_nonneg hC₁ hC₂
    · have h5 := h1 s τ h
      have h6 : ∫ S, wave τ (-1 * S) * g (s, S) = lawTransform g s τ := by
        refine integral_congr_ae (ae_of_all _ fun S => ?_)
        simp only [wave]
        congr 4
        ring
      rw [h6, le_div_iff₀ (by nlinarith)] at h5
      linarith
  rw [← div_eq_mul_inv, le_div_iff₀ ht]
  linarith

/-- The factor at the short delay is integrable, with decay in the dual frequency. -/
theorem exists_splitLaw_integral (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {χ : ℝ → ℂ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
      ∫ s, ‖χ s * lawTransform g s τ‖ ≤ C * (1 + τ ^ 2)⁻¹ := by
  obtain ⟨C, hC, h⟩ := exists_lawTransform_decay hg hc
  have hi : Integrable χ := hχ.integrable_of_hasCompactSupport hχc
  refine ⟨(∫ s, ‖χ s‖) * C, mul_nonneg (integral_nonneg fun s => norm_nonneg _) hC, fun τ => ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun s => norm_nonneg _)
    (hi.norm.mul_const (C * (1 + τ ^ 2)⁻¹)) (ae_of_all _ fun s => ?_)).trans_eq ?_
  · beta_reduce
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h s τ) (norm_nonneg _)
  · rw [integral_mul_const]
    ring

end HearingTetrahedra.Wave.RowEvaluation
