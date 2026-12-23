import HearingTetrahedra.Wave.ImageEvaluation.GradientDecay
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndValue

/-!
# The value of an optical end section: glide profile and half of the row circle

The value of the section is `∫ A + l ∫ B` over the closed directions. Near the centre the
amplitude `B` is the constant `-m / (4 π)`, with the transverse mass `m`, and `A` is the running
wedge term of the row minus its finite part at the pole. The delay reads the first part as half
of the circle of the row and the second part as `-m / (4 π)` times the glide profile.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {γ : ℝ → ℂ} {L : ℝ}

/-- The transform of a law times a power of the frequency and an integral over the closed
directions is integrable. -/
theorem integrable_reading (hγ : ContDiff ℝ ∞ γ) (hγc : HasCompactSupport γ) {T : ℝ → ℝ}
    (hT : Continuous T) {A : ℝ → ℂ} (hA : Continuous A) (hAc : HasCompactSupport A) (n : ℕ)
    (k : ℝ) : Integrable fun τ : ℝ => timeTransform γ τ * (((k + τ : ℝ) : ℂ) ^ n *
      ∫ u, wave (k + τ) (T u) * A u) := by
  have hi := hA.integrable_of_hasCompactSupport hAc (μ := volume)
  have hJ : Continuous fun l : ℝ => ∫ u, wave l (T u) * A u := by
    refine continuous_of_dominated (bound := fun u => ‖A u‖) (fun l => ?_) (fun l => ?_) hi.norm
      (ae_of_all _ fun u => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      unfold wave
      fun_prop
    · exact ae_of_all _ fun u => by rw [norm_mul, norm_wave, one_mul]
    · unfold wave
      fun_prop
  have hb (l : ℝ) : ‖∫ u, wave l (T u) * A u‖ ≤ ∫ u, ‖A u‖ :=
    norm_integral_le_of_norm_le hi.norm (ae_of_all _ fun u => by rw [norm_mul, norm_wave, one_mul])
  refine ((integrable_transform_power hγ hγc k n).norm.mul_const (∫ u, ‖A u‖)).mono' ?_
    (ae_of_all _ fun τ => ?_)
  · exact ((continuous_timeTransform hγ.continuous hγc).mul
      (((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).pow n).mul
        (hJ.comp (continuous_const.add continuous_id)))).aestronglyMeasurable
  · rw [← mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

/-- The reading of the part with one factor of the frequency: the glide profile. -/
theorem rapidDecay_glide_part (hL : 0 < L) (hγ : ContDiff ℝ ∞ γ) (hγc : HasCompactSupport γ)
    (h1 : γ =ᶠ[𝓝 L] fun t => (t : ℂ)) {B : ℝ → ℂ} {c : ℂ} (hB : ContDiff ℝ ∞ B)
    (hBs : tsupport B ⊆ Metric.ball 0 1) (hB0 : B =ᶠ[𝓝 0] fun _ => c) :
    RapidDecay fun k => delayReading γ (fun l => (l : ℂ) ^ 1 *
      ∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) * B u) k - c * glideProfile L k := by
  let T : ℝ → ℝ := fun u => L * Real.sqrt (1 - u ^ 2)
  have hT : Continuous T := by fun_prop
  have hT0 : Tendsto T (𝓝 0) (𝓝 L) := by simpa [T] using hT.tendsto 0
  have hTs := contDiffOn_closedLength L
  have hγ' : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2
  have hd1 : deriv γ =ᶠ[𝓝 L] fun _ => (1 : ℂ) := by
    refine h1.deriv.trans (Eventually.of_forall fun t => ?_)
    exact ((hasDerivAt_id t).ofReal_comp.deriv).trans Complex.ofReal_one
  have hw : ContDiff ℝ ∞ fun u => (glideWeight u : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr glideWeight_smooth)
  have hws : tsupport (fun u => (glideWeight u : ℂ)) ⊆ Metric.ball 0 1 := by
    refine (closure_mono fun u hu => ?_).trans (glideWeight_support.trans (by
      rw [Real.ball_eq_Ioo]
      norm_num))
    exact fun h => hu (by simp [h])
  have supp (f : ℝ → ℂ) {A : ℝ → ℂ} (h : tsupport A ⊆ Metric.ball 0 1) :
      tsupport (fun u => A u * f u) ⊆ Metric.ball 0 1 := (tsupport_mul_subset_left).trans h
  have sm {f A : ℝ → ℂ} (hA : ContDiff ℝ ∞ A) (h : tsupport A ⊆ Metric.ball 0 1)
      (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 1)) : ContDiff ℝ ∞ fun u => A u * f u :=
    contDiff_mul_of_support Metric.isOpen_ball hA h hf
  have ofT : ContDiffOn ℝ ∞ (fun u => ((T u : ℝ) : ℂ)) (Metric.ball 0 1) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hTs
  have p1 := rapidDecay_closed_sub hL (sm hB hBs (hγ'.comp_contDiffOn hTs))
    (hw.mul (contDiff_const (c := c))) (supp _ hBs) (supp _ hws) (by
      filter_upwards [hB0, hT0.eventually hd1, glideWeight_near_one] with u e1 e2 e3
      simp only [Function.comp_apply]
      change deriv γ (T u) = 1 at e2
      rw [e1, e3]
      change c * deriv γ (T u) = _
      rw [e2]
      simp)
  have p2 := rapidDecay_closed_sub hL
    (sm hB hBs ((contDiffOn_const (c := Complex.I)).mul (hγ.comp_contDiffOn hTs)))
    (sm hw hws ((contDiffOn_const (c := Complex.I * c)).mul ofT)) (supp _ hBs) (supp _ hws) (by
      filter_upwards [hB0, hT0.eventually h1, glideWeight_near_one] with u e1 e2 e3
      rw [e1, e3]
      change c * (Complex.I * γ (T u)) = _
      rw [e2]
      simp only [Pi.one_apply, Complex.ofReal_one]
      ring)
  have p3 := (rapidDecay_const_mul (-(Complex.I / (2 * Real.pi))) p1).add
    (rapidDecay_const_mul (-(Complex.I / (2 * Real.pi))) (rapidDecay_pow_mul 1 p2))
  refine rapidDecay_of_eq p3 fun k => ?_
  have hwk : Continuous fun u : ℝ => wave k (T u) := (contDiff_wave k).continuous.comp hT
  have i1 : Integrable fun u => wave k (T u) * (B u * (deriv γ ∘ T) u) :=
    (hwk.mul (sm hB hBs (hγ'.comp_contDiffOn hTs)).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_unit (supp _ hBs)).mul_left
  have i2 : Integrable fun u => wave k (T u) * (B u * (Complex.I * (γ ∘ T) u)) :=
    (hwk.mul (sm hB hBs ((contDiffOn_const (c := Complex.I)).mul
      (hγ.comp_contDiffOn hTs))).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_unit (supp _ hBs)).mul_left
  have e1 : ∫ u, (-Complex.I) ^ 1 * iteratedDeriv 1 (fun t => γ t * wave k t) (T u) * B u =
      -Complex.I * ((∫ u, wave k (T u) * (B u * (deriv γ ∘ T) u)) +
        k * ∫ u, wave k (T u) * (B u * (Complex.I * (γ ∘ T) u))) := by
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [iteratedDeriv_law hγ, Function.comp_apply]
    ring
  have e2 : ∫ u, wave k (T u) * ((glideWeight u : ℂ) * c) =
      c * ∫ u, wave k (T u) * (glideWeight u : ℂ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u => by ring)
  have e3 : ∫ u, wave k (T u) * ((glideWeight u : ℂ) * (Complex.I * c * ((T u : ℝ) : ℂ))) =
      c * ∫ u, wave k (T u) * (((T u : ℝ) : ℂ) * Complex.I * (glideWeight u : ℂ)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u => by ring)
  have e4 := delayReading_integral hγ hγc hT hB.continuous (hasCompactSupport_of_unit hBs) 1 k
  simp only [T] at e1 e2 e3 e4
  rw [e4, e1, glideProfile_eq, e2, e3]
  ring

end HearingTetrahedra.Wave.RowEvaluation
