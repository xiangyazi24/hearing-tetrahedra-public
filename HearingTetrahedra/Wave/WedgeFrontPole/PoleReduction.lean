import HearingTetrahedra.Wave.WedgeFrontKernel.SpectralReduction
import HearingTetrahedra.Wave.WedgeFrontPole.FrontArm

/-!
# Tested waves against a measurable kernel

The front at an optical azimuth is a measurable function of the two points. A pointwise estimate
for the difference from the cosine kernel gives the estimate for the tested wave.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The front at an optical azimuth is a measurable function of the two points. -/
theorem measurable_front (τ ν ψ φ : ℝ) {b : (Fin 3 → ℝ) → ℝ} (hb : Continuous b)
    (hc : HasCompactSupport b) (hs : tsupport b ⊆ radialRegion) (K : ℝ) :
    Measurable fun z : Point × Point =>
      principalFront τ ν ψ φ b K z.1 z.2 + halfOptical τ ψ φ b K z.1 z.2 := by
  have h1 : Measurable fun z : Point × Point =>
      ∫ d : Fin 3 → ℝ, averagedIntegrand τ ν ψ φ b K z.1 z.2 d :=
    (StronglyMeasurable.integral_prod_right (ν := (volume : Measure (Fin 3 → ℝ)))
      (f := fun (z : Point × Point) (d : Fin 3 → ℝ) => averagedIntegrand τ ν ψ φ b K z.1 z.2 d)
        (measurable_averagedIntegrand τ ν ψ φ hb K).stronglyMeasurable).measurable
  have h3 : Continuous fun q : (Point × Point) × (Fin 3 → ℝ) =>
      frontPhase ψ φ q.1.1 q.1.2 q.2 := by
    unfold frontPhase radialCosine radialPart angularPart
    fun_prop
  have h4 : Continuous fun q : (Point × Point) × (ℝ × ℝ) =>
      (q.1, (![q.2.1, q.2.2, τ * q.2.2] : Fin 3 → ℝ)) :=
    continuous_fst.prodMk ((continuous_diagonal τ).comp continuous_snd)
  have h5 : Continuous fun q : (Point × Point) × (ℝ × ℝ) =>
      opticalIntegrand τ ψ φ b K q.1.1 q.1.2 q.2 :=
    ((contDiff_wave K).continuous.comp (h3.comp h4)).mul (Complex.continuous_ofReal.comp
      ((continuous_opticalAmplitude τ hb hc hs).1.comp continuous_snd))
  have h2 : Measurable fun z : Point × Point =>
      ∫ p : ℝ × ℝ, opticalIntegrand τ ψ φ b K z.1 z.2 p :=
    (StronglyMeasurable.integral_prod_right (ν := (volume : Measure (ℝ × ℝ)))
      (f := fun (z : Point × Point) (p : ℝ × ℝ) => opticalIntegrand τ ψ φ b K z.1 z.2 p)
        h5.measurable.stronglyMeasurable).measurable
  exact (h1.const_mul _).add (h2.const_mul _)

/-- The estimate for the tested wave from a pointwise estimate for a measurable kernel. -/
theorem tested_measurable {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) {S : ℝ} {x₀ y₀ : Point} (hS : wedgePairs β S ∈ 𝓝 (x₀, y₀))
    {T : ℝ → Point → Point → ℂ} (hT : ∀ K, Measurable fun z : Point × Point => T K z.1 z.2)
    (hmain : RapidNear (x₀, y₀) fun z K =>
      spectralKernel β (cosineTransform (WedgeFrontKernel.timeTest ρ K)) z.1 z.2 - T K z.1 z.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ᶠ k : ℝ in atTop,
      ∀ W : Point × Point → ℂ, ContDiff ℝ ∞ W →
        tsupport W ⊆ Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ →
          ‖testedWave ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) ρ W k -
            ∫ z, T k z.1 z.2 * W z‖ ≤ C / k ^ N * ∫ z, ‖W z‖ := by
  obtain ⟨U, hU, hUN⟩ := hmain
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hS)
  have hprod : Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ ⊆ U ∩ wedgePairs β S := by
    rw [ball_prod_same]
    exact hball
  refine ⟨δ, hδ, fun N => ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := hUN N
  obtain ⟨C₂, hC₂, h2⟩ := exists_halfwave_bound hβ hρ hc S N
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk W hW hWs
  have hWc : HasCompactSupport W := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall x₀ δ).prod (isCompact_closedBall y₀ δ)) fun z hz => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
    exact prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall (hWs h)
  obtain ⟨i1, e1⟩ := testedWave_eq hβ hρ hc hW.continuous hWc
    (hWs.trans (hprod.trans inter_subset_right)) k
  have i3 : Integrable W := hW.continuous.integrable_of_hasCompactSupport hWc
  have b1 (z : Point × Point) (hz : z ∈ tsupport W) :
      ‖spectralKernel β (cosineTransform (WedgeFrontKernel.timeTest ρ k)) z.1 z.2 - T k z.1 z.2‖ ≤ C₁ / k ^ N :=
    h1 z (hprod (hWs hz)).1 k hk
  have b2 (z : Point × Point) (hz : z ∈ tsupport W) := h2 k hk z (hprod (hWs hz)).2
  have b3 (z : Point × Point) (hz : z ∈ tsupport W) := (norm_add_le _ _).trans
    (add_le_add (b2 z hz) (b1 z hz))
  simp only [sub_add_sub_cancel] at b3
  have i2 : Integrable fun z : Point × Point => T k z.1 z.2 * W z := by
    refine (i1.norm.add (i3.norm.const_mul (C₂ / k ^ N + C₁ / k ^ N))).mono'
      ((hT k).mul hW.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]
    by_cases hz : z ∈ tsupport W
    · have h3 := mul_le_mul_of_nonneg_right (b3 z hz) (norm_nonneg (W z))
      rw [← norm_mul, sub_mul] at h3
      exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl h3)
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, norm_zero]
      positivity
  rw [e1, ← integral_sub i1 i2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (i3.norm.const_mul _) (ae_of_all _ fun z => ?_)
  rw [← sub_mul, norm_mul]
  by_cases hz : z ∈ tsupport W
  · refine (mul_le_mul_of_nonneg_right (b3 z hz) (norm_nonneg _)).trans_eq ?_
    ring
  · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero, mul_zero, mul_zero]

end HearingTetrahedra.Wave.WedgeFrontPole
