import HearingTetrahedra.Wave.RowEvaluation.FluxNear

/-!
# The flux at a section for a fixed cutoff of the directions

The density of the directions has a fixed compact support, and the central direction is the only
critical one. The density is split near the centre. The part near the centre is matched exactly,
and the other part does not contribute.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace W] [BorelSpace W] [MeasurableSpace V] [BorelSpace V]

/-- The integral over the directions is continuous in the short time. -/
theorem continuous_section_time {Ψ ζ : W × ℝ → ℝ} (hΨ : Continuous Ψ) (hζ : Continuous ζ)
    {ν : W × ℝ → V} (hν : Continuous ν) {H : W × ℝ → ℂ} (hH : Continuous H)
    (hHc : HasCompactSupport H) {l : ℝ → ℂ} (hl : Continuous l) (hlc : HasCompactSupport l)
    {C : V → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : Continuous f)
    (p : V) {b : V → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b) {a : W → ℂ}
    (ha : Continuous a) (hac : HasCompactSupport a) (k : ℝ) :
    Continuous fun s => ∫ x, wave k (Ψ x) * H x * cutAmplitude a l C f p b ζ ν s k x := by
  have he : (fun s => ∫ x, wave k (Ψ x) * H x * cutAmplitude a l C f p b ζ ν s k x) = fun s =>
      ∫ x in tsupport H, wave k (Ψ x) * H x * (apertureTransform a k x.1 *
        innerAmplitude l C f p b ζ ν s k x) := by
    funext s
    simp only [cutAmplitude_eq hl hlc hC hCc hf p hb hbc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul]
  rw [he]
  refine continuous_parametric_integral_of_continuous (f := fun s x => wave k (Ψ x) * H x *
    (apertureTransform a k x.1 * innerAmplitude l C f p b ζ ν s k x)) ?_ hHc.isCompact
  exact ((((contDiff_wave k).continuous.comp hΨ).mul hH).comp continuous_snd).mul
    (((continuous_apertureTransform ha hac k).comp (continuous_fst.comp continuous_snd)).mul
      (continuous_innerAmplitude_joint hl hlc hC hCc hf p hb hbc hζ hν k))

/-- The flux at a section for a density whose only critical direction is the centre. The density
in the main term may be cut off near the centre. -/
theorem exists_section_flux {Ψ ζ : W × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ)
    {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν) (hΨ0 : ∀ e : W, fderiv ℝ Ψ 0 (e, 0) = 0)
    (hζ0 : ∀ e : W, fderiv ℝ ζ 0 (e, 0) = 0) {ε : ℝ} (hε : 0 < ε)
    (hν1 : ∀ x, ‖x‖ < ε → ‖ν x‖ = 1) (hζ1 : ∀ u, |u| < ε → ζ (0, u) = 0)
    {H : W × ℝ → ℂ} (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H)
    (hν2 : ∀ x, H x ≠ 0 → ‖ν x‖ = 1)
    (hΨ1 : ∀ u, u ≠ 0 → (0, u) ∈ tsupport H → fderiv ℝ Ψ (0, u) (0, 1) ≠ 0)
    (hζ2 : ∀ u, (0, u) ∈ tsupport H → fderiv ℝ ζ (0, u) (0, 1) = 0)
    {R : ℝ} (hR : 0 < R) {l : ℝ → ℂ} (hl : ContDiff ℝ ∞ l) (hlc : HasCompactSupport l)
    {C : V → ℂ} (hC : ContDiff ℝ ∞ C) (hCc : HasCompactSupport C) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hC1 : ∀ r, ‖r‖ < ρ₀ → C r = 1) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r₁ ρ : ℝ}
    (h0 : ∀ z ≤ -r₁, f z = 0) (h1 : ∀ z, r₁ ≤ z → f z = 1)
    (hl1 : ∀ z, |z| ≤ r₁ + ρ → l z = 1) {p : V} (hp : ‖p‖ = 1)
    (hCs : tsupport C ⊆ Metric.closedBall 0 ρ) {b : V → ℂ} (hb : ContDiff ℝ ∞ b)
    (hbs : tsupport b ⊆ Metric.ball 0 (1 / 4)) (hb1 : b =ᶠ[𝓝 0] 1) {a : W → ℂ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (ha1 : ∀ y, ‖y‖ < R → a y = 1)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ χ : W × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Metric.ball 0 δ₀ ∧ χ =ᶠ[𝓝 0] 1 ∧
      ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, |s| ≤ η → ∀ k : ℝ, 1 ≤ k →
        ‖(∫ x, wave k (Ψ x) * H x * cutAmplitude a l C f p b ζ ν s k x) -
          ((2 * Real.pi / k : ℝ) : ℂ) ^ (finrank ℝ W + finrank ℝ V) * ((s : ℂ) * wave k (-s) *
            ∫ u : ℝ, wave k (Ψ (0, u)) *
              ((χ (0, u) : ℂ) * H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ)))‖ ≤ D / k ^ N := by
  obtain ⟨δ, hδ, η₁, hη₁, hflux⟩ := exists_flux_bound hΨ hζ hν hΨ0 hζ0 hε hν1 hζ1 hR hl hlc hC hCc
    hρ₀ hC1 hf h0 h1 hl1 hp hCs
  let μ := min δ δ₀
  have hμ : 0 < μ := lt_min hδ hδ₀
  obtain ⟨χ, hχ, hχc, hχ1, hχs⟩ := PeriodicTrace.exists_smooth_selector
    (isCompact_closedBall (0 : W × ℝ) (μ / 4)) (Metric.isOpen_ball (x := (0 : W × ℝ))
      (ε := μ / 2)).isClosed_compl (disjoint_compl_right_iff_subset.mpr
        (Metric.closedBall_subset_ball (by linarith)))
  have hχt : tsupport χ ⊆ Metric.closedBall 0 (μ / 2) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    by_contra h
    exact hx (hχs x fun h' => h (Metric.ball_subset_closedBall h')).self_of_nhds
  have hχ1' : χ =ᶠ[𝓝 0] 1 := hχ1 0 (Metric.mem_closedBall_self (by positivity))
  have hsub {δ' : ℝ} (h : μ ≤ δ') : tsupport χ ⊆ Metric.ball 0 δ' :=
    hχt.trans (Metric.closedBall_subset_ball (by linarith))
  have hχ' : ContDiff ℝ ∞ fun x => (χ x : ℂ) := Complex.ofRealCLM.contDiff.comp hχ
  let H₁ : W × ℝ → ℂ := fun x => (χ x : ℂ) * H x
  let H₂ : W × ℝ → ℂ := fun x => (1 - (χ x : ℂ)) * H x
  have hH₁ : ContDiff ℝ ∞ H₁ := hχ'.mul hH
  have hH₂ : ContDiff ℝ ∞ H₂ := (contDiff_const.sub hχ').mul hH
  have hs₁ : tsupport H₁ ⊆ tsupport χ := closure_mono fun x hx =>
    mem_support.mpr fun h => hx (by simp [H₁, h])
  have hs₂ : tsupport H₂ ⊆ tsupport H := tsupport_mul_subset_right
  have h0₂ : (0 : W × ℝ) ∉ tsupport H₂ := by
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_
    filter_upwards [hχ1'] with x hx
    simp [H₂, hx]
  obtain ⟨η₂, hη₂, hoff⟩ := exists_off_centre hΨ hζ hν hH₂ hHc.mul_left
    (fun x hx => hν2 x fun h => hx (by simp [H₂, h]))
    (fun u hu => hΨ1 u (fun h => by subst h; exact h0₂ hu) (hs₂ hu))
    (fun u hu => hζ2 u (hs₂ hu)) hl hlc hC hCc hf p hb hbs ha hac
  refine ⟨χ, hχ, hsub (min_le_right _ _), hχ1', min η₁ η₂, lt_min hη₁ hη₂, fun N => ?_⟩
  obtain ⟨D₁, hD₁, hb₁⟩ := hflux b hb hbs hb1 H₁ hH₁
    (hs₁.trans (hsub (min_le_left _ _))) a ha.continuous hac ha1 N
  obtain ⟨D₂, hD₂, hb₂⟩ := hoff N
  refine ⟨D₁ + D₂, by positivity, fun s hs k hk => ?_⟩
  have hbc : HasCompactSupport b := (isCompact_closedBall (0 : V) (1 / 4)).of_isClosed_subset
    (isClosed_tsupport _) (hbs.trans Metric.ball_subset_closedBall)
  let A := cutAmplitude a l C f p b ζ ν s k
  have hA : Continuous A := by
    rw [show A = _ from funext (cutAmplitude_eq hl.continuous hlc hC.continuous hCc hf.continuous
      p hb.continuous hbc a ζ ν s k)]
    exact ((continuous_apertureTransform ha.continuous hac k).comp continuous_fst).mul
      (continuous_innerAmplitude hl.continuous hlc hC.continuous hCc hf.continuous p
        hb.continuous hbc hζ.continuous hν.continuous s k)
  have hi {h : W × ℝ → ℂ} (hh : Continuous h) (hhc : HasCompactSupport h) :
      Integrable fun x => wave k (Ψ x) * h x * A x := by
    refine (((contDiff_wave k).continuous.comp hΨ.continuous).mul hh |>.mul
      hA).integrable_of_hasCompactSupport hhc.mul_left.mul_right
  have hsum : ∫ x, wave k (Ψ x) * H x * A x =
      (∫ x, wave k (Ψ x) * H₁ x * A x) + ∫ x, wave k (Ψ x) * H₂ x * A x := by
    rw [← integral_add (hi hH₁.continuous hHc.mul_left) (hi hH₂.continuous hHc.mul_left)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [H₁, H₂]
    ring
  change ‖(∫ x, wave k (Ψ x) * H x * A x) - _‖ ≤ _
  rw [hsum, add_sub_right_comm, add_div]
  exact (norm_add_le _ _).trans (add_le_add (hb₁ s (hs.trans (min_le_left _ _)) k hk)
    (hb₂ s (hs.trans (min_le_right _ _)) k hk))

end HearingTetrahedra.Wave.RowEvaluation
