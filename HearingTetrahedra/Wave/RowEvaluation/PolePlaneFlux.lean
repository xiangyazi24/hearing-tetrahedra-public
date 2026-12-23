import HearingTetrahedra.Wave.RowEvaluation.LocalNonstationary
import HearingTetrahedra.Wave.RowEvaluation.PoleEndChart
import HearingTetrahedra.Wave.RowEvaluation.SectionFlux

/-!
# The flux at a section with a smooth density, and the hyperplane of the pole

The flux at a section equals the integral over the closed directions with the whole density, up
to every power of the frequency. On the hyperplane of the pole the transverse frequency across
the band vanishes. The aperture across the band enters there only with its integral.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A bound for large frequencies and a bound on compact sets of frequencies give a bound for all
frequencies above one. -/
theorem exists_bound_of_rapidDecay {f : ℝ → ℂ} (hf : RapidDecay f) {B : ℝ} (hB : ∀ k, ‖f k‖ ≤ B)
    (N : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℝ, 1 ≤ k → ‖f k‖ ≤ D / k ^ N := by
  obtain ⟨C, hC⟩ := hf N
  obtain ⟨K, hK⟩ := eventually_atTop.mp hC
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨max C (B * (max K 1) ^ N), le_max_of_le_right (by positivity), fun k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  rcases le_total K k with h | h
  · exact (hK k h).trans (by gcongr; exact le_max_left _ _)
  · rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul (hB k) (pow_le_pow_left₀ hk0.le (h.trans (le_max_left K 1)) N)
      (by positivity) hB0).trans (le_max_right _ _)

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace W] [BorelSpace W] [MeasurableSpace V] [BorelSpace V]
  {Ψ ζ : W × ℝ → ℝ} {ν : W × ℝ → V} {H : W × ℝ → ℂ} {ε : ℝ} {l : ℝ → ℂ} {C : V → ℂ} {f : ℝ → ℝ}
  {p : V} {b : V → ℂ}

/-- **The flux at a section with the whole density.** -/
theorem SectionPhase.exists_flux (h : SectionPhase Ψ ζ ν H) (m : SectionMarks l C f p b)
    (hε : 0 < ε) (hν1 : ∀ x, ‖x‖ < ε → ‖ν x‖ = 1) (hζ1 : ∀ u, |u| < ε → ζ (0, u) = 0) {a : W → ℂ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) {R : ℝ} (hR : 0 < R)
    (hone : ∀ y, ‖y‖ < R → a y = 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, |s| ≤ η → ∀ k : ℝ, 1 ≤ k →
      ‖(∫ x, wave k (Ψ x) * H x * cutAmplitude a l C f p b ζ ν s k x) -
        ((2 * Real.pi / k : ℝ) : ℂ) ^ (finrank ℝ W + finrank ℝ V) * ((s : ℂ) * wave k (-s) *
          ∫ u : ℝ, wave k (Ψ (0, u)) * (H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ)))‖ ≤ D / k ^ N := by
  obtain ⟨ρ₀, hρ₀, hC1⟩ := m.shift_one
  obtain ⟨r₁, ρ, h0, h1, hl1, hCs⟩ := m.step_ends
  obtain ⟨χ, hχ, -, hχ1, η, hη, hflux⟩ := exists_section_flux h.length h.slope h.dir h.length_zero
    h.slope_zero hε hν1 hζ1 h.density h.compact h.unit h.length_crit h.slope_crit hR m.line
    m.line_compact m.shift m.shift_compact hρ₀ hC1 m.step h0 h1 hl1 m.unit hCs m.freq
    m.freq_support m.freq_one ha hac hone one_pos
  let g : ℝ → ℂ := fun u => (1 - (χ (0, u) : ℂ)) * (H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ))
  let g₀ : ℝ → ℂ := fun u => (χ (0, u) : ℂ) * H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ)
  let g₁ : ℝ → ℂ := fun u => H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ)
  have hj : ContDiff ℝ ∞ fun u : ℝ => ((0 : W), u) := by fun_prop
  have hin : ContDiff ℝ ∞ fun u : ℝ => ((⟪ν (0, u), p⟫ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((h.dir.comp hj).inner ℝ contDiff_const)
  have hχ' : ContDiff ℝ ∞ fun u : ℝ => (χ (0, u) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hχ.comp hj)
  have hH' : ContDiff ℝ ∞ fun u : ℝ => H (0, u) := h.density.comp hj
  have hHc : HasCompactSupport fun u : ℝ => H (0, u) := HasCompactSupport.intro
    (h.compact.isCompact.image continuous_snd) fun u hu => by
      by_contra h2
      exact hu ⟨(0, u), subset_tsupport H h2, rfl⟩
  have hg : ContDiff ℝ ∞ g := (contDiff_const.sub hχ').mul (hH'.mul hin)
  have hgc : HasCompactSupport g := hHc.mul_right.mul_left
  have hgs : ∀ u ∈ tsupport g, u ≠ 0 ∧ (0, u) ∈ tsupport H := by
    intro u hu
    refine ⟨?_, ?_⟩
    · rintro rfl
      refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hu
      have h2 : Tendsto (fun u : ℝ => ((0 : W), u)) (𝓝 0) (𝓝 0) := hj.continuous.tendsto' 0 0 rfl
      filter_upwards [h2.eventually hχ1] with u hu
      simp [g, hu]
    · have h2 : tsupport g ⊆ (fun u : ℝ => ((0 : W), u)) ⁻¹' tsupport H :=
        closure_minimal (fun u hu => subset_tsupport H fun h3 => hu (by simp [g, h3]))
          ((isClosed_tsupport H).preimage hj.continuous)
      exact h2 hu
  have hφ : ContDiff ℝ ∞ fun u : ℝ => Ψ (0, u) := h.length.comp hj
  have hdecay : RapidDecay fun k => ∫ u, wave k (Ψ (0, u)) * g u :=
    rapidDecay_nonstationary (volume : Measure ℝ) isOpen_univ hφ.contDiffOn hg hgc
      (subset_univ _) 1 fun u hu => by
        have h2 : HasFDerivAt (fun u : ℝ => Ψ (0, u))
            ((fderiv ℝ Ψ (0, u)).comp (ContinuousLinearMap.inr ℝ W ℝ)) u :=
          ((h.length.differentiable (by simp) (0, u)).hasFDerivAt).comp u
            (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : W) u)
        rw [h2.fderiv]
        exact h.length_crit u (hgs u hu).1 (hgs u hu).2
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  refine ⟨η, hη, fun N => ?_⟩
  obtain ⟨D₁, hD₁, b₁⟩ := hflux N
  obtain ⟨D₂, hD₂, b₂⟩ := exists_bound_of_rapidDecay hdecay (B := ∫ u, ‖g u‖) (fun k => by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, norm_wave, one_mul]) N
  let n := finrank ℝ W + finrank ℝ V
  refine ⟨D₁ + (2 * Real.pi) ^ n * (η * D₂), by positivity, fun s hs k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hw : Continuous fun u : ℝ => wave k (Ψ (0, u)) :=
    (contDiff_wave k).continuous.comp hφ.continuous
  have h2 : ∫ u, wave k (Ψ (0, u)) * g₁ u =
      (∫ u, wave k (Ψ (0, u)) * g₀ u) + ∫ u, wave k (Ψ (0, u)) * g u := by
    rw [← integral_add]
    · exact integral_congr_ae (ae_of_all _ fun u => by simp only [g, g₀, g₁]; ring)
    · exact (hw.mul ((hχ'.continuous.mul hH'.continuous).mul
        hin.continuous)).integrable_of_hasCompactSupport hHc.mul_left.mul_right.mul_left
    · exact (hw.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  change ‖_ - _ * (_ * ∫ u, wave k (Ψ (0, u)) * g₁ u)‖ ≤ _
  have h3 := b₁ s hs k hk
  change ‖_ - _ * (_ * ∫ u, wave k (Ψ (0, u)) * g₀ u)‖ ≤ _ at h3
  have hc : ‖((2 * Real.pi / k : ℝ) : ℂ) ^ n * ((s : ℂ) * wave k (-s) *
      ∫ u, wave k (Ψ (0, u)) * g u)‖ ≤ (2 * Real.pi) ^ n * (η * (D₂ / k ^ N)) := by
    rw [norm_mul, norm_mul, norm_mul, norm_wave, mul_one, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / k)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hk) _)
      (mul_le_mul hs (b₂ k hk) (norm_nonneg _) hη.le) (by positivity) (by positivity)
  rw [h2, mul_add, mul_add, ← sub_sub]
  refine (norm_sub_le _ _).trans ((add_le_add h3 hc).trans_eq ?_)
  ring

/-- The product aperture in the transverse plane. -/
def crossAperture (α β : ℝ → ℝ) (y : Plane) : ℝ := α (y 0) * β (y 1)

/-- The transform of a product aperture. -/
theorem apertureTransform_crossAperture (α β : ℝ → ℝ) (k : ℝ) (w : Plane) :
    apertureTransform (fun y => (crossAperture α β y : ℂ)) k w =
      apertureTransform (fun t => (α t : ℂ)) k (w 0) *
        apertureTransform (fun t => (β t : ℂ)) k (w 1) := by
  have h3 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h4 := volume_preserving_finTwoArrow ℝ
  have h5 := (h4.comp h3).integral_comp' (f := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    MeasurableEquiv.finTwoArrow) (g := fun z : ℝ × ℝ => (wave k (w 0 * z.1) * (α z.1 : ℂ)) *
      (wave k (w 1 * z.2) * (β z.2 : ℂ)))
  have hr (x y : ℝ) : ⟪x, y⟫ = x * y := by simp [mul_comm]
  simp only [apertureTransform, hr]
  rw [← integral_prod_mul, ← Measure.volume_eq_prod, ← h5]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h6 : ⟪w, y⟫ = w 0 * y 0 + w 1 * y 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  change wave k ⟪w, y⟫ * ((α (y 0) * β (y 1) : ℝ) : ℂ) =
    wave k (w 0 * y 0) * (α (y 0) : ℂ) * (wave k (w 1 * y 1) * (β (y 1) : ℂ))
  rw [h6, wave_add]
  push_cast
  ring

/-- For an even first factor the transform is invariant under the reflection across the band. -/
theorem apertureTransform_cross_even {α : ℝ → ℝ} (hα : ∀ t, α (-t) = α t) (β : ℝ → ℝ) (k : ℝ)
    (w : Plane) : apertureTransform (fun y => (crossAperture α β y : ℂ)) k
      (stretch crossUnit (-1) w) = apertureTransform (fun y => (crossAperture α β y : ℂ)) k w := by
  have h0 : stretch crossUnit (-1) w 0 = -w 0 := by
    rw [stretch, inner_crossUnit]
    simp [crossUnit]
    ring
  have h1 : stretch crossUnit (-1) w 1 = w 1 := by simp [stretch, crossUnit]
  rw [apertureTransform_crossAperture, apertureTransform_crossAperture, h0, h1]
  congr 1
  rw [apertureTransform, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [hα, inner_neg_left, inner_neg_right, neg_neg]

/-- On the hyperplane of the pole the first factor enters with its integral. -/
theorem apertureTransform_cross_plane (α β : ℝ → ℝ) (k : ℝ) (y : ℝ × ℝ) :
    apertureTransform (fun y => (crossAperture α β y : ℂ)) k (planeSlice y).1 =
      ((∫ t, α t : ℝ) : ℂ) * apertureTransform (fun t => (β t : ℂ)) k y.1 := by
  have h0 : (planeSlice y).1 0 = 0 := by simp [planeSlice_apply]
  have h1 : (planeSlice y).1 1 = y.1 := by simp [planeSlice_apply]
  rw [apertureTransform_crossAperture, h0, h1]
  congr 1
  rw [← integral_complex_ofReal]
  simp [apertureTransform, wave]

end HearingTetrahedra.Wave.RowEvaluation
