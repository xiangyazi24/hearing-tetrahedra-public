import HearingTetrahedra.Wave.RowEvaluation.BaseMoment
import HearingTetrahedra.Wave.RowEvaluation.PoleCrossError
import HearingTetrahedra.Wave.RowEvaluation.PoleSectionFlux

/-!
# The first moment of the short time across the hyperplane of the pole

At the end of a glide band the integral over the marks and the short time has a principal value
in the transverse frequency across the band. The difference quotient of the integral over the
marks is bounded by a multiple of the frequency. The orders of integration can therefore be
exchanged, and the flux across the pole gives the value.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The difference quotient of a plane wave with a smooth amplitude is bounded by a multiple of the
frequency, uniformly on compact sets. -/
theorem exists_quotient_bound {W U : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U] {Φ : W × U → ℝ}
    {G : W × U → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hG : ContDiff ℝ ∞ G) {e : W} (he : ‖e‖ = 1) (R : ℝ)
    {A : Set U} (hA : IsCompact A) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℝ, 1 ≤ k → ∀ u ∈ A, ∀ w : W,
      ‖w‖ ≤ R → ⟪w, e⟫ ≠ 0 → ‖(wave k (Φ (w, u)) * G (w, u) - wave k (Φ (stretch e (-1) w, u)) *
        G (stretch e (-1) w, u)) / (2 * (⟪w, e⟫ : ℂ))‖ ≤ B * k := by
  have hK : IsCompact (Metric.closedBall (0 : W) (4 * R) ×ˢ A) := (isCompact_closedBall _ _).prod hA
  have h1 : Continuous fun z => ((crossDeriv e Φ z : ℝ) : ℂ) * G z :=
    (Complex.continuous_ofReal.comp (contDiff_crossDeriv e hΦ).continuous).mul hG.continuous
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn h1.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn
    (contDiff_crossDeriv e hG).continuous.continuousOn
  refine ⟨|B₁| + |B₂|, by positivity, fun k hk u hu w hw hne => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  rw [pole_quotient hΦ hG k u hne, norm_mul]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (f := fun θ => wave k (Φ (stretch e θ w, u)) * crossAmplitude e Φ G k (stretch e θ w, u))
    (C := (|B₁| + |B₂|) * k) fun θ hθ => by
      rw [uIoc_of_le (by norm_num)] at hθ
      have h3 : |θ| ≤ 2 := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have h4 : (stretch e θ w, u) ∈ Metric.closedBall (0 : W) (4 * R) ×ˢ A :=
        ⟨mem_closedBall_zero_iff.mpr ((norm_stretch_le he h3 w).trans (by linarith)), hu⟩
      rw [norm_mul, norm_wave, one_mul, crossAmplitude]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hk0.le, add_mul, mul_comm k]
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_right ((hB₁ _ h4).trans (le_abs_self _)) hk0.le
      · exact ((hB₂ _ h4).trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg _) hk)
  refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq ?_
  norm_num
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S S' : V ≃ₗᵢ[ℝ] V} {Ψ ζ : Plane × ℝ → ℝ}
  {ν : Plane × ℝ → V} {H : Plane × ℝ → ℂ} {ε : ℝ} {l : ℝ → ℂ} {C : V → ℂ} {f : ℝ → ℝ} {p : V}
  {b : V → ℂ}

/-- The integral over the marks, without the transverse aperture, at the short time `s`. -/
def sectionWave (l : ℝ → ℂ) (C : V → ℂ) (f : ℝ → ℝ) (p : V) (b : V → ℂ) (Ψ ζ : Plane × ℝ → ℝ)
    (ν : Plane × ℝ → V) (H : Plane × ℝ → ℂ) (k s : ℝ) (x : Plane × ℝ) : ℂ :=
  wave k (Ψ x) * (H x * innerAmplitude l C f p b ζ ν s k x)

namespace SectionPhase

/-- The integral over the marks with the phase of the section. -/
theorem sectionWave_eq (h : SectionPhase Ψ ζ ν H) (m : SectionMarks l C f p b) (k s : ℝ)
    (x : Plane × ℝ) : sectionWave l C f p b Ψ ζ ν H k s x =
      ∫ t : MarkParam V, wave k (timedPhase Ψ ζ ν (x.1, ((x.2, t), s))) *
        pairedAmplitude H (markAmplitude l C f p b) (x.1, ((x.2, t), s)) := by
  rw [sectionWave, innerAmplitude, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [timedPhase, fluxPhase, pairedAmplitude]
  by_cases h1 : H x = 0
  · simp [h1]
  by_cases h2 : markAmplitude l C f p b t = 0
  · simp [h2]
  rw [m.radialNorm_sub (h.unit x h1) h2]
  simp only [wave_add]
  ring

/-- The integral over the marks is jointly continuous. -/
theorem continuous_sectionWave (h : SectionPhase Ψ ζ ν H) (m : SectionMarks l C f p b) (k : ℝ) :
    Continuous fun z : ℝ × (Plane × ℝ) => sectionWave l C f p b Ψ ζ ν H k z.1 z.2 :=
  (((contDiff_wave k).continuous.comp h.length.continuous).comp continuous_snd).mul
    ((h.density.continuous.comp continuous_snd).mul (continuous_innerAmplitude_joint
      m.line.continuous m.line_compact m.shift.continuous m.shift_compact m.step.continuous p
        m.freq.continuous m.freq_compact h.slope.continuous h.dir.continuous k))

/-- The difference quotient of the integral over the marks as an integral over the marks. -/
theorem crossQuotient_sectionWave (h : SectionPhase Ψ ζ ν H) (m : SectionMarks l C f p b)
    (k s : ℝ) (x : Plane × ℝ) : crossQuotient (sectionWave l C f p b Ψ ζ ν H k s) x =
      ∫ t : MarkParam V, (wave k (timedPhase Ψ ζ ν (x.1, ((x.2, t), s))) *
        pairedAmplitude H (markAmplitude l C f p b) (x.1, ((x.2, t), s)) -
          wave k (timedPhase Ψ ζ ν (stretch crossUnit (-1) x.1, ((x.2, t), s))) *
            pairedAmplitude H (markAmplitude l C f p b)
              (stretch crossUnit (-1) x.1, ((x.2, t), s))) / (2 * (⟪x.1, crossUnit⟫ : ℂ)) := by
  have hi (w : Plane) : Integrable fun t : MarkParam V =>
      wave k (timedPhase Ψ ζ ν (w, ((x.2, t), s))) *
        pairedAmplitude H (markAmplitude l C f p b) (w, ((x.2, t), s)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((contDiff_wave k).continuous.comp (h.smooth.continuous.comp (by fun_prop))).mul
        (continuous_const.mul m.smooth.continuous :
          Continuous fun t => H (w, x.2) * markAmplitude l C f p b t)
    · exact (m.compact.mul_left (f := fun _ => H (w, x.2))).mul_left
  rw [crossQuotient, h.sectionWave_eq m, h.sectionWave_eq m, integral_div,
    integral_sub (hi _) (hi _), inner_crossUnit]
  rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The density vanishes outside a ball. -/
theorem exists_radius (h : SectionPhase Ψ ζ ν H) : ∃ R : ℝ, ∀ x, R < ‖x‖ → H x = 0 := by
  obtain ⟨R, hR⟩ := h.compact.isCompact.isBounded.exists_norm_le
  exact ⟨R, fun x hx => image_eq_zero_of_notMem_tsupport fun h1 => absurd (hR x h1) (not_le.mpr hx)⟩

/-- **The difference quotient of the integral over the marks** is bounded by a multiple of the
frequency, for short times in a bounded interval. -/
theorem exists_quotient_bound (h : SectionPhase Ψ ζ ν H) (m : SectionMarks l C f p b) (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℝ, 1 ≤ k → ∀ s : ℝ, |s| ≤ r → ∀ x : Plane × ℝ, x.1 0 ≠ 0 →
      ‖crossQuotient (sectionWave l C f p b Ψ ζ ν H k s) x‖ ≤ B * k := by
  obtain ⟨R, hR⟩ := h.exists_radius
  let T := markAmplitude l C f p b
  have hG : ContDiff ℝ ∞ (pairedAmplitude H T) :=
    (h.density.comp (by fun_prop)).mul (m.smooth.comp (by fun_prop))
  have hA : IsCompact ((Metric.closedBall (0 : ℝ) R ×ˢ tsupport T) ×ˢ
      Metric.closedBall (0 : ℝ) r) :=
    ((isCompact_closedBall _ _).prod m.compact.isCompact).prod (isCompact_closedBall _ _)
  obtain ⟨B, hB, hb⟩ := RowEvaluation.exists_quotient_bound h.smooth hG norm_crossUnit R hA
  refine ⟨B * volume.real (tsupport T), by positivity, fun k hk s hs x hx => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  rcases lt_or_ge R ‖x‖ with h1 | h1
  · rw [crossQuotient_eq_zero (fun x hx => by simp [sectionWave, hR x hx]) h1, norm_zero]
    positivity
  rw [h.crossQuotient_sectionWave m, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := tsupport T) fun t ht => by
      have h2 : markAmplitude l C f p b t = 0 := image_eq_zero_of_notMem_tsupport ht
      simp [pairedAmplitude, h2]]
  refine (norm_setIntegral_le_of_norm_le_const m.compact.isCompact.measure_lt_top fun t ht =>
    hb k hk ((x.2, t), s) ⟨⟨?_, ht⟩, ?_⟩ x.1 ((norm_fst_le x).trans h1) ?_).trans_eq (by ring)
  · exact mem_closedBall_zero_iff.mpr ((norm_snd_le x).trans h1)
  · exact mem_closedBall_zero_iff.mpr hs
  · rwa [inner_crossUnit]

end SectionPhase

/-- The integral over the marks and the short time against the law `κ`. -/
def sectionMoment (a : Plane → ℂ) (l : ℝ → ℂ) (C : V → ℂ) (f : ℝ → ℝ) (p : V) (b : V → ℂ)
    (Ψ ζ : Plane × ℝ → ℝ) (ν : Plane × ℝ → V) (H : Plane × ℝ → ℂ) (κ : ℝ → ℂ) (k : ℝ)
    (x : Plane × ℝ) : ℂ :=
  ∫ s, κ s * (wave k s * (apertureTransform a k x.1 * sectionWave l C f p b Ψ ζ ν H k s x))

section

variable {a : Plane → ℂ} (h : SectionPhase Ψ ζ ν H) (m : SectionMarks l C f p b)
  (ha : Continuous a) (hac : HasCompactSupport a)

include h m ha hac

/-- The integral over the marks and the short time is continuous. -/
theorem continuous_sectionMoment {κ : ℝ → ℂ} (hκ : Continuous κ) (hκc : HasCompactSupport κ)
    (k : ℝ) : Continuous (sectionMoment a l C f p b Ψ ζ ν H κ k) := by
  have h1 : sectionMoment a l C f p b Ψ ζ ν H κ k = fun x => ∫ s in tsupport κ, κ s * (wave k s *
      (apertureTransform a k x.1 * sectionWave l C f p b Ψ ζ ν H k s x)) := by
    funext x
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
  rw [h1]
  refine continuous_parametric_integral_of_continuous ?_ hκc.isCompact
  exact (hκ.comp continuous_snd).mul (((contDiff_wave k).continuous.comp continuous_snd).mul
    (((continuous_apertureTransform ha hac k).comp (continuous_fst.comp continuous_fst)).mul
      ((h.continuous_sectionWave m k).comp (continuous_snd.prodMk continuous_fst))))

omit ha hac in
/-- The quotient of the moment is the moment of the quotient. -/
theorem crossQuotient_sectionMoment (heven : ∀ k w, apertureTransform a k
    (stretch crossUnit (-1) w) = apertureTransform a k w) {κ : ℝ → ℂ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) (k : ℝ) (x : Plane × ℝ) :
    crossQuotient (sectionMoment a l C f p b Ψ ζ ν H κ k) x = ∫ s, κ s * (wave k s *
      (apertureTransform a k x.1 * crossQuotient (sectionWave l C f p b Ψ ζ ν H k s) x)) := by
  have hi (y : Plane × ℝ) : Integrable fun s => κ s * (wave k s *
      (apertureTransform a k y.1 * sectionWave l C f p b Ψ ζ ν H k s y)) :=
    (hκ.mul ((contDiff_wave k).continuous.mul (continuous_const.mul
      ((h.continuous_sectionWave m k).comp (by fun_prop : Continuous fun s : ℝ =>
        (s, y)))))).integrable_of_hasCompactSupport hκc.mul_right
  rw [crossQuotient, sectionMoment, sectionMoment, ← integral_sub (hi _) (hi _), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [crossQuotient, crossFlip, heven]
  ring

/-- The principal value of the integral over the marks is continuous in the short time. -/
theorem continuous_cross_time {k : ℝ} (hk : 1 ≤ k) : Continuous fun s => ∫ x : Plane × ℝ,
    apertureTransform a k x.1 * crossQuotient (sectionWave l C f p b Ψ ζ ν H k s) x := by
  obtain ⟨R, hR⟩ := h.exists_radius
  have hk0 : 0 < k := one_pos.trans_le hk
  rw [continuous_iff_continuousAt]
  intro s₀
  obtain ⟨B, hB, hb⟩ := h.exists_quotient_bound m (|s₀| + 1)
  have hE (s : ℝ) : Continuous (sectionWave l C f p b Ψ ζ ν H k s) :=
    (h.continuous_sectionWave m k).comp (by fun_prop : Continuous fun x : Plane × ℝ => (s, x))
  refine continuousAt_of_dominated (bound := (Metric.closedBall (0 : Plane × ℝ) R).indicator
    fun _ => (∫ y, ‖a y‖) * (B * k)) (Eventually.of_forall fun s => ?_) ?_ ?_ (ae_of_all _ ?_)
  · exact (((continuous_apertureTransform ha hac k).comp continuous_fst).measurable.mul
      (measurable_crossQuotient (hE s))).aestronglyMeasurable
  · have h1 : ∀ᶠ s : ℝ in 𝓝 s₀, |s| < |s₀| + 1 :=
      continuous_abs.continuousAt.eventually_lt continuousAt_const (by linarith)
    filter_upwards [h1] with s hs
    filter_upwards [ae_coord_ne_zero] with x hx
    by_cases hxR : x ∈ Metric.closedBall (0 : Plane × ℝ) R
    · rw [indicator_of_mem hxR, norm_mul]
      exact mul_le_mul (norm_apertureTransform_le a k x.1) (hb k hk s hs.le x hx) (norm_nonneg _)
        (integral_nonneg fun y => norm_nonneg _)
    · rw [indicator_of_notMem hxR, crossQuotient_eq_zero (fun y hy => by
        simp [sectionWave, hR y hy]) (not_le.mp (mt mem_closedBall_zero_iff.mpr hxR)), mul_zero,
          norm_zero]
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  · intro x
    have h1 (y : Plane × ℝ) : Continuous fun s => sectionWave l C f p b Ψ ζ ν H k s y :=
      (h.continuous_sectionWave m k).comp (by fun_prop : Continuous fun s : ℝ => (s, y))
    exact (continuous_const.mul (((h1 x).sub (h1 _)).div_const _)).continuousAt

/-- **Exchange of the principal value and the integral over the short time.** -/
theorem integral_cross_moment (heven : ∀ k w, apertureTransform a k
    (stretch crossUnit (-1) w) = apertureTransform a k w) {κ : ℝ → ℂ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) {k : ℝ} (hk : 1 ≤ k) :
    ∫ x, crossQuotient (sectionMoment a l C f p b Ψ ζ ν H κ k) x = ∫ s, κ s * (wave k s *
      ∫ x : Plane × ℝ, apertureTransform a k x.1 *
        crossQuotient (sectionWave l C f p b Ψ ζ ν H k s) x) := by
  obtain ⟨R, hR⟩ := h.exists_radius
  obtain ⟨r, hr⟩ := hκc.isCompact.isBounded.exists_norm_le
  obtain ⟨B, hB, hb⟩ := h.exists_quotient_bound m r
  let g : (Plane × ℝ) × ℝ → ℂ := fun z => κ z.2 * (wave k z.2 * (apertureTransform a k z.1.1 *
    crossQuotient (sectionWave l C f p b Ψ ζ ν H k z.2) z.1))
  have hgm : Measurable g := by
    have h1 := h.continuous_sectionWave m k
    have h2 : Continuous fun z : (Plane × ℝ) × ℝ => (2 * ((z.1.1 0 : ℝ) : ℂ)) := by fun_prop
    have h3 : Measurable fun z : (Plane × ℝ) × ℝ =>
        crossQuotient (sectionWave l C f p b Ψ ζ ν H k z.2) z.1 :=
      ((h1.comp (continuous_snd.prodMk continuous_fst)).sub (h1.comp (continuous_snd.prodMk
        (continuous_crossFlip.comp continuous_fst)))).measurable.div h2.measurable
    exact (hκ.comp continuous_snd).measurable.mul
      (((contDiff_wave k).continuous.comp continuous_snd).measurable.mul
        (((continuous_apertureTransform ha hac k).comp
          (continuous_fst.comp continuous_fst)).measurable.mul h3))
  have hbound : Integrable (fun z : (Plane × ℝ) × ℝ => (Metric.closedBall (0 : Plane × ℝ)
      R).indicator (fun _ => (∫ y, ‖a y‖) * (B * k)) z.1 * ‖κ z.2‖)
        ((volume : Measure (Plane × ℝ)).prod volume) :=
    ((integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const
      (isCompact_closedBall _ _).measure_lt_top.ne)).mul_prod
        (hκ.integrable_of_hasCompactSupport hκc).norm
  have hne : ∀ᵐ z ∂((volume : Measure (Plane × ℝ)).prod (volume : Measure ℝ)), z.1.1 0 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae ae_coord_ne_zero
  have hi : Integrable g ((volume : Measure (Plane × ℝ)).prod volume) := by
    refine hbound.mono' hgm.aestronglyMeasurable ?_
    filter_upwards [hne] with z hz
    by_cases h1 : κ z.2 = 0
    · simp [g, h1]
    have h2 : |z.2| ≤ r := hr _ (subset_tsupport κ h1)
    by_cases hxR : z.1 ∈ Metric.closedBall (0 : Plane × ℝ) R
    · rw [indicator_of_mem hxR]
      simp only [g, norm_mul, norm_wave, one_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (norm_apertureTransform_le a k _)
        (hb k hk _ h2 _ hz) (norm_nonneg _) (integral_nonneg fun y => norm_nonneg _))
          (norm_nonneg _)
    · simp only [g]
      rw [indicator_of_notMem hxR, crossQuotient_eq_zero (fun y hy => by
        simp [sectionWave, hR y hy]) (not_le.mp (mt mem_closedBall_zero_iff.mpr hxR))]
      simp
  simp only [crossQuotient_sectionMoment h m heven hκ hκc k]
  rw [integral_integral_swap (f := fun x s => g (x, s)) hi]
  simp only [g, integral_const_mul]

omit ha hac in
/-- The principal value of the integral over the marks is the integral of the paired family. -/
theorem integral_poleFamilyTerm {k s : ℝ} (hi : Integrable (poleFamilyTerm crossUnit a
    (timedPhase Ψ ζ ν) (pairedAmplitude H (markAmplitude l C f p b)) k s)
      ((volume : Measure (FluxParam V)).prod volume)) :
    ∫ z, poleFamilyTerm crossUnit a (timedPhase Ψ ζ ν) (pairedAmplitude H
      (markAmplitude l C f p b)) k s z ∂((volume : Measure (FluxParam V)).prod volume) =
        ∫ x : Plane × ℝ, apertureTransform a k x.1 *
          crossQuotient (sectionWave l C f p b Ψ ζ ν H k s) x := by
  let g := (MeasurableEquiv.prodAssoc (α := Plane) (β := ℝ) (γ := MarkParam V)).trans
    MeasurableEquiv.prodComm
  have hg : MeasurePreserving g (((volume : Measure Plane).prod (volume : Measure ℝ)).prod
      (volume : Measure (MarkParam V))) ((volume : Measure (FluxParam V)).prod volume) :=
    Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc _ _ _)
  refine (hg.integral_comp' _).symm.trans ((integral_prod _
    (hg.integrable_comp_of_integrable hi)).trans ?_)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [h.crossQuotient_sectionWave m, ← integral_const_mul]
  rfl

end

/-- **The first moment across the pole.** The principal value of the integral over the marks and
the short time is the first moment of the law times the integral over the closed directions. The
difference quotient is bounded by a multiple of the frequency. -/
theorem PoleSection.exists_cross_moment (h : PoleSection crossUnit S S' Ψ ζ ν H ε)
    (m : SectionMarks l C f p b) (hS : S p = p) (hS' : S' p = p) (hV : finrank ℝ V = 3)
    {a : Plane → ℂ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) {R : ℝ} (hR : 0 < R)
    (hone : ∀ y, ‖y‖ < R → a y = 1) (heven : ∀ k w, apertureTransform a k
      (stretch crossUnit (-1) w) = apertureTransform a k w) :
    ∃ η : ℝ, 0 < η ∧ (∃ B : ℝ, 0 ≤ B ∧ ∀ κ : ℝ → ℂ, Continuous κ → tsupport κ ⊆ Icc (-η) η →
        ∀ k : ℝ, 1 ≤ k → ∀ x : Plane × ℝ, x.1 0 ≠ 0 →
          ‖crossQuotient (sectionMoment a l C f p b Ψ ζ ν H κ k) x‖ ≤ B * k * ∫ s, ‖κ s‖) ∧
      ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ κ : ℝ → ℂ, Continuous κ → tsupport κ ⊆ Icc (-η) η →
        ∀ k : ℝ, 1 ≤ k → ‖((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
          (∫ x, crossQuotient (sectionMoment a l C f p b Ψ ζ ν H κ k) x) -
            ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * ((∫ s : ℝ, (s : ℂ) * κ s) *
              ∫ u : ℝ, wave k (Ψ (0, u)) * (crossDeriv crossUnit H (0, u) *
                ((⟪ν (0, u), p⟫ : ℝ) : ℂ)))‖ ≤ D / k ^ N * ∫ s, ‖κ s‖ := by
  have hs := h.toSectionPhase
  obtain ⟨η, hη, hflux⟩ := h.exists_pole_flux m hS hS' ha hac hR hone
  obtain ⟨B, hB, hb⟩ := hs.exists_quotient_bound m η
  have hκc {κ : ℝ → ℂ} (hκs : tsupport κ ⊆ Icc (-η) η) : HasCompactSupport κ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  refine ⟨η, hη, ⟨(∫ y, ‖a y‖) * B, by positivity, fun κ hκ hκs k hk x hx => ?_⟩, fun N => ?_⟩
  · have hk0 : 0 < k := one_pos.trans_le hk
    rw [crossQuotient_sectionMoment hs m heven hκ (hκc hκs)]
    refine (norm_integral_le_of_norm_le ((hκ.integrable_of_hasCompactSupport
      (hκc hκs)).norm.const_mul ((∫ y, ‖a y‖) * B * k)) (ae_of_all _ fun s => ?_)).trans_eq
        (integral_const_mul _ _)
    by_cases h1 : κ s = 0
    · simp [h1]
    have h2 : |s| ≤ η := abs_le.mpr (hκs (subset_tsupport κ h1))
    rw [norm_mul, norm_mul, norm_wave, one_mul, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (mul_le_mul (norm_apertureTransform_le a k _) (hb k hk s h2 x hx) (norm_nonneg _)
      (integral_nonneg fun y => norm_nonneg _)).trans_eq (by ring)
  · obtain ⟨D, hD, h1⟩ := hflux (N + 3)
    refine ⟨D, hD, fun κ hκ hκs k hk => ?_⟩
    rw [integral_cross_moment hs m ha.continuous hac heven hκ (hκc hκs) hk]
    refine moment_bound (continuous_cross_time hs m ha.continuous hac hk) (one_pos.trans_le hk)
      (fun s hs' => ?_) hκ hκs
    obtain ⟨h2, h3⟩ := h1 s hs' k hk
    rw [integral_poleFamilyTerm hs m h2, hV, finrank_euclideanSpace_fin] at h3
    exact h3

end HearingTetrahedra.Wave.RowEvaluation
