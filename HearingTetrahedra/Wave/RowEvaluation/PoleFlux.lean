import HearingTetrahedra.Wave.RowEvaluation.FluxMatching
import HearingTetrahedra.Wave.RowEvaluation.PoleSymmetry

/-!
# The flux at a section across a simple pole

The density of the front has a simple pole on a hyperplane of transverse frequencies. The marks
at the section are paired over the reflection in this hyperplane. Up to every power of the
frequency only the closed directions remain, with the derivative of the numerator across the
hyperplane as density. The slope of the phase does not contribute, since it is odd along the
closed directions.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace W] [BorelSpace W] [MeasurableSpace V] [BorelSpace V]

/-- The cutoffs of the marks at a section: the longitudinal aperture `l`, the aperture `C` of the
displacement, the step function `f` along `p` and the cutoff `b` of the relative frequency. The
apertures of the displacement and of the relative frequency depend only on the norm. -/
structure SectionMarks (l : ℝ → ℂ) (C : V → ℂ) (f : ℝ → ℝ) (p : V) (b : V → ℂ) :
    Prop where
  /-- The longitudinal aperture is smooth. -/
  line : ContDiff ℝ ∞ l
  /-- The longitudinal aperture has compact support. -/
  line_compact : HasCompactSupport l
  /-- The aperture of the displacement is smooth. -/
  shift : ContDiff ℝ ∞ C
  /-- The aperture of the displacement has compact support. -/
  shift_compact : HasCompactSupport C
  /-- The aperture of the displacement is one near the origin. -/
  shift_one : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ r, ‖r‖ < ρ₀ → C r = 1
  /-- The step function is smooth. -/
  step : ContDiff ℝ ∞ f
  /-- The step function increases from zero to one where the longitudinal aperture is one, also
  after a displacement. -/
  step_ends : ∃ r₁ ρ : ℝ, (∀ z ≤ -r₁, f z = 0) ∧ (∀ z, r₁ ≤ z → f z = 1) ∧
    (∀ z, |z| ≤ r₁ + ρ → l z = 1) ∧ tsupport C ⊆ Metric.closedBall 0 ρ
  /-- The longitudinal direction is a unit vector. -/
  unit : ‖p‖ = 1
  /-- The cutoff of the relative frequency is smooth. -/
  freq : ContDiff ℝ ∞ b
  /-- The cutoff of the relative frequency has small support. -/
  freq_support : tsupport b ⊆ Metric.ball 0 (1 / 4)
  /-- The cutoff of the relative frequency is one near the origin. -/
  freq_one : b =ᶠ[𝓝 0] 1
  /-- The aperture of the displacement is invariant under isometries. -/
  shift_map : ∀ (S : V ≃ₗᵢ[ℝ] V) (r : V), C (S r) = C r
  /-- The cutoff of the relative frequency is invariant under isometries. -/
  freq_map : ∀ (S : V ≃ₗᵢ[ℝ] V) (r : V), b (S r) = b r

namespace SectionMarks

variable {l : ℝ → ℂ} {C : V → ℂ} {f : ℝ → ℝ} {p : V} {b : V → ℂ}

omit [MeasurableSpace V] [BorelSpace V] in
/-- The cutoff of the relative frequency has compact support. -/
theorem freq_compact (m : SectionMarks l C f p b) : HasCompactSupport b :=
  (isCompact_closedBall (0 : V) (1 / 4)).of_isClosed_subset (isClosed_tsupport _)
    (m.freq_support.trans Metric.ball_subset_closedBall)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The amplitude of the marks is smooth. -/
theorem smooth (m : SectionMarks l C f p b) : ContDiff ℝ ∞ (markAmplitude l C f p b) :=
  contDiff_markAmplitude m.line m.shift m.step p m.freq

omit [MeasurableSpace V] [BorelSpace V] in
/-- The amplitude of the marks has compact support. -/
theorem compact (m : SectionMarks l C f p b) : HasCompactSupport (markAmplitude l C f p b) :=
  (m.line_compact.isCompact.prod (m.shift_compact.isCompact.prod
    m.freq_compact.isCompact)).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_markAmplitude l C f p b)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The smooth norm equals the norm on the support of the amplitude, for unit vectors. -/
theorem radialNorm_sub (m : SectionMarks l C f p b) {ν : V} (hν : ‖ν‖ = 1) {t : ℝ × (V × V)}
    (ht : markAmplitude l C f p b t ≠ 0) : radialNorm (ν - t.2.2) = ‖ν - t.2.2‖ := by
  apply radialNorm_eq
  have h1 := mem_ball_zero_iff.mp
    (m.freq_support (tsupport_markAmplitude l C f p b (subset_tsupport _ ht)).2.2)
  have h2 := norm_sub_norm_le ν t.2.2
  rw [hν] at h2
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The amplitude of the marks is invariant under isometries that fix the longitudinal
direction. -/
theorem amplitude_map (m : SectionMarks l C f p b) {S : V ≃ₗᵢ[ℝ] V} (hS : S p = p)
    (z : ℝ) (r w : V) :
    markAmplitude l C f p b (z, (S r, S w)) = markAmplitude l C f p b (z, (r, w)) := by
  have h1 : ⟪S r, p⟫ = ⟪r, p⟫ := by
    conv_lhs => rw [← hS]
    exact S.inner_map_map r p
  simp only [markAmplitude, m.shift_map, m.freq_map, h1]

end SectionMarks

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- **The closed directions.** The integral over the marks at the closed directions gives the first
order of the short time. -/
theorem exists_closed_flux {l : ℝ → ℂ} {C : V → ℂ} {f : ℝ → ℝ} {p : V} {b : V → ℂ}
    (m : SectionMarks l C f p b) {Ψ ζ : W × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ)
    {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν) :
    ∃ η : ℝ, 0 < η ∧ ∀ h : ℝ → ℂ, Continuous h → HasCompactSupport h →
      (∀ u, h u ≠ 0 → ‖ν (0, u)‖ = 1 ∧ ζ (0, u) = 0) →
      ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, |s| ≤ η → ∀ k : ℝ, 1 ≤ k →
        ‖(∫ q : FluxParam V, wave k (timedPhase Ψ ζ ν (0, (q, s))) *
            (h q.1 * markAmplitude l C f p b q.2)) -
          ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ V * ((s : ℂ) * wave k (-s) *
            ∫ u : ℝ, wave k (Ψ (0, u)) * (h u * ((⟪ν (0, u), p⟫ : ℝ) : ℂ)))‖ ≤ D / k ^ N := by
  obtain ⟨ρ₀, hρ₀, hC1⟩ := m.shift_one
  obtain ⟨r₁, ρ, h0, h1, hl1, hCs⟩ := m.step_ends
  obtain ⟨η, hη, hmoment⟩ := exists_moment_bound p m.shift m.shift_compact hρ₀ hC1
  refine ⟨η, hη, fun h hh hhc hu N => ?_⟩
  obtain ⟨D, hb⟩ := hmoment b m.freq m.freq_support m.freq_one N
  have hhi : Integrable h := hh.integrable_of_hasCompactSupport hhc
  let I := ∫ u, ‖h u‖
  have hI : 0 ≤ I := integral_nonneg fun u => norm_nonneg _
  refine ⟨|D| * I, by positivity, fun s hs k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  let T := markAmplitude l C f p b
  let c : ℂ := ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ V
  let M : ℝ → ℂ := fun u => ∫ r, C r * (((⟪r, p⟫ : ℝ) : ℂ) * shortKernel b (ν (0, u)) s k r)
  let g : FluxParam V → ℂ := fun q => wave k (timedPhase Ψ ζ ν (0, (q, s))) * (h q.1 * T q.2)
  have hg : Continuous g := (hw.comp ((contDiff_timedPhase hΨ hζ hν).continuous.comp
    (by fun_prop))).mul ((hh.comp continuous_fst).mul (m.smooth.continuous.comp continuous_snd))
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (hhc.isCompact.prod m.compact.isCompact) fun q hq => ?_
    by_contra h2
    exact hq ⟨subset_tsupport h fun h3 => h2 (by simp [g, h3]),
      subset_tsupport T fun h3 => h2 (by simp [g, h3])⟩
  have hi : Integrable g ((volume : Measure ℝ).prod volume) :=
    hg.integrable_of_hasCompactSupport hgc
  have hin (u : ℝ) : ∫ t, g (u, t) = wave k (Ψ (0, u)) * (h u * -M u) := by
    by_cases h2 : h u = 0
    · simp [g, h2]
    obtain ⟨h3, h4⟩ := hu u h2
    simp only [M]
    rw [← integral_closed_marks m.line.continuous m.line_compact m.shift.continuous m.shift_compact
      m.step.continuous h0 h1 hl1 m.unit hCs m.freq.continuous m.freq_compact (ν (0, u)) s k,
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : markAmplitude l C f p b t = 0
    · simp [g, T, ht]
    simp only [g, T, timedPhase, fluxPhase, h4, m.radialNorm_sub h3 ht, mul_zero, zero_add]
    simp only [wave_add]
    ring
  have hline : Continuous fun u : ℝ => ((0 : W), u) := by fun_prop
  have hi₂ : Integrable fun u => c * ((s : ℂ) * wave k (-s)) *
      (wave k (Ψ (0, u)) * (h u * ((⟪ν (0, u), p⟫ : ℝ) : ℂ))) :=
    (((hw.comp (hΨ.continuous.comp hline)).mul (hh.mul (Complex.continuous_ofReal.comp
      ((hν.continuous.comp hline).inner continuous_const)))).integrable_of_hasCompactSupport
        hhc.mul_right.mul_left).const_mul _
  have he : ∫ q, g q = ∫ u, ∫ t, g (u, t) := integral_prod _ hi
  change ‖(∫ q, g q) - c * ((s : ℂ) * wave k (-s) * ∫ u, _)‖ ≤ _
  rw [he, ← mul_assoc, ← integral_const_mul, ← integral_sub hi.integral_prod_left hi₂]
  refine (norm_integral_le_of_norm_le (hhi.norm.const_mul (|D| / k ^ N))
    (ae_of_all _ fun u => ?_)).trans_eq (by rw [integral_const_mul]; ring)
  rw [hin]
  by_cases h2 : h u = 0
  · simp [h2]
  have h3 := hb (ν (0, u)) s (hu u h2).1 hs k hk
  have h4 : wave k (Ψ (0, u)) * (h u * -M u) - c * ((s : ℂ) * wave k (-s)) *
      (wave k (Ψ (0, u)) * (h u * ((⟪ν (0, u), p⟫ : ℝ) : ℂ))) =
        -(wave k (Ψ (0, u)) * h u) *
          (M u + c * (((s * ⟪ν (0, u), p⟫ : ℝ) : ℂ) * wave k (-s))) := by
    push_cast
    ring
  rw [h4, norm_mul, norm_neg, norm_mul, norm_wave, one_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (h3.trans ?_) (norm_nonneg _)
  gcongr
  exact le_abs_self _

/-- The phase, the directions and the density `H` at a section. The length `Ψ` of the closed path is
critical along the closed directions only at the centre. -/
structure SectionPhase (Ψ ζ : W × ℝ → ℝ) (ν : W × ℝ → V) (H : W × ℝ → ℂ) : Prop where
  /-- The length of the closed path is smooth. -/
  length : ContDiff ℝ ∞ Ψ
  /-- The longitudinal difference is smooth. -/
  slope : ContDiff ℝ ∞ ζ
  /-- The directions are smooth. -/
  dir : ContDiff ℝ ∞ ν
  /-- The density is smooth. -/
  density : ContDiff ℝ ∞ H
  /-- The density has compact support. -/
  compact : HasCompactSupport H
  /-- The directions are unit vectors where the density does not vanish. -/
  unit : ∀ x, H x ≠ 0 → ‖ν x‖ = 1
  /-- The length is stationary in the transverse frequency at the centre. -/
  length_zero : ∀ w : W, fderiv ℝ Ψ 0 (w, 0) = 0
  /-- The longitudinal difference is stationary in the transverse frequency at the centre. -/
  slope_zero : ∀ w : W, fderiv ℝ ζ 0 (w, 0) = 0
  /-- The longitudinal difference vanishes at the closed directions. -/
  slope_closed : ∀ u, (0, u) ∈ tsupport H → ζ (0, u) = 0
  /-- The longitudinal difference is stationary along the closed directions. -/
  slope_crit : ∀ u, (0, u) ∈ tsupport H → fderiv ℝ ζ (0, u) (0, 1) = 0
  /-- The centre is the only critical closed direction. -/
  length_crit : ∀ u, u ≠ 0 → (0, u) ∈ tsupport H → fderiv ℝ Ψ (0, u) (0, 1) ≠ 0

/-- The section when the front has a simple pole on the hyperplane orthogonal to `e` of the
transverse frequencies; `H` is the numerator. Along the closed directions near the centre the
length and the numerator are even in the circle coordinate, and the slopes across the hyperplane
are odd. The directions follow the reflection `S`. Their slope across the hyperplane is odd up to
a part that changes its sign under the reflection `S'`, which fixes the closed directions. -/
structure PoleSection (e : W) (S S' : V ≃ₗᵢ[ℝ] V) (Ψ ζ : W × ℝ → ℝ) (ν : W × ℝ → V)
    (H : W × ℝ → ℂ) (ε : ℝ) : Prop extends SectionPhase Ψ ζ ν H where
  /-- The normal of the hyperplane is a unit vector. -/
  normal : ‖e‖ = 1
  /-- The radius near the centre is positive. -/
  radius : 0 < ε
  /-- The first isometry is a reflection. -/
  involution : ∀ x, S (S x) = x
  /-- The numerator is even. -/
  density_even : ∀ u, |u| < ε → H (0, -u) = H (0, u)
  /-- The length is even. -/
  length_even : ∀ u, |u| < ε → Ψ (0, -u) = Ψ (0, u)
  /-- The slope of the length across the hyperplane is odd. -/
  length_odd : ∀ u, |u| < ε → crossDeriv e Ψ (0, -u) = -crossDeriv e Ψ (0, u)
  /-- The slope of the longitudinal difference across the hyperplane is odd. -/
  slope_odd : ∀ u, |u| < ε → crossDeriv e ζ (0, -u) = -crossDeriv e ζ (0, u)
  /-- The closed directions follow the first reflection. -/
  dir_even : ∀ u, |u| < ε → ν (0, -u) = S (ν (0, u))
  /-- The closed directions are fixed by the second isometry. -/
  dir_second : ∀ u, |u| < ε → S' (ν (0, u)) = ν (0, u)
  /-- The even part of the slope of the directions changes its sign under the second isometry. -/
  dir_odd : ∀ u, |u| < ε → S' (crossDeriv e ν (0, u) + S (crossDeriv e ν (0, -u))) =
    -(crossDeriv e ν (0, u) + S (crossDeriv e ν (0, -u)))

namespace SectionPhase

variable {Ψ ζ : W × ℝ → ℝ} {ν : W × ℝ → V} {H : W × ℝ → ℂ}
  {l : ℝ → ℂ} {C : V → ℂ} {f : ℝ → ℝ} {p : V} {b : V → ℂ}

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [MeasurableSpace W] [BorelSpace W]
  [MeasurableSpace V] [BorelSpace V] in
/-- The phase is smooth. -/
theorem smooth (h : SectionPhase Ψ ζ ν H) : ContDiff ℝ ∞ (timedPhase Ψ ζ ν) :=
  contDiff_timedPhase h.length h.slope h.dir

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [MeasurableSpace W] [BorelSpace W]
  [MeasurableSpace V] [BorelSpace V] in
/-- The directions are unit vectors on the support of the numerator. -/
theorem unit_support (h : SectionPhase Ψ ζ ν H) {x : W × ℝ} (hx : x ∈ tsupport H) :
    ‖ν x‖ = 1 := by
  have h1 : IsClosed {x | ‖ν x‖ = 1} := isClosed_eq h.dir.continuous.norm continuous_const
  exact closure_minimal (fun x hx => h.unit x hx) h1 hx

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [MeasurableSpace V]
  [BorelSpace V] in
/-- The parameters of the closed directions and the marks form a compact set. -/
theorem compact_params (h : SectionPhase Ψ ζ ν H) (m : SectionMarks l C f p b) :
    IsCompact {q : FluxParam V | (0, q.1) ∈ tsupport H ∧
      q.2 ∈ tsupport (markAmplitude l C f p b)} := by
  have h1 : IsCompact {u : ℝ | ((0 : W), u) ∈ tsupport H} :=
    (h.compact.isCompact.image continuous_snd).of_isClosed_subset
      ((isClosed_tsupport H).preimage (by fun_prop)) fun u hu => ⟨(0, u), hu, rfl⟩
  exact h1.prod m.compact.isCompact

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [MeasurableSpace W] [BorelSpace W]
  [MeasurableSpace V] [BorelSpace V] in
/-- At the time zero the phase is critical along the closed directions only at the centre. -/
theorem centre_of_critical (h : SectionPhase Ψ ζ ν H) {q : FluxParam V}
    (hq : (0, q.1) ∈ tsupport H)
    (h0 : fderiv ℝ (timedPhase Ψ ζ ν) (0, (q, 0)) (0, ((1, 0), 0)) = 0) : q.1 = 0 := by
  by_contra h1
  refine h.length_crit _ h1 hq ?_
  have h2 := fderiv_timedPhase_zero h.length h.slope h.dir 0 q.1 q.2 0 1
  rw [h.slope_crit _ hq, mul_zero, zero_add] at h2
  exact h2.symm.trans h0

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [MeasurableSpace V]
  [BorelSpace V] in
/-- **Small times.** Critical points along the closed directions have a small transverse position,
and they are near the centre. -/
theorem exists_small_time (h : SectionPhase Ψ ζ ν H) (m : SectionMarks l C f p b) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ q : FluxParam V, (0, q.1) ∈ tsupport H →
      q.2 ∈ tsupport (markAmplitude l C f p b) → ∀ s : ℝ, |s| ≤ η →
        fderiv ℝ (timedPhase Ψ ζ ν) (0, (q, s)) (0, ((1, 0), 0)) = 0 →
          4 * ‖(fderiv ℝ (timedPhase Ψ ζ ν) (0, (q, s))).comp
            (ContinuousLinearMap.inl ℝ W (FluxParam V × ℝ))‖ < R ∧ |q.1| < ε / 4 := by
  let F := timedPhase Ψ ζ ν
  have hF : Continuous fun x : FluxParam V × ℝ => fderiv ℝ F (0, x) :=
    (h.smooth.continuous_fderiv (by simp)).comp (by fun_prop)
  let B : Set (FluxParam V × ℝ) := {x | fderiv ℝ F (0, x) (0, ((1, 0), 0)) = 0 ∧
    (R ≤ 4 * ‖(fderiv ℝ F (0, x)).comp (ContinuousLinearMap.inl ℝ W (FluxParam V × ℝ))‖ ∨
      ε / 4 ≤ |x.1.1|)}
  have hB : IsClosed B := (isClosed_eq (hF.clm_apply continuous_const) continuous_const).inter
    ((isClosed_le continuous_const (continuous_const.mul
      (hF.clm_comp continuous_const).norm)).union (isClosed_le continuous_const
        (by fun_prop : Continuous fun x : FluxParam V × ℝ => |x.1.1|)))
  obtain ⟨η, hη, hfree⟩ := exists_time_free (h.compact_params m) hB fun q hq hqB => by
    have h1 := h.centre_of_critical hq.1 hqB.1
    rcases hqB.2 with h2 | h2
    · have h3 : (fderiv ℝ F (0, (q, 0))).comp
          (ContinuousLinearMap.inl ℝ W (FluxParam V × ℝ)) = 0 := by
        ext w
        have h4 := fderiv_timedPhase_zero h.length h.slope h.dir 0 q.1 q.2 w 0
        rw [h1] at h4
        have h5 : ((0 : W), (0 : ℝ)) = 0 := rfl
        rw [h5, h.slope_zero, h.length_zero, mul_zero, zero_add] at h4
        have h6 : q = ((0 : ℝ), q.2) := Prod.ext h1 rfl
        rw [h6]
        exact h4
      rw [h3, norm_zero, mul_zero] at h2
      linarith
    · simp only [h1, abs_zero] at h2
      linarith
  refine ⟨η, hη, fun q hq ht s hs h0 => ?_⟩
  by_contra h1
  refine hfree q ⟨hq, ht⟩ s hs ⟨h0, ?_⟩
  rw [not_and_or, not_lt, not_lt] at h1
  exact h1

end SectionPhase

end HearingTetrahedra.Wave.RowEvaluation
