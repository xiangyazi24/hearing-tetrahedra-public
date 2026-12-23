import HearingTetrahedra.Wave.RowEvaluation.FluxFubini

/-!
# The flux at a section

Two families of plane waves meet at a section of a periodic ray, separated by a free gap of
short length `s`. The marks on the two sides of the section carry the increase of a step
function along the ray. Up to every power of the frequency, uniformly in `s`, only the closed
directions remain, and the gap contributes the factor `s ⟪ν, p⟫`, where `ν` is the direction of
the wave and `p` is the direction of the ray.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace W] [BorelSpace W] [MeasurableSpace V] [BorelSpace V]

/-- The integral over the displacement and the longitudinal position at a closed direction. -/
theorem integral_closed_marks {l : ℝ → ℂ} (hl : Continuous l) (hlc : HasCompactSupport l)
    {C : V → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : Continuous f)
    {r₁ ρ : ℝ} (h0 : ∀ z ≤ -r₁, f z = 0) (h1 : ∀ z, r₁ ≤ z → f z = 1)
    (hl1 : ∀ z, |z| ≤ r₁ + ρ → l z = 1) {p : V} (hp : ‖p‖ = 1)
    (hCs : tsupport C ⊆ Metric.closedBall 0 ρ) {b : V → ℂ} (hb : Continuous b)
    (hbc : HasCompactSupport b) (ν : V) (s k : ℝ) :
    ∫ t : ℝ × (V × V), wave k (⟪t.2.1, t.2.2⟫ + -(s * ‖ν - t.2.2‖)) * markAmplitude l C f p b t =
      -∫ r, C r * (((⟪r, p⟫ : ℝ) : ℂ) * shortKernel b ν s k r) := by
  have h2 := (integral_markAmplitude hl hlc hC hCc hf p hb hbc ν 0 s k).2
  have hw0 : wave k 0 = 1 := by simp [wave]
  simp only [mul_zero, hw0, one_mul] at h2
  rw [h2]
  let g : ℝ × V → ℂ := fun t => l t.1 * (C t.2 * ((f t.1 - f (t.1 + ⟪t.2, p⟫) : ℝ) : ℂ) *
    shortKernel b ν s k t.2)
  have hstep : Continuous fun t : ℝ × V => f t.1 - f (t.1 + ⟪t.2, p⟫) :=
    (hf.comp continuous_fst).sub (hf.comp (continuous_fst.add
      (continuous_snd.inner continuous_const)))
  have hg : Continuous g := (hl.comp continuous_fst).mul (((hC.comp continuous_snd).mul
    (Complex.continuous_ofReal.comp hstep)).mul
      ((continuous_shortKernel hb hbc ν s k).comp continuous_snd))
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (hlc.isCompact.prod hCc.isCompact) fun t ht => ?_
    by_cases h3 : t.1 ∈ tsupport l
    · have h4 : t.2 ∉ tsupport C := fun h4 => ht ⟨h3, h4⟩
      simp [g, image_eq_zero_of_notMem_tsupport h4]
    · simp [g, image_eq_zero_of_notMem_tsupport h3]
  have hi : Integrable g ((volume : Measure ℝ).prod volume) :=
    hg.integrable_of_hasCompactSupport hgc
  have h5 := integral_integral_swap (f := fun (z : ℝ) (r : V) => g (z, r)) hi
  simp only [g, integral_const_mul] at h5
  rw [h5, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  by_cases hr : r ∈ tsupport C
  · have h6 : |⟪r, p⟫| ≤ ρ := by
      have := abs_real_inner_le_norm r p
      rw [hp, mul_one] at this
      exact this.trans (mem_closedBall_zero_iff.mp (hCs hr))
    have h7 := integral_step_sub hf h0 h1 hl1 h6
    have h8 (z : ℝ) : l z * (C r * ((f z - f (z + ⟪r, p⟫) : ℝ) : ℂ) * shortKernel b ν s k r) =
        C r * shortKernel b ν s k r * (l z * ((f z - f (z + ⟪r, p⟫) : ℝ) : ℂ)) := by ring
    simp only [h8, integral_const_mul, h7]
    push_cast
    ring
  · simp [image_eq_zero_of_notMem_tsupport hr]

/-- The order of integration for the amplitude of the two marks. -/
private theorem integral_cutAmplitude {n : V → ℝ} (hn : Continuous n)
    (hn1 : ∀ v : V, 1 / 2 < ‖v‖ → n v = ‖v‖) {Ψ ζ : W × ℝ → ℝ} (hΨ : Continuous Ψ)
    (hζ : Continuous ζ) {ν : W × ℝ → V} (hν : Continuous ν) {H : W × ℝ → ℂ} (hH : Continuous H)
    (hHc : HasCompactSupport H) (hν1 : ∀ x, H x ≠ 0 → ‖ν x‖ = 1) {a : W → ℂ} (ha : Continuous a)
    (hac : HasCompactSupport a) {l : ℝ → ℂ} (hl : Continuous l) (hlc : HasCompactSupport l)
    {C : V → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : Continuous f)
    (p : V) {b : V → ℂ} (hb : Continuous b) (hbs : tsupport b ⊆ Metric.ball 0 (1 / 4))
    (hbc : HasCompactSupport b) (s k : ℝ) :
    ∫ x, wave k (Ψ x) * H x * cutAmplitude a l C f p b ζ ν s k x =
      ∫ q : FluxParam V, ∫ y, a y * planeSum (fluxPhase n Ψ ζ ν s)
        (fun x => H (x.1, x.2.1) * markAmplitude l C f p b x.2.2) k y q := by
  let T := markAmplitude l C f p b
  have hTs := tsupport_markAmplitude l C f p b
  have hTc : HasCompactSupport T :=
    (hlc.isCompact.prod (hCc.isCompact.prod hbc.isCompact)).of_isClosed_subset
      (isClosed_tsupport _) hTs
  have hT : Continuous T := (hl.comp continuous_fst).mul (((hC.comp (by fun_prop)).mul
    (Complex.continuous_ofReal.comp ((hf.comp continuous_fst).sub (hf.comp
      (continuous_fst.add ((by fun_prop : Continuous fun t : ℝ × (V × V) => t.2.1).inner
        continuous_const)))))).mul (hb.comp (by fun_prop)))
  let g : (W × ℝ) × (W × (ℝ × (V × V))) → ℂ := fun z => a z.2.1 *
    (wave k (⟪z.2.1, z.1.1⟫ + fluxPhase n Ψ ζ ν s (z.1.1, (z.1.2, z.2.2))) * (H z.1 * T z.2.2))
  have hφ : Continuous (fluxPhase n Ψ ζ ν s) := by
    have h1 : Continuous fun x : W × FluxParam V => (x.1, x.2.1) := by fun_prop
    unfold fluxPhase
    exact ((Continuous.mul (by fun_prop) (hζ.comp h1)).add (hΨ.comp h1)).add
      ((Continuous.inner (by fun_prop) (by fun_prop)).add (continuous_const.mul
        (hn.comp ((hν.comp h1).sub (by fun_prop)))).neg)
  have hg : Continuous g := (ha.comp (by fun_prop)).mul
    (((contDiff_wave k).continuous.comp ((Continuous.inner (by fun_prop) (by fun_prop)).add
      (hφ.comp (by fun_prop)))).mul ((hH.comp (by fun_prop)).mul (hT.comp (by fun_prop))))
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (hHc.isCompact.prod (hac.isCompact.prod hTc.isCompact))
      fun z hz => ?_
    by_cases h1 : z.1 ∈ tsupport H
    · by_cases h2 : z.2.1 ∈ tsupport a
      · have h3 : z.2.2 ∉ tsupport T := fun h3 => hz ⟨h1, h2, h3⟩
        simp [g, image_eq_zero_of_notMem_tsupport h3]
      · simp [g, image_eq_zero_of_notMem_tsupport h2]
    · simp [g, image_eq_zero_of_notMem_tsupport h1]
  refine Eq.trans ?_ ((integral_reorder hg hgc).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : H x = 0
    · simp [g, hx]
    simp only [cutAmplitude, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [integral_const_mul]
    rw [← (integral_markAmplitude hl hlc hC hCc hf p hb hbc (ν x) (ζ x) s k).2]
    simp only [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : T t = 0
    · have ht' : markAmplitude l C f p b t = 0 := ht
      simp [g, ht, ht']
    have h1 : n (ν x - t.2.2) = ‖ν x - t.2.2‖ := by
      apply hn1
      have h2 := mem_ball_zero_iff.mp (hbs (hTs (subset_tsupport T ht)).2.2)
      have h3 := norm_sub_norm_le (ν x) t.2.2
      rw [hν1 x hx] at h3
      linarith
    simp only [g, T, fluxPhase, h1, wave_add]
    ring
  · refine integral_congr_ae (ae_of_all _ fun q => ?_)
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [g, integral_const_mul, planeSum, T]

/-- The flux at a section. The aperture `C` of the displacement of the marks is one near the
origin, and the longitudinal aperture `l` is one where the step function increases. -/
theorem exists_flux_bound {Ψ ζ : W × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ)
    {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν) (hΨ0 : ∀ e : W, fderiv ℝ Ψ 0 (e, 0) = 0)
    (hζ0 : ∀ e : W, fderiv ℝ ζ 0 (e, 0) = 0) {ε : ℝ} (hε : 0 < ε)
    (hν1 : ∀ x, ‖x‖ < ε → ‖ν x‖ = 1) (hζ1 : ∀ u, |u| < ε → ζ (0, u) = 0)
    {R : ℝ} (hR : 0 < R) {l : ℝ → ℂ} (hl : ContDiff ℝ ∞ l) (hlc : HasCompactSupport l)
    {C : V → ℂ} (hC : ContDiff ℝ ∞ C) (hCc : HasCompactSupport C) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hC1 : ∀ r, ‖r‖ < ρ₀ → C r = 1) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r₁ ρ : ℝ}
    (h0 : ∀ z ≤ -r₁, f z = 0) (h1 : ∀ z, r₁ ≤ z → f z = 1)
    (hl1 : ∀ z, |z| ≤ r₁ + ρ → l z = 1) {p : V} (hp : ‖p‖ = 1)
    (hCs : tsupport C ⊆ Metric.closedBall 0 ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧
      ∀ b : V → ℂ, ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball 0 (1 / 4) → b =ᶠ[𝓝 0] 1 →
      ∀ H : W × ℝ → ℂ, ContDiff ℝ ∞ H → tsupport H ⊆ Metric.ball 0 δ →
      ∀ a : W → ℂ, Continuous a → HasCompactSupport a → (∀ y, ‖y‖ < R → a y = 1) →
      ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, |s| ≤ η → ∀ k : ℝ, 1 ≤ k →
        ‖(∫ x, wave k (Ψ x) * H x * cutAmplitude a l C f p b ζ ν s k x) -
          ((2 * Real.pi / k : ℝ) : ℂ) ^ (finrank ℝ W + finrank ℝ V) * ((s : ℂ) * wave k (-s) *
            ∫ u : ℝ, wave k (Ψ (0, u)) * (H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ)))‖ ≤ D / k ^ N := by
  obtain ⟨n, hn, hn1⟩ := exists_smooth_norm (V := V)
  have hn2 (v : V) (hv : 1 / 2 < ‖v‖) : n v = ‖v‖ := (hn1 v hv).self_of_nhds
  obtain ⟨Z, hZ⟩ := hlc.isCompact.isBounded.exists_norm_le
  obtain ⟨δ, hδ, η₁, hη₁, hmatch⟩ := exists_flux_match hn hΨ hζ hν hΨ0 hζ0 hR Z
  obtain ⟨η₂, hη₂, hmoment⟩ := exists_moment_bound p hC hCc hρ₀ hC1
  refine ⟨min δ ε, lt_min hδ hε, min η₁ η₂, lt_min hη₁ hη₂,
    fun b hb hbs hb1 H hH hHs a ha hac hone N => ?_⟩
  have hbc : HasCompactSupport b := (isCompact_closedBall (0 : V) (1 / 4)).of_isClosed_subset
    (isClosed_tsupport _) (hbs.trans Metric.ball_subset_closedBall)
  have hHc : HasCompactSupport H := (isCompact_closedBall (0 : W × ℝ) (min δ ε)).of_isClosed_subset
    (isClosed_tsupport _) (hHs.trans Metric.ball_subset_closedBall)
  have hsmall (x : W × ℝ) (hx : H x ≠ 0) : ‖x‖ < ε :=
    (mem_ball_zero_iff.mp (hHs (subset_tsupport H hx))).trans_le (min_le_right _ _)
  let T := markAmplitude l C f p b
  have hTs := tsupport_markAmplitude l C f p b
  have hT : ContDiff ℝ ∞ T := contDiff_markAmplitude hl hC hf p hb
  have hTc : HasCompactSupport T :=
    (hlc.isCompact.prod (hCc.isCompact.prod hbc.isCompact)).of_isClosed_subset
      (isClosed_tsupport _) hTs
  obtain ⟨D₁, hD₁, hb₁⟩ := hmatch H hH (hHs.trans (Metric.ball_subset_ball (min_le_left _ _))) T hT
    hTc (fun t ht => ⟨hZ _ (hTs ht).1, by
      have := mem_ball_zero_iff.mp (hbs (hTs ht).2.2)
      linarith⟩) a ha hac hone N
  obtain ⟨D₂, hb₂⟩ := hmoment b hb hbs hb1 N
  let h : ℝ → ℂ := fun u => H (0, u)
  have hline : Continuous fun u : ℝ => ((0 : W), u) := by fun_prop
  have hh : Continuous h := hH.continuous.comp hline
  have hhc : HasCompactSupport h := by
    refine HasCompactSupport.intro (hHc.isCompact.image continuous_snd) fun u hu => ?_
    by_contra h2
    exact hu ⟨(0, u), subset_tsupport H h2, rfl⟩
  have hhi : Integrable h := hh.integrable_of_hasCompactSupport hhc
  let I := ∫ u, ‖h u‖
  have hI : 0 ≤ I := integral_nonneg fun u => norm_nonneg _
  let d := finrank ℝ W
  let d' := finrank ℝ V
  refine ⟨D₁ + (2 * Real.pi) ^ d * (I * |D₂|), by positivity, fun s hs k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  let M : ℝ → ℂ := fun u => ∫ r, C r * (((⟪r, p⟫ : ℝ) : ℂ) * shortKernel b (ν (0, u)) s k r)
  -- the integral over the closed directions
  have hmain : ∫ q : FluxParam V, wave k (fluxPhase n Ψ ζ ν s (0, q)) * (H (0, q.1) * T q.2) =
      ∫ u, wave k (Ψ (0, u)) * (h u * -M u) := by
    have hφ : Continuous (fluxPhase n Ψ ζ ν s) := (contDiff_fluxPhase hn hΨ hζ hν).continuous.comp
      (by fun_prop : Continuous fun x : W × FluxParam V => (x.1, (x.2, s)))
    have hg : Continuous fun q : FluxParam V =>
        wave k (fluxPhase n Ψ ζ ν s (0, q)) * (H (0, q.1) * T q.2) :=
      (hw.comp (hφ.comp (by fun_prop))).mul
        ((hh.comp continuous_fst).mul (hT.continuous.comp continuous_snd))
    have hgc : HasCompactSupport fun q : FluxParam V =>
        wave k (fluxPhase n Ψ ζ ν s (0, q)) * (H (0, q.1) * T q.2) := by
      refine HasCompactSupport.intro (hhc.isCompact.prod hTc.isCompact) fun q hq => ?_
      by_cases h2 : q.1 ∈ tsupport h
      · have h3 : q.2 ∉ tsupport T := fun h3 => hq ⟨h2, h3⟩
        simp [image_eq_zero_of_notMem_tsupport h3]
      · have h3 : h q.1 = 0 := image_eq_zero_of_notMem_tsupport h2
        change H (0, q.1) = 0 at h3
        simp [h3]
    have hi : Integrable (fun q : FluxParam V =>
        wave k (fluxPhase n Ψ ζ ν s (0, q)) * (H (0, q.1) * T q.2))
          ((volume : Measure ℝ).prod volume) := hg.integrable_of_hasCompactSupport hgc
    refine (integral_prod _ hi).trans (integral_congr_ae (ae_of_all _ fun u => ?_))
    by_cases hu : h u = 0
    · have h3 : H (0, u) = 0 := hu
      simp [h3, hu]
    have hu' := hsmall (0, u) hu
    have h3 : |u| < ε := by simpa using hu'
    simp only [M]
    rw [← integral_closed_marks hl.continuous hlc hC.continuous hCc hf.continuous h0 h1 hl1 hp hCs
      hb.continuous hbc (ν (0, u)) s k, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : T t = 0
    · have ht' : markAmplitude l C f p b t = 0 := ht
      simp [ht, ht']
    have h4 : n (ν (0, u) - t.2.2) = ‖ν (0, u) - t.2.2‖ := by
      apply hn2
      have h5 := mem_ball_zero_iff.mp (hbs (hTs (subset_tsupport T ht)).2.2)
      have h6 := norm_sub_norm_le (ν (0, u)) t.2.2
      rw [hν1 _ hu'] at h6
      linarith
    simp only [fluxPhase, h4, hζ1 u h3, mul_zero, zero_add, wave_add, T, h]
    ring
  have hform := integral_cutAmplitude hn.continuous hn2 hΨ.continuous hζ.continuous hν.continuous
    hH.continuous hHc (fun x hx => hν1 x (hsmall x hx)) ha hac hl.continuous hlc hC.continuous hCc
    hf.continuous p hb.continuous hbs hbc s k
  have e₁ := hb₁ s (hs.trans (min_le_left _ _)) k hk
  rw [← hform, hmain] at e₁
  -- the moment at every closed direction
  let c : ℂ := ((2 * Real.pi / k : ℝ) : ℂ) ^ d'
  have hpt (u : ℝ) : ‖wave k (Ψ (0, u)) * (h u * -M u) - c * ((s : ℂ) * wave k (-s)) *
      (wave k (Ψ (0, u)) * (H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ)))‖ ≤
        |D₂| / k ^ N * ‖h u‖ := by
    by_cases hu : h u = 0
    · have h3 : H (0, u) = 0 := hu
      simp [h3, hu]
    have h2 := hb₂ (ν (0, u)) s (hν1 _ (hsmall _ hu)) (hs.trans (min_le_right _ _)) k hk
    have h3 : wave k (Ψ (0, u)) * (h u * -M u) - c * ((s : ℂ) * wave k (-s)) *
        (wave k (Ψ (0, u)) * (H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ))) =
          -(wave k (Ψ (0, u)) * h u) *
            (M u + c * (((s * ⟪ν (0, u), p⟫ : ℝ) : ℂ) * wave k (-s))) := by
      simp only [h]
      push_cast
      ring
    rw [h3, norm_mul, norm_neg, norm_mul, norm_wave, one_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right (h2.trans ?_) (norm_nonneg _)
    gcongr
    exact le_abs_self _
  have hν0 : Continuous fun u : ℝ => ν (0, u) := hν.continuous.comp hline
  have hi₂ : Integrable fun u => wave k (Ψ (0, u)) * (H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ)) :=
    ((hw.comp (hΨ.continuous.comp hline)).mul (hh.mul (Complex.continuous_ofReal.comp
      (hν0.inner continuous_const)))).integrable_of_hasCompactSupport hhc.mul_right.mul_left
  have hM : Continuous M := by
    let g : ℝ × (V × V) → ℂ := fun z => C z.2.1 * (((⟪z.2.1, p⟫ : ℝ) : ℂ) *
      (wave k (⟪z.2.1, z.2.2⟫ + -(s * ‖ν (0, z.1) - z.2.2‖)) * b z.2.2))
    have hg : Continuous g := (hC.continuous.comp (by fun_prop)).mul
      ((Complex.continuous_ofReal.comp (Continuous.inner (by fun_prop) continuous_const)).mul
        ((hw.comp ((Continuous.inner (by fun_prop) (by fun_prop)).add (continuous_const.mul
          ((hν0.comp continuous_fst).sub (by fun_prop)).norm).neg)).mul
            (hb.continuous.comp (by fun_prop))))
    have hS : IsCompact (tsupport C ×ˢ tsupport b) := hCc.isCompact.prod hbc.isCompact
    have hout (u : ℝ) (t : V × V) (ht : t ∉ tsupport C ×ˢ tsupport b) : g (u, t) = 0 := by
      by_cases h2 : t.1 ∈ tsupport C
      · have h3 : t.2 ∉ tsupport b := fun h3 => ht ⟨h2, h3⟩
        simp [g, image_eq_zero_of_notMem_tsupport h3]
      · simp [g, image_eq_zero_of_notMem_tsupport h2]
    have h2 : M = fun u => ∫ t in tsupport C ×ˢ tsupport b, g (u, t) := by
      funext u
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hout u)]
      have hl' : Continuous fun t : V × V => g (u, t) := hg.comp (by fun_prop)
      have hi : Integrable (fun t : V × V => g (u, t)) ((volume : Measure V).prod volume) :=
        hl'.integrable_of_hasCompactSupport (HasCompactSupport.intro hS (hout u))
      refine Eq.trans ?_ (integral_prod _ hi).symm
      simp only [M, g, shortKernel, integral_const_mul]
    rw [h2]
    exact continuous_parametric_integral_of_continuous (by exact hg) hS
  have hi₁ : Integrable fun u => wave k (Ψ (0, u)) * (h u * -M u) :=
    ((hw.comp (hΨ.continuous.comp hline)).mul (hh.mul hM.neg)).integrable_of_hasCompactSupport
      hhc.mul_right.mul_left
  have e₂ : ‖(∫ u, wave k (Ψ (0, u)) * (h u * -M u)) - c * ((s : ℂ) * wave k (-s)) *
      ∫ u, wave k (Ψ (0, u)) * (H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ))‖ ≤
        |D₂| / k ^ N * I := by
    rw [← integral_const_mul, ← integral_sub hi₁ (hi₂.const_mul _)]
    refine (norm_integral_le_of_norm_le (hhi.norm.const_mul _) (ae_of_all _ hpt)).trans_eq ?_
    exact integral_const_mul _ _
  generalize (∫ u, wave k (Ψ (0, u)) * (H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ))) = Q at e₂ ⊢
  generalize (∫ u, wave k (Ψ (0, u)) * (h u * -M u)) = P at e₁ e₂
  generalize (∫ x, wave k (Ψ x) * H x * cutAmplitude a l C f p b ζ ν s k x) = A at e₁ ⊢
  let c₀ : ℂ := ((2 * Real.pi / k : ℝ) : ℂ) ^ d
  have hc₀ : ‖c₀‖ ≤ (2 * Real.pi) ^ d := by
    simp only [c₀, norm_pow, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hk) d
  have hsplit : A - ((2 * Real.pi / k : ℝ) : ℂ) ^ (d + d') * ((s : ℂ) * wave k (-s) * Q) =
      (A - c₀ * P) + c₀ * (P - c * ((s : ℂ) * wave k (-s)) * Q) := by
    simp only [c₀, c, pow_add]
    ring
  change ‖A - ((2 * Real.pi / k : ℝ) : ℂ) ^ (d + d') * ((s : ℂ) * wave k (-s) * Q)‖ ≤ _
  rw [hsplit, add_div]
  refine (norm_add_le _ _).trans (add_le_add e₁ ?_)
  rw [norm_mul]
  refine (mul_le_mul hc₀ e₂ (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end HearingTetrahedra.Wave.RowEvaluation
