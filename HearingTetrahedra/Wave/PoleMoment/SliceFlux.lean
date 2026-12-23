import HearingTetrahedra.Wave.PoleMoment.SliceMatching

/-!
# The flux for small values of the circle coordinate

For every small value of the circle coordinate the integral over the transverse frequencies
against the amplitude of the two marks is the value at the closed direction times the flux
factor of the short gap, up to every power of the frequency.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace W] [BorelSpace W] [MeasurableSpace V] [BorelSpace V]

/-- The flux for one value of the circle coordinate, for a density with small support. -/
theorem exists_near_slice {Ψ ζ : W × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ)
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
      ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, |s| ≤ η → ∀ k : ℝ, 1 ≤ k → ∀ u : ℝ,
        ‖(∫ w, wave k (Ψ (w, u)) * H (w, u) * cutAmplitude a l C f p b ζ ν s k (w, u)) -
          ((2 * Real.pi / k : ℝ) : ℂ) ^ (finrank ℝ W + finrank ℝ V) * ((s : ℂ) * wave k (-s) *
            (wave k (Ψ (0, u)) * (H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ))))‖ ≤ D / k ^ N := by
  obtain ⟨n, hn, hn1⟩ := exists_smooth_norm (V := V)
  have hn2 (v : V) (hv : 1 / 2 < ‖v‖) : n v = ‖v‖ := (hn1 v hv).self_of_nhds
  obtain ⟨Z, hZ⟩ := hlc.isCompact.isBounded.exists_norm_le
  obtain ⟨δ, hδ, η₁, hη₁, hmatch⟩ := exists_pointwise_match hn hΨ hζ hν hΨ0 hζ0 hR Z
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
  obtain ⟨B, hB⟩ := hH.continuous.bounded_above_of_compact_support hHc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let d := finrank ℝ W
  let d' := finrank ℝ V
  let m := volume.real (tsupport T)
  refine ⟨D₁ * m + (2 * Real.pi) ^ d * (B * |D₂|), by positivity, fun s hs k hk u => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  let M : ℂ := ∫ r, C r * (((⟪r, p⟫ : ℝ) : ℂ) * shortKernel b (ν (0, u)) s k r)
  let c₀ : ℂ := ((2 * Real.pi / k : ℝ) : ℂ) ^ d
  let G : MarkParam V → ℂ := fun t =>
    wave k (fluxPhase n Ψ ζ ν s (0, (u, t))) * (H (0, u) * T t)
  let Y : MarkParam V → ℂ := fun t => ∫ y, a y * planeSum (fluxPhase n Ψ ζ ν s)
    (fun x => H (x.1, x.2.1) * T x.2.2) k y (u, t)
  have hφ : Continuous (fluxPhase n Ψ ζ ν s) := (contDiff_fluxPhase hn hΨ hζ hν).continuous.comp
    (by fun_prop : Continuous fun x : W × FluxParam V => (x.1, (x.2, s)))
  -- the integral over the marks at the closed direction
  have hmain : ∫ t, G t = wave k (Ψ (0, u)) * (H (0, u) * -M) := by
    by_cases hu : H (0, u) = 0
    · simp [G, hu]
    have hu' := hsmall (0, u) hu
    have h3 : |u| < ε := by simpa using hu'
    simp only [M]
    rw [← integral_marks_closed hl.continuous hlc hC.continuous hCc hf.continuous h0 h1 hl1 hp hCs
      hb.continuous hbc (ν (0, u)) s k, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : T t = 0
    · have ht' : markAmplitude l C f p b t = 0 := ht
      simp [G, ht, ht']
    have h4 : n (ν (0, u) - t.2.2) = ‖ν (0, u) - t.2.2‖ := by
      apply hn2
      have h5 := mem_ball_zero_iff.mp (hbs (hTs (subset_tsupport T ht)).2.2)
      have h6 := norm_sub_norm_le (ν (0, u)) t.2.2
      rw [hν1 _ hu'] at h6
      linarith
    simp only [G, fluxPhase, h4, hζ1 u h3, mul_zero, zero_add, wave_add, T]
    ring
  have hform := integral_slice_eq hn.continuous hn2 hΨ.continuous hζ.continuous hν.continuous
    hH.continuous hHc (fun x hx => hν1 x (hsmall x hx)) ha hac hl.continuous hlc hC.continuous hCc
    hf.continuous p hb.continuous hbs hbc s k u
  -- the error of the matching, integrated over the marks
  have hzero (t : MarkParam V) (ht : t ∉ tsupport T) : Y t = 0 ∧ G t = 0 := by
    have h2 := image_eq_zero_of_notMem_tsupport ht
    simp [Y, G, planeSum, h2]
  have hG₀ : Continuous fun x : W × FluxParam V => H (x.1, x.2.1) * T x.2.2 :=
    (hH.continuous.comp (by fun_prop)).mul (hT.continuous.comp (by fun_prop))
  have hG₀c : HasCompactSupport fun x : W × FluxParam V => H (x.1, x.2.1) * T x.2.2 := by
    refine HasCompactSupport.intro ((hHc.isCompact.image continuous_fst).prod
      ((hHc.isCompact.image continuous_snd).prod hTc.isCompact)) fun x hx => ?_
    by_contra h
    have h2 : (x.1, x.2.1) ∈ tsupport H := subset_tsupport H fun h0 => h (by simp [h0])
    exact hx ⟨⟨_, h2, rfl⟩, ⟨_, h2, rfl⟩, subset_tsupport T fun h0 => h (by simp [h0])⟩
  have hYi : Integrable Y := by
    let J : MarkParam V × W → ℂ := fun z => a z.2 * planeSum (fluxPhase n Ψ ζ ν s)
      (fun x => H (x.1, x.2.1) * T x.2.2) k z.2 (u, z.1)
    have hJ : Continuous J := (ha.comp continuous_snd).mul ((continuous_planeSum hφ hG₀ hG₀c
      k).comp (by fun_prop : Continuous fun z : MarkParam V × W => (z.2, (u, z.1))))
    have hJc : HasCompactSupport J := by
      refine HasCompactSupport.intro (hTc.isCompact.prod hac.isCompact) fun z hz => ?_
      by_cases h2 : z.1 ∈ tsupport T
      · have h3 : z.2 ∉ tsupport a := fun h3 => hz ⟨h2, h3⟩
        simp [J, image_eq_zero_of_notMem_tsupport h3]
      · simp [J, planeSum, image_eq_zero_of_notMem_tsupport h2]
    have hi : Integrable J ((volume : Measure (MarkParam V)).prod volume) :=
      hJ.integrable_of_hasCompactSupport hJc
    exact hi.integral_prod_left
  have hGi : Integrable G := ((hw.comp (hφ.comp (by fun_prop))).mul (continuous_const.mul
    hT.continuous)).integrable_of_hasCompactSupport hTc.mul_left.mul_left
  have e₁ : ‖(∫ t, Y t) - c₀ * ∫ t, G t‖ ≤ D₁ * m / k ^ N := by
    rw [← integral_const_mul, ← integral_sub hYi (hGi.const_mul _),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport T) fun t ht => by
        rw [(hzero t ht).1, (hzero t ht).2, mul_zero, sub_zero]]
    refine (norm_setIntegral_le_of_norm_le_const hTc.isCompact.measure_lt_top fun t _ =>
      hb₁ s (hs.trans (min_le_left _ _)) k hk (u, t)).trans_eq ?_
    simp only [m]
    ring
  -- the moment at the closed direction
  let c : ℂ := ((2 * Real.pi / k : ℝ) : ℂ) ^ d'
  let Q : ℂ := wave k (Ψ (0, u)) * (H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ))
  have e₂ : ‖wave k (Ψ (0, u)) * (H (0, u) * -M) - c * ((s : ℂ) * wave k (-s)) * Q‖ ≤
      B * |D₂| / k ^ N := by
    by_cases hu : H (0, u) = 0
    · simp only [Q, hu, zero_mul, mul_zero, sub_zero, norm_zero]
      positivity
    have h2 := hb₂ (ν (0, u)) s (hν1 _ (hsmall _ hu)) (hs.trans (min_le_right _ _)) k hk
    have h3 : wave k (Ψ (0, u)) * (H (0, u) * -M) - c * ((s : ℂ) * wave k (-s)) * Q =
        -(wave k (Ψ (0, u)) * H (0, u)) *
          (M + c * (((s * ⟪ν (0, u), p⟫ : ℝ) : ℂ) * wave k (-s))) := by
      simp only [Q]
      push_cast
      ring
    rw [h3, norm_mul, norm_neg, norm_mul, norm_wave, one_mul, mul_div_assoc]
    refine mul_le_mul (hB _) (h2.trans ?_) (norm_nonneg _) hB0
    gcongr
    exact le_abs_self _
  have hc₀ : ‖c₀‖ ≤ (2 * Real.pi) ^ d := by
    simp only [c₀, norm_pow, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hk) d
  rw [hform]
  change ‖(∫ t, Y t) - ((2 * Real.pi / k : ℝ) : ℂ) ^ (d + d') * ((s : ℂ) * wave k (-s) * Q)‖ ≤ _
  rw [hmain] at e₁
  have hsplit : (∫ t, Y t) - ((2 * Real.pi / k : ℝ) : ℂ) ^ (d + d') *
      ((s : ℂ) * wave k (-s) * Q) = ((∫ t, Y t) - c₀ * (wave k (Ψ (0, u)) * (H (0, u) * -M))) +
        c₀ * (wave k (Ψ (0, u)) * (H (0, u) * -M) - c * ((s : ℂ) * wave k (-s)) * Q) := by
    simp only [c₀, c, pow_add]
    ring
  rw [hsplit, add_div]
  refine (norm_add_le _ _).trans (add_le_add e₁ ?_)
  rw [norm_mul]
  refine (mul_le_mul hc₀ e₂ (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- The part with transverse frequencies that are not small, for one value of the circle
coordinate. -/
theorem exists_far_slice {l : ℝ → ℂ} (hl : Continuous l) (hlc : HasCompactSupport l)
    {C : V → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : Continuous f)
    (p : V) {b : V → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b) {a : W → ℂ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (Ψ ζ : W × ℝ → ℝ) (ν : W × ℝ → V)
    {H : W × ℝ → ℂ} (hH : Continuous H) (hHc : HasCompactSupport H) {R : ℝ} (hR : 0 < R)
    (N : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ s k : ℝ, 1 ≤ k → ∀ u : ℝ, (∀ w, H (w, u) ≠ 0 → R ≤ ‖w‖) →
      ‖∫ w, wave k (Ψ (w, u)) * H (w, u) * cutAmplitude a l C f p b ζ ν s k (w, u)‖ ≤
        D / k ^ N := by
  obtain ⟨D, hD, hdec⟩ := exists_aperture_decay ha hac hR N
  obtain ⟨B, hB⟩ := hH.bounded_above_of_compact_support hHc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let J := ∫ t, ‖markAmplitude l C f p b t‖
  have hJ : 0 ≤ J := integral_nonneg fun t => norm_nonneg _
  let S : Set W := Prod.fst '' tsupport H
  have hS : IsCompact S := hHc.isCompact.image continuous_fst
  refine ⟨B * (D / R ^ N * J) * volume.real S, by positivity, fun s k hk u hu => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun w hw => by
    have h1 : H (w, u) = 0 := by
      by_contra h
      exact hw ⟨(w, u), subset_tsupport H h, rfl⟩
    simp [h1]]
  refine (norm_setIntegral_le_of_norm_le_const (C := B * (D / R ^ N * J / k ^ N))
    hS.measure_lt_top fun w _ => ?_).trans_eq (by ring)
  rw [norm_mul, norm_mul, norm_wave, one_mul]
  by_cases hx : H (w, u) = 0
  · rw [hx, norm_zero, zero_mul]
    positivity
  refine mul_le_mul (hB _) ?_ (norm_nonneg _) hB0
  rw [cutAmplitude_eq hl hlc hC hCc hf p hb hbc, norm_mul]
  have h1 : ‖innerAmplitude l C f p b ζ ν s k (w, u)‖ ≤ J := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, norm_wave, one_mul, J]
  have h2 : ‖apertureTransform a k w‖ ≤ D / R ^ N / k ^ N := by
    refine (hdec w (hu w hx) k hk0).trans ?_
    rw [div_div, mul_comm (R ^ N), ← mul_pow]
    have := hu w hx
    gcongr
  calc _ ≤ D / R ^ N / k ^ N * J := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The flux for one small value of the circle coordinate**, for a density with compact
support. -/
theorem exists_slice_flux {Ψ ζ : W × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ)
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
      ∀ H : W × ℝ → ℂ, ContDiff ℝ ∞ H → HasCompactSupport H →
      ∀ a : W → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a → (∀ y, ‖y‖ < R → a y = 1) →
      ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, |s| ≤ η → ∀ k : ℝ, 1 ≤ k → ∀ u : ℝ, |u| ≤ δ →
        ‖(∫ w, wave k (Ψ (w, u)) * H (w, u) * cutAmplitude a l C f p b ζ ν s k (w, u)) -
          ((2 * Real.pi / k : ℝ) : ℂ) ^ (finrank ℝ W + finrank ℝ V) * ((s : ℂ) * wave k (-s) *
            (wave k (Ψ (0, u)) * (H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ))))‖ ≤ D / k ^ N := by
  obtain ⟨δ, hδ, η, hη, hnear⟩ := exists_near_slice hΨ hζ hν hΨ0 hζ0 hε hν1 hζ1 hR hl hlc hC hCc
    hρ₀ hC1 hf h0 h1 hl1 hp hCs
  obtain ⟨χ, hχ, -, hχ1, hχs⟩ := PeriodicTrace.exists_smooth_selector
    (isCompact_closedBall (0 : W × ℝ) (δ / 4)) (Metric.isOpen_ball (x := (0 : W × ℝ))
      (ε := δ / 2)).isClosed_compl (disjoint_compl_right_iff_subset.mpr
        (Metric.closedBall_subset_ball (by linarith)))
  have hχt : tsupport χ ⊆ Metric.ball 0 δ := by
    refine (closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith : δ / 2 < δ))
    by_contra h
    exact hx (hχs x fun h' => h (Metric.ball_subset_closedBall h')).self_of_nhds
  refine ⟨δ / 4, by positivity, η, hη, fun b hb hbs hb1 H hH hHc a ha hac hone N => ?_⟩
  have hbc : HasCompactSupport b := (isCompact_closedBall (0 : V) (1 / 4)).of_isClosed_subset
    (isClosed_tsupport _) (hbs.trans Metric.ball_subset_closedBall)
  have hχ' : ContDiff ℝ ∞ fun x => (χ x : ℂ) := Complex.ofRealCLM.contDiff.comp hχ
  let H₁ : W × ℝ → ℂ := fun x => (χ x : ℂ) * H x
  let H₂ : W × ℝ → ℂ := fun x => (1 - (χ x : ℂ)) * H x
  have hH₁ : ContDiff ℝ ∞ H₁ := hχ'.mul hH
  have hH₂ : ContDiff ℝ ∞ H₂ := (contDiff_const.sub hχ').mul hH
  have hs₁ : tsupport H₁ ⊆ tsupport χ := closure_mono fun x hx =>
    mem_support.mpr fun h => hx (by simp [H₁, h])
  obtain ⟨D₁, hD₁, hb₁⟩ := hnear b hb hbs hb1 H₁ hH₁ (hs₁.trans hχt) a ha.continuous hac hone N
  obtain ⟨D₂, hD₂, hb₂⟩ := exists_far_slice hl.continuous hlc hC.continuous hCc hf.continuous p
    hb.continuous hbc ha hac Ψ ζ ν hH₂.continuous hHc.mul_left (R := δ / 4) (by positivity) N
  refine ⟨D₁ + D₂, by positivity, fun s hs k hk u hu => ?_⟩
  let A := cutAmplitude a l C f p b ζ ν s k
  have hA : Continuous A := by
    rw [show A = _ from funext (cutAmplitude_eq hl.continuous hlc hC.continuous hCc hf.continuous
      p hb.continuous hbc a ζ ν s k)]
    exact ((continuous_apertureTransform ha.continuous hac k).comp continuous_fst).mul
      (continuous_innerAmplitude hl.continuous hlc hC.continuous hCc hf.continuous p
        hb.continuous hbc hζ.continuous hν.continuous s k)
  have hj : Continuous fun w : W => (w, u) := by fun_prop
  have hi {h : W × ℝ → ℂ} (hh : Continuous h) (hhc : HasCompactSupport h) :
      Integrable fun w => wave k (Ψ (w, u)) * h (w, u) * A (w, u) := by
    refine ((((contDiff_wave k).continuous.comp hΨ.continuous).mul hh).mul hA |>.comp
      hj).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (hhc.isCompact.image continuous_fst) fun w hw => ?_
    have h2 : h (w, u) = 0 := by
      by_contra h3
      exact hw ⟨(w, u), subset_tsupport h h3, rfl⟩
    simp [h2]
  have hsum : ∫ w, wave k (Ψ (w, u)) * H (w, u) * A (w, u) =
      (∫ w, wave k (Ψ (w, u)) * H₁ (w, u) * A (w, u)) +
        ∫ w, wave k (Ψ (w, u)) * H₂ (w, u) * A (w, u) := by
    rw [← integral_add (hi hH₁.continuous hHc.mul_left) (hi hH₂.continuous hHc.mul_left)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [H₁, H₂]
    ring
  have hχ0 (x : W × ℝ) (hx : ‖x‖ ≤ δ / 4) : χ x = 1 :=
    (hχ1 x (mem_closedBall_zero_iff.mpr hx)).self_of_nhds
  have hzero : H₁ (0, u) = H (0, u) := by
    have h2 : χ (0, u) = 1 := hχ0 _ (by simpa using hu)
    simp [H₁, h2]
  have hfar : ∀ w, H₂ (w, u) ≠ 0 → δ / 4 ≤ ‖w‖ := by
    intro w hw
    by_contra h
    refine hw ?_
    have h2 : χ (w, u) = 1 := hχ0 _ (max_le (not_le.mp h).le hu)
    simp [H₂, h2]
  have h3 := hb₁ s hs k hk u
  rw [hzero] at h3
  change ‖(∫ w, wave k (Ψ (w, u)) * H (w, u) * A (w, u)) - _‖ ≤ _
  rw [hsum, add_sub_right_comm, add_div]
  exact (norm_add_le _ _).trans (add_le_add h3 (hb₂ s k hk u hfar))

end HearingTetrahedra.Wave.PoleMoment
