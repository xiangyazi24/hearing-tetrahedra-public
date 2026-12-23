import HearingTetrahedra.Wave.RowEvaluation.FluxNear

/-!
# The flux at a section for one value of the circle coordinate

The transverse frequencies are matched by the marks for every single value of the circle
coordinate. The integral over the transverse frequencies alone is given by its value at the
closed direction, up to every power of the frequency, uniformly for small values of the circle
coordinate. No integration over the circle coordinate is used, so the result applies to
densities that are singular in this coordinate.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace W] [BorelSpace W] [MeasurableSpace V] [BorelSpace V]

/-- The integral over the longitudinal position and the displacement at a closed direction. -/
theorem integral_marks_closed {l : ℝ → ℂ} (hl : Continuous l) (hlc : HasCompactSupport l)
    {C : V → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : Continuous f)
    {r₁ ρ : ℝ} (h0 : ∀ z ≤ -r₁, f z = 0) (h1 : ∀ z, r₁ ≤ z → f z = 1)
    (hl1 : ∀ z, |z| ≤ r₁ + ρ → l z = 1) {p : V} (hp : ‖p‖ = 1)
    (hCs : tsupport C ⊆ Metric.closedBall 0 ρ) {b : V → ℂ} (hb : Continuous b)
    (hbc : HasCompactSupport b) (ν : V) (s k : ℝ) :
    ∫ t : MarkParam V, wave k (⟪t.2.1, t.2.2⟫ + -(s * ‖ν - t.2.2‖)) * markAmplitude l C f p b t =
      -∫ r, C r * (((⟪r, p⟫ : ℝ) : ℂ) * shortKernel b ν s k r) := by
  have h2 := (integral_markAmplitude hl hlc hC hCc hf p hb hbc ν 0 s k).2
  have hw0 : wave k 0 = 1 := by simp [wave]
  simp only [mul_zero, hw0, one_mul] at h2
  rw [h2]
  let g : ℝ × V → ℂ := fun t => l t.1 * (C t.2 * ((f t.1 - f (t.1 + ⟪t.2, p⟫) : ℝ) : ℂ) *
    shortKernel b ν s k t.2)
  have hin : Continuous fun t : ℝ × V => ⟪t.2, p⟫ := continuous_snd.inner continuous_const
  have hg : Continuous g := (hl.comp continuous_fst).mul (((hC.comp continuous_snd).mul
    (Complex.continuous_ofReal.comp ((hf.comp continuous_fst).sub (hf.comp
      (continuous_fst.add hin))))).mul ((continuous_shortKernel hb hbc ν s k).comp
        continuous_snd))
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

omit [MeasurableSpace V] [BorelSpace V] in
/-- Matching of the transverse frequency for every single value of the other parameters. -/
theorem exists_pointwise_match {n : V → ℝ} (hn : ContDiff ℝ ∞ n) {Ψ ζ : W × ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ) {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν)
    (hΨ0 : ∀ e : W, fderiv ℝ Ψ 0 (e, 0) = 0) (hζ0 : ∀ e : W, fderiv ℝ ζ 0 (e, 0) = 0)
    {R : ℝ} (hR : 0 < R) (Z : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧
      ∀ H : W × ℝ → ℂ, ContDiff ℝ ∞ H → tsupport H ⊆ Metric.ball 0 δ →
      ∀ T : MarkParam V → ℂ, ContDiff ℝ ∞ T → HasCompactSupport T →
        (∀ t ∈ tsupport T, |t.1| ≤ Z ∧ ‖t.2.2‖ ≤ 1) →
      ∀ a : W → ℂ, Continuous a → HasCompactSupport a → (∀ y, ‖y‖ < R → a y = 1) →
      ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, |s| ≤ η → ∀ k : ℝ, 1 ≤ k → ∀ q : FluxParam V,
        ‖(∫ y, a y * planeSum (fluxPhase n Ψ ζ ν s) (fun x => H (x.1, x.2.1) * T x.2.2) k y q) -
          ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ W *
            (wave k (fluxPhase n Ψ ζ ν s (0, q)) * (H (0, q.1) * T q.2))‖ ≤ D / k ^ N := by
  obtain ⟨δ, hδ, η, hη, hslope⟩ := exists_fluxPhase_slope hn hΨ hζ hν hΨ0 hζ0 (half_pos hR) Z
  refine ⟨δ, hδ, η, hη, fun H hH hHs T hT hTc hTs a ha hac hone N => ?_⟩
  obtain ⟨χ, hχ1, hχ2, hχ3, hχ4⟩ := PeriodicTrace.exists_smooth_selector
    (isCompact_closedBall (0 : ℝ) η) (Metric.isOpen_ball (x := (0 : ℝ)) (ε := 2 * η)).isClosed_compl
      (by rw [disjoint_compl_right_iff_subset]
          exact Metric.closedBall_subset_ball (by linarith))
  have hχs : tsupport χ ⊆ Metric.ball 0 (2 * η) := by
    intro z hz
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.mpr (hχ4 z h) hz
  have hHc : HasCompactSupport H := (isCompact_closedBall (0 : W × ℝ) δ).of_isClosed_subset
    (isClosed_tsupport _) (hHs.trans Metric.ball_subset_closedBall)
  let G₀ : W × FluxParam V → ℂ := fun x => H (x.1, x.2.1) * T x.2.2
  let G : W × (FluxParam V × ℝ) → ℂ := fun z => G₀ (z.1, z.2.1) * (χ z.2.2 : ℂ)
  have hG₀ : ContDiff ℝ ∞ G₀ := (hH.comp (by fun_prop)).mul (hT.comp (by fun_prop))
  have hG : ContDiff ℝ ∞ G := (hG₀.comp (by fun_prop)).mul
    (Complex.ofRealCLM.contDiff.comp (hχ1.comp (by fun_prop)))
  let e : ((W × ℝ) × MarkParam V) × ℝ → W × (FluxParam V × ℝ) :=
    fun z => (z.1.1.1, ((z.1.1.2, z.1.2), z.2))
  have he : Continuous e := by fun_prop
  have hK : IsCompact (e '' ((tsupport H ×ˢ tsupport T) ×ˢ tsupport χ)) :=
    ((hHc.isCompact.prod hTc.isCompact).prod hχ2.isCompact).image he
  have hGs : tsupport G ⊆ e '' ((tsupport H ×ˢ tsupport T) ×ˢ tsupport χ) := by
    refine closure_minimal (fun z hz => ?_) hK.isClosed
    refine ⟨(((z.1, z.2.1.1), z.2.1.2), z.2.2), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · exact subset_tsupport H fun h => hz (by simp [G, G₀, h])
    · exact subset_tsupport T fun h => hz (by simp [G, G₀, h])
    · exact subset_tsupport χ fun h => hz (by simp [G, h])
  obtain ⟨D, hD⟩ := exists_matching_bound (contDiff_fluxPhase hn hΨ hζ hν) hG
    (hK.of_isClosed_subset (isClosed_tsupport _) hGs) ha hac (half_pos hR).le (half_lt_self hR)
      (fun z hz e' => by
        obtain ⟨⟨⟨x, t⟩, s⟩, ⟨⟨hx, ht⟩, hs⟩, rfl⟩ := hGs hz
        exact hslope x.1 (x.2, t) s (mem_ball_zero_iff.mp (hHs hx)).le (hTs t ht).1 (hTs t ht).2
          (mem_ball_zero_iff.mp (hχs hs)).le e') hone N
  refine ⟨|D|, abs_nonneg D, fun s hs k hk q => ?_⟩
  have hχ0 : χ s = 1 := (hχ3 s (by simpa using hs)).self_of_nhds
  have hsum (y : W) : planeSum (fluxPhase n Ψ ζ ν s) G₀ k y q =
      planeSum (fun z : W × (FluxParam V × ℝ) => fluxPhase n Ψ ζ ν z.2.2 (z.1, z.2.1)) G k y
        (q, s) := by
    simp only [planeSum, G, hχ0, Complex.ofReal_one, mul_one]
  have h1 := hD (q, s) k hk
  simp only [← hsum] at h1
  have h2 : G (0, (q, s)) = G₀ (0, q) := by simp only [G, hχ0, Complex.ofReal_one, mul_one]
  rw [h2] at h1
  exact h1.trans (div_le_div_of_nonneg_right (le_abs_self D) (by positivity))

/-- The integral over the transverse frequencies as an integral over the other variables of the
marks. -/
theorem integral_slice_eq {n : V → ℝ} (hn : Continuous n) (hn1 : ∀ v : V, 1 / 2 < ‖v‖ → n v = ‖v‖)
    {Ψ ζ : W × ℝ → ℝ} (hΨ : Continuous Ψ) (hζ : Continuous ζ) {ν : W × ℝ → V} (hν : Continuous ν)
    {H : W × ℝ → ℂ} (hH : Continuous H) (hHc : HasCompactSupport H)
    (hν1 : ∀ x, H x ≠ 0 → ‖ν x‖ = 1) {a : W → ℂ} (ha : Continuous a) (hac : HasCompactSupport a)
    {l : ℝ → ℂ} (hl : Continuous l) (hlc : HasCompactSupport l) {C : V → ℂ} (hC : Continuous C)
    (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : Continuous f) (p : V) {b : V → ℂ}
    (hb : Continuous b) (hbs : tsupport b ⊆ Metric.ball 0 (1 / 4)) (hbc : HasCompactSupport b)
    (s k u : ℝ) :
    ∫ w : W, wave k (Ψ (w, u)) * H (w, u) * cutAmplitude a l C f p b ζ ν s k (w, u) =
      ∫ t : MarkParam V, ∫ y, a y * planeSum (fluxPhase n Ψ ζ ν s)
        (fun x => H (x.1, x.2.1) * markAmplitude l C f p b x.2.2) k y (u, t) := by
  let T := markAmplitude l C f p b
  have hTs := tsupport_markAmplitude l C f p b
  have hTc : HasCompactSupport T :=
    (hlc.isCompact.prod (hCc.isCompact.prod hbc.isCompact)).of_isClosed_subset
      (isClosed_tsupport _) hTs
  have hT : Continuous T := (hl.comp continuous_fst).mul (((hC.comp (by fun_prop)).mul
    (Complex.continuous_ofReal.comp ((hf.comp continuous_fst).sub (hf.comp
      (continuous_fst.add ((by fun_prop : Continuous fun t : ℝ × (V × V) => t.2.1).inner
        continuous_const)))))).mul (hb.comp (by fun_prop)))
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  let φ : W × MarkParam V → ℝ := fun z => fluxPhase n Ψ ζ ν s (z.1, (u, z.2))
  have hφ : Continuous φ := by
    have h1 : Continuous fun z : W × MarkParam V => (z.1, u) := by fun_prop
    simp only [φ, fluxPhase]
    exact ((Continuous.mul (by fun_prop) (hζ.comp h1)).add (hΨ.comp h1)).add
      ((Continuous.inner (by fun_prop) (by fun_prop)).add (continuous_const.mul
        (hn.comp ((hν.comp h1).sub (by fun_prop)))).neg)
  let g : W × MarkParam V → ℂ := fun z =>
    apertureTransform a k z.1 * (wave k (φ z) * (H (z.1, u) * T z.2))
  have hg : Continuous g := ((continuous_apertureTransform ha hac k).comp continuous_fst).mul
    ((hw.comp hφ).mul ((hH.comp (by fun_prop)).mul (hT.comp continuous_snd)))
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro ((hHc.isCompact.image continuous_fst).prod hTc.isCompact)
      fun z hz => ?_
    by_contra h0
    refine hz ⟨⟨(z.1, u), subset_tsupport H fun h => h0 (by simp [g, h]), rfl⟩,
      subset_tsupport T fun h => h0 (by simp [g, h])⟩
  have hi : Integrable g ((volume : Measure W).prod volume) :=
    hg.integrable_of_hasCompactSupport hgc
  have h1 (w : W) : wave k (Ψ (w, u)) * H (w, u) * cutAmplitude a l C f p b ζ ν s k (w, u) =
      ∫ t, g (w, t) := by
    by_cases hx : H (w, u) = 0
    · simp [g, hx]
    rw [cutAmplitude_eq hl hlc hC hCc hf p hb hbc, innerAmplitude, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : T t = 0
    · have ht' : markAmplitude l C f p b t = 0 := ht
      simp [g, ht, ht']
    have h2 : n (ν (w, u) - t.2.2) = ‖ν (w, u) - t.2.2‖ := by
      apply hn1
      have h3 := mem_ball_zero_iff.mp (hbs (hTs (subset_tsupport T ht)).2.2)
      have h4 := norm_sub_norm_le (ν (w, u)) t.2.2
      rw [hν1 _ hx] at h4
      linarith
    simp only [g, T, φ, fluxPhase, h2, wave_add]
    ring
  simp only [h1]
  refine (integral_integral_swap (f := fun (w : W) (t : MarkParam V) => g (w, t)) hi).trans ?_
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  beta_reduce
  let g' : W × W → ℂ := fun z => a z.2 * (wave k (⟪z.2, z.1⟫ + φ (z.1, t)) * (H (z.1, u) * T t))
  have hg' : Continuous g' := (ha.comp continuous_snd).mul ((hw.comp ((Continuous.inner
    continuous_snd continuous_fst).add (hφ.comp (by fun_prop)))).mul
      ((hH.comp (by fun_prop)).mul continuous_const))
  have hgc' : HasCompactSupport g' := by
    refine HasCompactSupport.intro ((hHc.isCompact.image continuous_fst).prod hac.isCompact)
      fun z hz => ?_
    by_contra h0
    exact hz ⟨⟨(z.1, u), subset_tsupport H fun h => h0 (by simp [g', h]), rfl⟩,
      subset_tsupport a fun h => h0 (by simp [g', h])⟩
  have hi' : Integrable g' ((volume : Measure W).prod volume) :=
    hg'.integrable_of_hasCompactSupport hgc'
  have h2 (w : W) : g (w, t) = ∫ y, g' (w, y) := by
    simp only [g, apertureTransform]
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [g', wave_add, real_inner_comm w y]
    ring
  simp only [h2]
  refine (integral_integral_swap (f := fun (w y : W) => g' (w, y)) hi').trans ?_
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [g', integral_const_mul, planeSum, φ, T]

end HearingTetrahedra.Wave.PoleMoment
