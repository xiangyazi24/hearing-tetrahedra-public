import HearingTetrahedra.Wave.RowEvaluation.FluxOffCentre

/-!
# The flux at small transverse frequencies

For small transverse frequencies the integral over the circle coordinate is taken first, and it
decays because the phase has no critical point there. Together with the bound for the other
frequencies the directions away from the centre do not contribute to the flux.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace W] [BorelSpace W] [MeasurableSpace V] [BorelSpace V]

/-- The circle coordinate is integrated first. -/
private theorem integral_circle_first {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] [MeasureSpace T] [BorelSpace T] [SFinite (volume : Measure T)]
    [IsFiniteMeasureOnCompacts (volume : Measure T)] {g : (W × ℝ) × T → ℂ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    ∫ x : W × ℝ, ∫ t : T, g (x, t) = ∫ q : T × W, ∫ u : ℝ, g ((q.2, u), q.1) := by
  have hi : Integrable g ((volume : Measure (W × ℝ)).prod (volume : Measure T)) :=
    hg.integrable_of_hasCompactSupport hc
  let j : (T × W) × ℝ → (W × ℝ) × T := fun q => ((q.1.2, q.2), q.1.1)
  let j' : (W × ℝ) × T → (T × W) × ℝ := fun q => ((q.2, q.1.1), q.1.2)
  have hj : Continuous j := by fun_prop
  have hj' : Continuous j' := by fun_prop
  have h1 : HasCompactSupport (g ∘ j) := by
    refine HasCompactSupport.intro (hc.isCompact.image hj') fun x hx => ?_
    by_contra h0
    exact hx ⟨j x, subset_tsupport g h0, rfl⟩
  have hi' : Integrable (g ∘ j) ((volume : Measure (T × W)).prod (volume : Measure ℝ)) :=
    (hg.comp hj).integrable_of_hasCompactSupport h1
  have h2 : MeasurePreserving (fun q : (T × W) × ℝ => (q.1.1, (q.1.2, q.2)))
      ((volume : Measure (T × W)).prod (volume : Measure ℝ))
        ((volume : Measure T).prod (volume : Measure (W × ℝ))) :=
    measurePreserving_prodAssoc (volume : Measure T) (volume : Measure W) (volume : Measure ℝ)
  have h3 : ∫ q : (T × W) × ℝ, (g ∘ j) q = ∫ q : T × (W × ℝ), g (q.2, q.1) :=
    h2.integral_comp (MeasurableEquiv.prodAssoc (α := T) (β := W) (γ := ℝ)).measurableEmbedding
      fun q : T × (W × ℝ) => g (q.2, q.1)
  exact (integral_prod_symm g hi |>.symm.trans (integral_prod g hi)).symm.trans
    ((integral_prod_symm g hi).symm.trans ((integral_prod_swap g).symm.trans
      (h3.symm.trans (integral_prod (g ∘ j) hi')))) |>.trans rfl

/-- The directions away from the centre do not contribute to the flux. -/
theorem exists_off_centre {Ψ ζ : W × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ)
    {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν) {H : W × ℝ → ℂ} (hH : ContDiff ℝ ∞ H)
    (hHc : HasCompactSupport H) (hν1 : ∀ x, H x ≠ 0 → ‖ν x‖ = 1)
    (hΨ1 : ∀ u, (0, u) ∈ tsupport H → fderiv ℝ Ψ (0, u) (0, 1) ≠ 0)
    (hζ1 : ∀ u, (0, u) ∈ tsupport H → fderiv ℝ ζ (0, u) (0, 1) = 0)
    {l : ℝ → ℂ} (hl : ContDiff ℝ ∞ l) (hlc : HasCompactSupport l) {C : V → ℂ}
    (hC : ContDiff ℝ ∞ C) (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : V)
    {b : V → ℂ} (hb : ContDiff ℝ ∞ b) (hbs : tsupport b ⊆ Metric.ball 0 (1 / 4)) {a : W → ℂ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, |s| ≤ η → ∀ k : ℝ, 1 ≤ k →
      ‖∫ x, wave k (Ψ x) * H x * cutAmplitude a l C f p b ζ ν s k x‖ ≤ D / k ^ N := by
  obtain ⟨n, hn, hn1⟩ := exists_smooth_norm (V := V)
  have hbc : HasCompactSupport b := (isCompact_closedBall (0 : V) (1 / 4)).of_isClosed_subset
    (isClosed_tsupport _) (hbs.trans Metric.ball_subset_closedBall)
  let T := markAmplitude l C f p b
  have hTs := tsupport_markAmplitude l C f p b
  have hT : ContDiff ℝ ∞ T := contDiff_markAmplitude hl hC hf p hb
  have hTc : HasCompactSupport T :=
    (hlc.isCompact.prod (hCc.isCompact.prod hbc.isCompact)).of_isClosed_subset
      (isClosed_tsupport _) hTs
  obtain ⟨μ, hμ, hslope⟩ := exists_circle_slope hn hΨ hζ hν hTc.isCompact hHc.isCompact hΨ1 hζ1
  let β : ContDiffBump (0 : W) := ⟨μ / 2, μ, half_pos hμ, half_lt_self hμ⟩
  let β' : ContDiffBump (0 : ℝ) := ⟨μ / 2, μ, half_pos hμ, half_lt_self hμ⟩
  have hβ : ContDiff ℝ ∞ fun x : W × ℝ => (β x.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (β.contDiff.comp contDiff_fst)
  let H₁ : W × ℝ → ℂ := fun x => (1 - (β x.1 : ℂ)) * H x
  let H₂ : W × ℝ → ℂ := fun x => (β x.1 : ℂ) * H x
  have hH₁ : ContDiff ℝ ∞ H₁ := (contDiff_const.sub hβ).mul hH
  have hH₂ : ContDiff ℝ ∞ H₂ := hβ.mul hH
  have hHc₁ : HasCompactSupport H₁ := hHc.mul_left
  have hHc₂ : HasCompactSupport H₂ := hHc.mul_left
  let ψ := circlePhase n Ψ ζ ν
  let G : ((MarkParam V × W) × ℝ) × ℝ → ℂ := fun z =>
    (β' z.1.2 : ℂ) * (T z.1.1.1 * H₂ (z.1.1.2, z.2))
  have hG : ContDiff ℝ ∞ G :=
    (Complex.ofRealCLM.contDiff.comp (β'.contDiff.comp (by fun_prop))).mul
      ((hT.comp (by fun_prop)).mul (hH₂.comp (by fun_prop)))
  let Z : Set (((MarkParam V × W) × ℝ) × ℝ) := {z | z.1.1.1 ∈ tsupport T ∧
    (z.1.1.2, z.2) ∈ tsupport H ∧ ‖z.1.1.2‖ ≤ μ ∧ |z.1.2| ≤ μ}
  have hZ : IsClosed Z := ((isClosed_tsupport T).preimage (by fun_prop)).inter
    (((isClosed_tsupport H).preimage (by fun_prop)).inter ((isClosed_le
      (f := fun z : ((MarkParam V × W) × ℝ) × ℝ => ‖z.1.1.2‖) (by fun_prop)
        continuous_const).inter (isClosed_le (f := fun z : ((MarkParam V × W) × ℝ) × ℝ =>
          |z.1.2|) (by fun_prop) continuous_const)))
  have hGZ : tsupport G ⊆ Z := by
    refine closure_minimal (fun z hz => ?_) hZ
    have h1 : β' z.1.2 ≠ 0 := fun h => hz (by simp [G, h])
    have h2 : T z.1.1.1 ≠ 0 := fun h => hz (by simp [G, h])
    have h3 : β z.1.1.2 ≠ 0 := fun h => hz (by simp [G, H₂, h])
    have h4 : H (z.1.1.2, z.2) ≠ 0 := fun h => hz (by simp [G, H₂, h])
    refine ⟨subset_tsupport T h2, subset_tsupport H h4, ?_, ?_⟩
    · exact (mem_ball_zero_iff.mp (β.support_eq ▸ mem_support.mpr h3)).le
    · exact (mem_ball_zero_iff.mp (β'.support_eq ▸ mem_support.mpr h1)).le
  have hGc : HasCompactSupport G := by
    have h1 : IsCompact ((fun x : (MarkParam V × (W × ℝ)) × ℝ =>
        (((x.1.1, x.1.2.1), x.2), x.1.2.2)) '' ((tsupport T ×ˢ tsupport H) ×ˢ Icc (-μ) μ)) :=
      ((hTc.isCompact.prod hHc.isCompact).prod isCompact_Icc).image (by fun_prop)
    refine h1.of_isClosed_subset (isClosed_tsupport _) fun z hz => ?_
    obtain ⟨h2, h3, _, h4⟩ := hGZ hz
    exact ⟨((z.1.1.1, (z.1.1.2, z.2)), z.1.2), ⟨⟨h2, h3⟩, abs_le.mp h4⟩, rfl⟩
  refine ⟨μ / 2, half_pos hμ, fun N => ?_⟩
  obtain ⟨D₁, hD₁, hfar⟩ := exists_far_bound hl.continuous hlc hC.continuous hCc hf.continuous p
    hb.continuous hbc ha hac Ψ ζ ν hH₁.continuous hHc₁ (half_pos hμ) (fun x hx => by
      by_contra h
      exact hx (by simp [H₁, β.one_of_mem_closedBall
        (mem_closedBall_zero_iff.mpr (not_le.mp h).le)])) N
  obtain ⟨D₂, hD₂, hdec⟩ := exists_uniform_decay volume (contDiff_circlePhase hn hΨ hζ hν)
    (v := fun _ => (1 : ℝ)) contDiff_const N hG hGc fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hGZ hz
      exact hslope _ h1 _ _ h2 _ h3 h4
  let S : Set (MarkParam V × W) := tsupport T ×ˢ (Prod.fst '' tsupport H₂)
  have hS : IsCompact S := hTc.isCompact.prod (hHc₂.isCompact.image continuous_fst)
  let J := ∫ y, ‖a y‖
  have hJ : 0 ≤ J := integral_nonneg fun y => norm_nonneg _
  have haw (k : ℝ) (w : W) : ‖apertureTransform a k w‖ ≤ J := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, norm_wave, one_mul, J]
  refine ⟨D₁ + J * D₂ * volume.real S, by positivity, fun s hs k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  let A := cutAmplitude a l C f p b ζ ν s k
  let I := innerAmplitude l C f p b ζ ν s k
  have hAe (x) : A x = apertureTransform a k x.1 * I x :=
    cutAmplitude_eq hl.continuous hlc hC.continuous hCc hf.continuous p hb.continuous hbc a ζ ν s
      k x
  have hA : Continuous A := by
    rw [show A = _ from funext hAe]
    exact ((continuous_apertureTransform ha.continuous hac k).comp continuous_fst).mul
      (continuous_innerAmplitude hl.continuous hlc hC.continuous hCc hf.continuous p
        hb.continuous hbc hζ.continuous hν.continuous s k)
  let g : (W × ℝ) × MarkParam V → ℂ := fun z => apertureTransform a k z.1.1 *
    (wave k (ψ (((z.2, z.1.1), s), z.1.2)) * (T z.2 * H₂ z.1))
  have hac' := continuous_apertureTransform ha.continuous hac k
  have hg : Continuous g := (hac'.comp (by fun_prop)).mul (((contDiff_wave k).continuous.comp
    ((contDiff_circlePhase hn hΨ hζ hν).continuous.comp (by fun_prop))).mul
      ((hT.continuous.comp continuous_snd).mul (hH₂.continuous.comp continuous_fst)))
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (hHc₂.isCompact.prod hTc.isCompact) fun z hz => ?_
    by_cases h1 : z.1 ∈ tsupport H₂
    · have h2 : z.2 ∉ tsupport T := fun h2 => hz ⟨h1, h2⟩
      simp [g, image_eq_zero_of_notMem_tsupport h2]
    · simp [g, image_eq_zero_of_notMem_tsupport h1]
  have hpt (x : W × ℝ) : wave k (Ψ x) * H₂ x * A x = ∫ t, g (x, t) := by
    by_cases hx : H₂ x = 0
    · simp [g, hx]
    have hx' : H x ≠ 0 := fun h => hx (by simp [H₂, h])
    rw [hAe]
    simp only [g, I, innerAmplitude]
    rw [integral_const_mul, mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : T t = 0
    · have ht' : markAmplitude l C f p b t = 0 := ht
      simp [ht, ht']
    have h1 : n (ν x - t.2.2) = ‖ν x - t.2.2‖ := by
      refine (hn1 _ ?_).self_of_nhds
      have h2 := mem_ball_zero_iff.mp (hbs (hTs (subset_tsupport T ht)).2.2)
      have h3 := norm_sub_norm_le (ν x) t.2.2
      rw [hν1 x hx'] at h3
      linarith
    simp only [ψ, circlePhase, h1, wave_add, T]
    ring
  have hnear : ‖∫ x, wave k (Ψ x) * H₂ x * A x‖ ≤ J * D₂ * volume.real S / k ^ N := by
    simp only [hpt]
    rw [integral_circle_first hg hgc, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)]
    · refine (norm_setIntegral_le_of_norm_le_const (C := J * (D₂ / k ^ N)) hS.measure_lt_top
        fun q _ => ?_).trans_eq (by ring)
      have h1 := hdec (q, s) k hk0
      have h2 : β' s = 1 := β'.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hs)
      simp only [G, h2, Complex.ofReal_one, one_mul] at h1
      simp only [g, integral_const_mul]
      rw [norm_mul]
      exact mul_le_mul (haw k _) h1 (norm_nonneg _) hJ
    · intro q hq
      have h1 (u : ℝ) : g ((q.2, u), q.1) = 0 := by
        by_cases h2 : q.1 ∈ tsupport T
        · have h3 : (q.2, u) ∉ tsupport H₂ := fun h3 => hq ⟨h2, ⟨_, h3, rfl⟩⟩
          simp [g, image_eq_zero_of_notMem_tsupport h3]
        · simp [g, image_eq_zero_of_notMem_tsupport h2]
      simp [h1]
  have hi {h : W × ℝ → ℂ} (hh : Continuous h) (hhc : HasCompactSupport h) :
      Integrable fun x => wave k (Ψ x) * h x * A x := by
    refine (((contDiff_wave k).continuous.comp hΨ.continuous).mul hh |>.mul
      hA).integrable_of_hasCompactSupport hhc.mul_left.mul_right
  have hsum : ∫ x, wave k (Ψ x) * H x * A x =
      (∫ x, wave k (Ψ x) * H₁ x * A x) + ∫ x, wave k (Ψ x) * H₂ x * A x := by
    rw [← integral_add (hi hH₁.continuous hHc₁) (hi hH₂.continuous hHc₂)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [H₁, H₂]
    ring
  change ‖∫ x, wave k (Ψ x) * H x * A x‖ ≤ _
  rw [hsum, add_div]
  exact (norm_add_le _ _).trans (add_le_add (hfar s k hk) hnear)

end HearingTetrahedra.Wave.RowEvaluation
