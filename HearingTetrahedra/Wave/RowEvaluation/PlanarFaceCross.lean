import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkKernel

/-!
# The wedge front at a face for weights that cross the face

The modes of a wedge vanish off the wedge, so the tested half-wave operator only sees the joint
weight on the product of the wedge with itself. Near two face points it equals the integral of
the front kernel against the weight over that product, up to every power of the frequency,
without any condition on the support of the weight relative to the face.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The spectral integral against an integrable weight with bounded radii on the wedge is the
integral of the spectral kernel. -/
private theorem spectral_fubini_rough {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {h : ℝ → ℂ}
    (hh : Continuous h) {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C / (1 + x ^ 2) ^ 5) {S : ℝ}
    {W : Point × Point → ℂ} (hWm : Measurable W) (hWi : Integrable W)
    (hWs : ∀ z, W z ≠ 0 → z ∈ wedgePairs β S) :
    Integrable (fun z => spectralKernel β h z.1 z.2 * W z) ∧
      ∫ a, h (axialFrequency a) * (∫ z : Point × Point,
        wedgeMode β a z.1 * conj (wedgeMode β a z.2) * W z) ∂radialMeasure univ =
          ∫ z, spectralKernel β h z.1 z.2 * W z := by
  let F := (WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)
  have : SigmaFinite (radialMeasure univ) := F.sigmaFinite
  have hfreq : Measurable axialFrequency := F.measurable_frequency
  have hmode : Measurable (uncurry (wedgeMode β)) := by
    have h1 : uncurry (wedgeMode β) = uncurry F.mode := by
      funext q
      exact (wedge_modes_mode hβ.1.le q.1 q.2).symm
    rw [h1]
    exact F.measurable_mode
  obtain ⟨K, hK0, hK⟩ := exists_wedge_spectral hβ hh hC S
  let G : ModeIndex × (Point × Point) → ℂ := fun q => h (axialFrequency q.1) *
    (wedgeMode β q.1 q.2.1 * conj (wedgeMode β q.1 q.2.2)) * W q.2
  have m1 : Measurable fun q : ModeIndex × (Point × Point) => wedgeMode β q.1 q.2.1 :=
    hmode.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have m2 : Measurable fun q : ModeIndex × (Point × Point) => wedgeMode β q.1 q.2.2 :=
    hmode.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hGm : Measurable G :=
    ((hh.measurable.comp (hfreq.comp measurable_fst)).mul
      (m1.mul (Complex.continuous_conj.measurable.comp m2))).mul (hWm.comp measurable_snd)
  have hslice (z : Point × Point) : Integrable (fun a => G (a, z)) (radialMeasure univ) ∧
      ∫ a, ‖G (a, z)‖ ∂radialMeasure univ ≤ K * ‖W z‖ := by
    by_cases hz : W z = 0
    · simp only [G, hz, mul_zero, norm_zero, integral_zero, le_refl, and_true]
      exact integrable_zero _ _ _
    · obtain ⟨h1, h2, h3, h4⟩ := hWs z hz
      obtain ⟨i1, i2, -⟩ := hK z.1 h1 z.2 h2 h3.1 h3.2 h4.1 h4.2
      refine ⟨i1.mul_const (W z), ?_⟩
      simp only [G, norm_mul _ (W z)]
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right i2 (norm_nonneg _)
  have hGi : Integrable G ((radialMeasure univ).prod volume) := by
    refine (integrable_prod_iff' hGm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun z => (hslice z).1, ?_⟩
    refine (hWi.norm.const_mul K).mono'
      hGm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun a => norm_nonneg _)]
    exact (hslice z).2
  have hpoint (z : Point × Point) : ∫ a, G (a, z) ∂radialMeasure univ =
      spectralKernel β h z.1 z.2 * W z := by
    have h1 := integral_mul_const (μ := radialMeasure univ) (W z) (fun a =>
      h (axialFrequency a) * (wedgeMode β a z.1 * conj (wedgeMode β a z.2)))
    exact h1
  constructor
  · have h1 := hGi.integral_prod_right
    simpa only [hpoint] using h1
  · have h1 : ∫ a, (∫ z, G (a, z)) ∂radialMeasure univ =
        ∫ z, (∫ a, G (a, z) ∂radialMeasure univ) :=
      integral_integral_swap (f := fun a z => G (a, z)) hGi
    simp only [hpoint] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    beta_reduce
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [G]
    ring

/-- The tested half-wave operator of a wedge only sees the weight on the product of the wedge
with itself. -/
theorem testedWave_wedge_indicator {β : ℝ} (hβ : 0 ≤ β) (ρ : ℝ → ℝ) (W : Point × Point → ℂ)
    (k : ℝ) :
    testedWave ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) ρ W k =
      testedWave ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) ρ
        ((wedgeSet β ×ˢ wedgeSet β).indicator W) k := by
  unfold testedWave
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun z => ?_))
  simp only [wedge_modes_mode hβ]
  by_cases hz : z ∈ wedgeSet β ×ˢ wedgeSet β
  · simp only [indicator_of_mem hz]
  · rw [indicator_of_notMem hz, mul_zero]
    rcases not_and_or.mp hz with h | h
    · have h0 : wedgeMode β a z.1 = 0 := indicator_of_notMem h _
      rw [h0, zero_mul, zero_mul]
    · have h0 : wedgeMode β a z.2 = 0 := indicator_of_notMem h _
      rw [h0, map_zero, mul_zero, zero_mul]

/-- **The wedge front at a face, for weights that cross the face.** For joint weights supported
near two face points, the tested half-wave operator of the wedge equals the integral over the
product of the wedge with itself of the front kernel with both azimuths zero against the weight,
up to every power of the frequency. -/
theorem testedWave_faceFront_cross {β : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hν : Real.sin (Real.pi * (Real.pi / (2 * β))) ≠ 0) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    {x₀ y₀ : Point} (hx : planePart x₀ = (r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I))
    (hy : planePart y₀ = (r' : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) {ℓ : ℝ}
    (hℓ : ℓ = Real.sqrt ((r + r') ^ 2 + (x₀ 2 - y₀ 2) ^ 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ, WindowCutoff ρ ℓ ε →
      ∀ b : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ b →
        tsupport b ⊆ Metric.ball ![(x₀ 2 - y₀ 2) / ℓ, 0, 0] ε →
        b =ᶠ[𝓝 ![(x₀ 2 - y₀ 2) / ℓ, 0, 0]] 1 →
          ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ᶠ k : ℝ in atTop,
            ∀ W : Point × Point → ℂ, ContDiff ℝ ∞ W →
              tsupport W ⊆ Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ →
              ‖testedWave ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) ρ W k -
                ∫ z in wedgeSet β ×ˢ wedgeSet β,
                  frontKernel (Real.pi / β) 0 0 b k z.1 z.2 * W z‖ ≤
                  C / k ^ N * ∫ z, ‖W z‖ := by
  have hβ1 : β ∈ Ioo 0 Real.pi := ⟨hβ.1, by linarith [hβ.2, Real.pi_pos]⟩
  obtain ⟨ε, hε, h⟩ := rapidNear_faceFront hβ hν hr hr' hx hy hℓ
  refine ⟨ε, hε, fun ρ hw b hb hbt hb1 => ?_⟩
  obtain ⟨hT, U, hU, hUN⟩ := h ρ hw b hb hbt hb1
  have hρ : ContDiff ℝ ∞ ρ := contDiff_infty.mpr hw.smooth
  let S : ℝ := max ‖planePart x₀‖ ‖planePart y₀‖ + 1
  have c1 : Continuous fun z : Point × Point => ‖planePart z.1‖ := by
    unfold planePart
    fun_prop
  have c2 : Continuous fun z : Point × Point => ‖planePart z.2‖ := by
    unfold planePart
    fun_prop
  have l1 : ‖planePart x₀‖ < S := (le_max_left _ _).trans_lt (lt_add_one _)
  have l2 : ‖planePart y₀‖ < S := (le_max_right _ _).trans_lt (lt_add_one _)
  have e1 : ∀ᶠ z : Point × Point in 𝓝 (x₀, y₀), ‖planePart z.1‖ < S :=
    c1.continuousAt.eventually_lt_const l1
  have e2 : ∀ᶠ z : Point × Point in 𝓝 (x₀, y₀), ‖planePart z.2‖ < S :=
    c2.continuousAt.eventually_lt_const l2
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (e1.and e2))
  rw [← ball_prod_same] at hball
  refine ⟨δ, hδ, fun N => ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := hUN N
  obtain ⟨C₂, hC₂, h2⟩ := exists_halfwave_bound hβ1 hρ hw.compact S N
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk W hW hWb
  have hA : MeasurableSet (wedgeSet β ×ˢ wedgeSet β) :=
    (measurableSet_wedgeSet β).prod (measurableSet_wedgeSet β)
  have hWc : HasCompactSupport W := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall x₀ δ).prod (isCompact_closedBall y₀ δ)) fun z hz => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
    exact prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall (hWb h)
  have i3 : Integrable W := hW.continuous.integrable_of_hasCompactSupport hWc
  let V : Point × Point → ℂ := (wedgeSet β ×ˢ wedgeSet β).indicator W
  have hVm : Measurable V := hW.continuous.measurable.indicator hA
  have hVi : Integrable V := i3.indicator hA
  have hVs : ∀ z, V z ≠ 0 → z ∈ wedgePairs β S := fun z hz => by
    have w : z ∈ wedgeSet β ×ˢ wedgeSet β := mem_of_indicator_ne_zero hz
    have t : z ∈ tsupport W := by
      refine subset_tsupport W ?_
      rw [mem_support]
      intro h0
      exact hz ((indicator_of_mem w W).trans h0)
    have s := (hball (hWb t)).2
    exact ⟨w.1, w.2, ⟨(polar_of_wedge w.1).1, s.1.le⟩, (polar_of_wedge w.2).1, s.2.le⟩
  have hφ (K : ℝ) := contDiff_timeTest hρ K
  have hφc (K : ℝ) : HasCompactSupport (timeTest ρ K) :=
    hw.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_timeTest_subset ρ K)
  obtain ⟨B, -, hB⟩ := timeTransform_decay (hφ k) (hφc k) 5
  obtain ⟨i1, e⟩ := spectral_fubini_rough hβ1
    ((continuous_timeTransform (hφ k) (hφc k)).comp continuous_neg)
    (fun x => (hB (-x)).trans_eq (by rw [neg_sq])) hVm hVi hVs
  have hwave : testedWave ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) ρ W k =
      ∫ z, spectralKernel β (fun s => timeTransform (timeTest ρ k) (-s)) z.1 z.2 * V z := by
    refine (testedWave_wedge_indicator hβ.1.le ρ W k).trans (Eq.trans ?_ e)
    rw [testedWave]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [wedge_modes_mode hβ1.1.le, comp_apply]
    rw [timeTransform_timeTest, ← sub_eq_add_neg]
    rfl
  have hfront : (∫ z in wedgeSet β ×ˢ wedgeSet β,
      frontKernel (Real.pi / β) 0 0 b k z.1 z.2 * W z) =
        ∫ z, frontKernel (Real.pi / β) 0 0 b k z.1 z.2 * V z := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    exact indicator_mul_right (wedgeSet β ×ˢ wedgeSet β)
      (fun z : Point × Point => frontKernel (Real.pi / β) 0 0 b k z.1 z.2) W
  have i2 : Integrable fun z : Point × Point =>
      frontKernel (Real.pi / β) 0 0 b k z.1 z.2 * V z := by
    have h0 : Integrable fun z : Point × Point =>
        frontKernel (Real.pi / β) 0 0 b k z.1 z.2 * W z :=
      ((hT k).mul hW.continuous).integrable_of_hasCompactSupport hWc.mul_left
    refine (h0.indicator hA).congr (ae_of_all _ fun z => ?_)
    exact indicator_mul_right (wedgeSet β ×ˢ wedgeSet β)
      (fun z : Point × Point => frontKernel (Real.pi / β) 0 0 b k z.1 z.2) W
  have i1' : Integrable fun z : Point × Point =>
      spectralKernel β (fun s => timeTransform (timeTest ρ k) (-s)) z.1 z.2 * V z := i1
  rw [hwave, hfront, ← integral_sub i1' i2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (i3.norm.const_mul _) (ae_of_all _ fun z => ?_)
  rw [← sub_mul, norm_mul]
  have hC : 0 ≤ (C₁ + C₂) / k ^ N := div_nonneg (add_nonneg hC₁ hC₂) (pow_nonneg hk.le N)
  by_cases hz : V z = 0
  · rw [hz, norm_zero, mul_zero]
    exact mul_nonneg hC (norm_nonneg _)
  · have w : z ∈ wedgeSet β ×ˢ wedgeSet β := mem_of_indicator_ne_zero hz
    have hVW : V z = W z := indicator_of_mem w W
    have t : z ∈ tsupport W := subset_tsupport W (mem_support.mpr (hVW ▸ hz))
    rw [hVW]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have u := (hball (hWb t)).1
    have b1 := h1 z u k hk
    have b2 := h2 k hk z (hVs z hz)
    obtain ⟨A, -, hA5⟩ := cosineTransform_decay (hφ k) (hφc k) 5
    have ht := continuous_timeTransform (hφ k) (hφc k)
    have hcos : Continuous (cosineTransform (timeTest ρ k)) := ht.add (ht.comp continuous_neg)
    beta_reduce at b1
    rw [← spectralKernel_face hβ hcos hA5 w.1 w.2] at b1
    rw [add_div, ← sub_add_sub_cancel _
      (spectralKernel β (cosineTransform (timeTest ρ k)) z.1 z.2)]
    exact (norm_add_le _ _).trans ((add_le_add b2 b1).trans_eq (add_comm _ _))

end HearingTetrahedra.Wave.RowEvaluation
