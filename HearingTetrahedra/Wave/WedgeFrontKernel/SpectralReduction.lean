import HearingTetrahedra.Wave.WedgeFrontKernel.CircularKernel
import HearingTetrahedra.Wave.WedgeFrontKernel.RapidNear
import HearingTetrahedra.Wave.RowEvaluation.FrontKernel

/-!
# From the tested half-wave operator to a pointwise kernel

The spectral integral of the wedge modes against a joint weight is the integral of a pointwise
kernel against the weight. For a positive carrier frequency the half-wave kernel differs from
the cosine kernel by a rapidly decreasing term. A pointwise expansion of the cosine kernel
therefore gives an expansion of the tested half-wave operator, for an arbitrary comparison
kernel.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The pairs of points of a wedge with radii at most `S`. -/
def wedgePairs (β S : ℝ) : Set (Point × Point) :=
  {z | z.1 ∈ wedgeSet β ∧ z.2 ∈ wedgeSet β ∧ (0 < ‖planePart z.1‖ ∧ ‖planePart z.1‖ ≤ S) ∧
    0 < ‖planePart z.2‖ ∧ ‖planePart z.2‖ ≤ S}

/-- The pointwise spectral kernel of a function of the frequency on a wedge. -/
def spectralKernel (β : ℝ) (h : ℝ → ℂ) (x y : Point) : ℂ :=
  ∫ a, h (axialFrequency a) * (wedgeMode β a x * conj (wedgeMode β a y)) ∂radialMeasure univ

/-- The modes of the wedge model with a positive opening. -/
theorem wedge_modes_mode {β : ℝ} (hβ : 0 ≤ β) (a : ModeIndex) (x : Point) :
    ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)).mode a x =
      wedgeMode β a x := by
  change wedgeMode (max β 0) a x = _
  rw [max_eq_left hβ]

/-- The spectral integral against a joint weight is the integral of the spectral kernel. -/
theorem spectral_fubini {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {h : ℝ → ℂ} (hh : Continuous h) {C : ℝ}
    (hC : ∀ x, ‖h x‖ ≤ C / (1 + x ^ 2) ^ 5) {S : ℝ} {W : Point × Point → ℂ} (hW : Continuous W)
    (hWc : HasCompactSupport W) (hWs : tsupport W ⊆ wedgePairs β S) :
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
      (m1.mul (Complex.continuous_conj.measurable.comp m2))).mul
        (hW.measurable.comp measurable_snd)
  have hWi : Integrable W := hW.integrable_of_hasCompactSupport hWc
  have hslice (z : Point × Point) : Integrable (fun a => G (a, z)) (radialMeasure univ) ∧
      ∫ a, ‖G (a, z)‖ ∂radialMeasure univ ≤ K * ‖W z‖ := by
    by_cases hz : z ∈ tsupport W
    · obtain ⟨h1, h2, h3, h4⟩ := hWs hz
      obtain ⟨i1, i2, -⟩ := hK z.1 h1 z.2 h2 h3.1 h3.2 h4.1 h4.2
      refine ⟨i1.mul_const (W z), ?_⟩
      simp only [G, norm_mul _ (W z)]
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right i2 (norm_nonneg _)
    · have h1 : W z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp only [G, h1, mul_zero, norm_zero, integral_zero, le_refl, and_true]
      exact integrable_zero _ _ _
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

/-- The time transform of a time test is a translate of the transform of its cutoff. -/
theorem timeTransform_timeTest (ρ : ℝ → ℝ) (K s : ℝ) :
    timeTransform (timeTest ρ K) s = timeTransform (fun t => (ρ t : ℂ)) (K + s) := by
  unfold timeTransform
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  beta_reduce
  rw [timeTest, wave, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- For a positive carrier frequency the half-wave kernel is the cosine kernel up to a
rapidly decreasing term. -/
theorem exists_halfwave_bound {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (S : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℝ, 0 < K → ∀ z ∈ wedgePairs β S,
      ‖spectralKernel β (fun s => timeTransform (timeTest ρ K) (-s)) z.1 z.2 -
        spectralKernel β (cosineTransform (timeTest ρ K)) z.1 z.2‖ ≤ C / K ^ N := by
  let f : ℝ → ℂ := fun t => (ρ t : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hρ
  have hfc : HasCompactSupport f := hc.comp_left Complex.ofReal_zero
  have hTc (K : ℝ) : HasCompactSupport (timeTest ρ K) :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_timeTest_subset ρ K)
  obtain ⟨D, hD0, hD⟩ := timeTransform_decay hf hfc (5 + N)
  -- A fixed majorant in the frequency.
  let m : ℝ → ℂ := fun x => ((D / (1 + x ^ 2) ^ 5 : ℝ) : ℂ)
  have hpos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity
  have hm : Continuous m := by
    refine Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun x => ?_)
    exact (pow_pos (hpos x) 5).ne'
  have hmn (x : ℝ) : ‖m x‖ = D / (1 + x ^ 2) ^ 5 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hD0 (pow_pos (hpos x) 5).le)]
  obtain ⟨M, hM0, hM⟩ := exists_wedge_spectral hβ hm (fun x => (hmn x).le) S
  refine ⟨M, hM0, fun K hK z hz => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨i1, i2, -⟩ := hM z.1 h1 z.2 h2 h3.1 h3.2 h4.1 h4.2
  have hφ := contDiff_timeTest hρ K
  have ht := continuous_timeTransform hφ (hTc K)
  obtain ⟨A, -, hA⟩ := cosineTransform_decay hφ (hTc K) 5
  obtain ⟨B, -, hB⟩ := timeTransform_decay hφ (hTc K) 5
  have hcos : Continuous (cosineTransform (timeTest ρ K)) := ht.add (ht.comp continuous_neg)
  obtain ⟨_, _, hc1⟩ := exists_wedge_spectral hβ hcos hA S
  obtain ⟨_, _, hc2⟩ := exists_wedge_spectral hβ (ht.comp continuous_neg)
    (fun x => (hB (-x)).trans_eq (by rw [neg_sq])) S
  obtain ⟨j1, -⟩ := hc1 z.1 h1 z.2 h2 h3.1 h3.2 h4.1 h4.2
  obtain ⟨j2, -⟩ := hc2 z.1 h1 z.2 h2 h3.1 h3.2 h4.1 h4.2
  have j3 : Integrable (fun a => timeTransform (timeTest ρ K) (-axialFrequency a) *
      (wedgeMode β a z.1 * conj (wedgeMode β a z.2))) (radialMeasure univ) := j2
  have hbound (s : ℝ) (hs : 0 ≤ s) : ‖timeTransform (timeTest ρ K) s‖ ≤ (K ^ N)⁻¹ * ‖m s‖ := by
    rw [timeTransform_timeTest, hmn]
    refine (hD (K + s)).trans ?_
    have e1 : 1 + s ^ 2 ≤ 1 + (K + s) ^ 2 := by nlinarith
    have e2 : K ≤ 1 + (K + s) ^ 2 := by nlinarith [sq_nonneg (K - 1), mul_nonneg hK.le hs]
    have e3 : (1 + s ^ 2) ^ 5 * K ^ N ≤ (1 + (K + s) ^ 2) ^ (5 + N) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (hpos s).le e1 5) (pow_le_pow_left₀ hK.le e2 N)
        (pow_nonneg hK.le N) (pow_nonneg (hpos _).le 5)
    refine (div_le_div_of_nonneg_left hD0
      (mul_pos (pow_pos (hpos s) 5) (pow_pos hK N)) e3).trans_eq ?_
    rw [div_mul_eq_div_div, div_eq_inv_mul]
  rw [spectralKernel, spectralKernel]
  have hsub : (∫ a, timeTransform (timeTest ρ K) (-axialFrequency a) *
      (wedgeMode β a z.1 * conj (wedgeMode β a z.2)) ∂radialMeasure univ) -
        ∫ a, cosineTransform (timeTest ρ K) (axialFrequency a) *
          (wedgeMode β a z.1 * conj (wedgeMode β a z.2)) ∂radialMeasure univ =
      ∫ a, -(timeTransform (timeTest ρ K) (axialFrequency a) *
        (wedgeMode β a z.1 * conj (wedgeMode β a z.2))) ∂radialMeasure univ := by
    rw [← integral_sub j3 j1]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [cosineTransform]
    ring
  rw [hsub, div_eq_inv_mul]
  refine (norm_integral_le_of_norm_le (i1.norm.const_mul (K ^ N)⁻¹) (ae_of_all _ fun a => ?_)).trans
    ?_
  · rw [norm_neg, norm_mul, norm_mul (m _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound _ (Real.sqrt_nonneg _)) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left i2 (inv_nonneg.mpr (pow_nonneg hK.le N))

/-- The tested half-wave operator of a wedge is the integral of the half-wave kernel. -/
theorem testedWave_eq {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) {S : ℝ} {W : Point × Point → ℂ} (hW : Continuous W)
    (hWc : HasCompactSupport W) (hWs : tsupport W ⊆ wedgePairs β S) (K : ℝ) :
    Integrable (fun z => spectralKernel β (fun s => timeTransform (timeTest ρ K) (-s)) z.1 z.2 *
      W z) ∧
    testedWave ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) ρ W K =
      ∫ z, spectralKernel β (fun s => timeTransform (timeTest ρ K) (-s)) z.1 z.2 * W z := by
  have hφ := contDiff_timeTest hρ K
  have hφc : HasCompactSupport (timeTest ρ K) :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_timeTest_subset ρ K)
  obtain ⟨B, -, hB⟩ := timeTransform_decay hφ hφc 5
  obtain ⟨h1, h2⟩ := spectral_fubini hβ ((continuous_timeTransform hφ hφc).comp continuous_neg)
    (fun x => (hB (-x)).trans_eq (by rw [neg_sq])) hW hWc hWs
  refine ⟨h1, Eq.trans ?_ h2⟩
  rw [testedWave]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [wedge_modes_mode hβ.1.le, comp_apply]
  rw [timeTransform_timeTest, ← sub_eq_add_neg]
  rfl

/-- A pointwise expansion of the cosine kernel near two interior points gives the expansion
of the tested half-wave operator, uniformly for joint weights with small support. -/
theorem tested_reduction {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) {S : ℝ} {x₀ y₀ : Point} (hS : wedgePairs β S ∈ 𝓝 (x₀, y₀))
    {T : ℝ → Point → Point → ℂ} (hT : ∀ K, Continuous fun z : Point × Point => T K z.1 z.2)
    (hmain : RapidNear (x₀, y₀) fun z K =>
      spectralKernel β (cosineTransform (timeTest ρ K)) z.1 z.2 - T K z.1 z.2) :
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
  have i2 : Integrable fun z : Point × Point => T k z.1 z.2 * W z :=
    ((hT k).mul hW.continuous).integrable_of_hasCompactSupport hWc.mul_left
  have i3 : Integrable W := hW.continuous.integrable_of_hasCompactSupport hWc
  rw [e1, ← integral_sub i1 i2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (i3.norm.const_mul _) (ae_of_all _ fun z => ?_)
  rw [← sub_mul, norm_mul]
  by_cases hz : z ∈ tsupport W
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    obtain ⟨u1, u2⟩ := hprod (hWs hz)
    have b1 := h1 z u1 k hk
    have b2 := h2 k hk z u2
    rw [add_div, ← sub_add_sub_cancel _ (spectralKernel β (cosineTransform (timeTest ρ k)) z.1 z.2)]
    exact (norm_add_le _ _).trans ((add_le_add b2 b1).trans_eq (add_comm _ _))
  · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero, mul_zero, mul_zero]

end HearingTetrahedra.Wave.WedgeFrontKernel
