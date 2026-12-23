import HearingTetrahedra.Wave.PoleMoment.PlaneResponse

/-!
# Bounds of the base integral of one plane wave

For directions in a compact set the base integral of one plane wave is bounded and Lipschitz in
the direction, with constants of the size of a fixed power of the frequency. For unit directions
it is given by the kernel of the short gap up to every power of the frequency.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

variable {c₀ : Point → ℝ} {c : Point → ℂ} {f : ℝ → ℝ} {p₀ p : Point} {ν : Dir → Point}
  {M : Point × Dir → ℝ}

/-- The short gap applied to one plane wave, as a function of the position. -/
def gapResponse (e : Point ≃ᵃⁱ[ℝ] Point) (c : Point → ℂ) (f : ℝ → ℝ) (p₀ p : Point)
    (ν : Dir → Point) (M : Point × Dir → ℝ) (κ : ℝ → ℂ) (k : ℝ) (d : Dir) (z : Point) : ℂ :=
  gapOp (WaveModel.free.modes e) (timeTest κ k)
    (fun y => stepAperture c f p₀ p z y * wave k (⟪ν d, y⟫ + M (z, d))) z

/-- The base integral of one plane wave as an integral over the first mark. -/
theorem planeResponse_eq (e : Point ≃ᵃⁱ[ℝ] Point) (c₀ : Point → ℝ) (c : Point → ℂ) (f : ℝ → ℝ)
    (p₀ p : Point) (ν : Dir → Point) (M : Point × Dir → ℝ) (κ : ℝ → ℂ) (k : ℝ) (d : Dir) :
    planeResponse e c₀ c f p₀ p ν M κ k d =
      ∫ z, (c₀ z : ℂ) * gapResponse e c f p₀ p ν M κ k d z := by
  simp only [planeResponse, baseIntegral, gapResponse, stepAperture, dirPhase, mul_assoc]

/-- The short gap applied to one plane wave is measurable in the position. -/
theorem measurable_gapResponse (e : Point ≃ᵃⁱ[ℝ] Point) (hc : Continuous c) (hf : Continuous f)
    (p₀ p : Point) (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {κ : ℝ → ℂ} {k : ℝ}
    (htm : Measurable (timeTest κ k)) (d : Dir) :
    Measurable (gapResponse e c f p₀ p ν M κ k d) := by
  have h1 : Continuous fun x : Point × Point =>
      ((f ⟪x.1 - p₀, p⟫ - f ⟪x.2 - p₀, p⟫ : ℝ) : ℂ) * wave k (dirPhase ν M x.2 x.1 d) := by
    refine (Complex.continuous_ofReal.comp ((hf.comp ((by fun_prop : Continuous
      fun x : Point × Point => x.1 - p₀).inner continuous_const)).sub (hf.comp ((by fun_prop :
        Continuous fun x : Point × Point => x.2 - p₀).inner continuous_const)))).mul ?_
    exact (contDiff_wave k).continuous.comp (continuous_dirPhase_comp hν hM continuous_snd
      continuous_fst continuous_const)
  have h2 := measurable_gapOp_diagonal (WaveModel.free.modes e) htm hc.measurable
    (Φ := fun z y => ((f ⟪z - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) * wave k (dirPhase ν M y z d))
    h1.measurable
  refine (congrArg Measurable (funext fun z => ?_)).mp h2
  simp only [gapResponse, stepAperture, dirPhase, mul_assoc]

/-- The short gap applied to one plane wave is bounded, and it is Lipschitz in the direction. -/
theorem gapResponse_bounds (e : Point ≃ᵃⁱ[ℝ] Point) (hc : ContDiff ℝ ∞ c)
    (hcc : HasCompactSupport c) (hf : ContDiff ℝ ∞ f) {κ : ℝ → ℂ} (hκ : Continuous κ) {η : ℝ}
    (hκs : tsupport κ ⊆ Icc (-η) η) {k I : ℝ} (hk : 1 ≤ k) (z : Point)
    (hi : Integrable (apertureTransform (stepAperture c f p₀ p z) k))
    (hI : ∫ w, ‖apertureTransform (stepAperture c f p₀ p z) k w‖ ≤ I) (d d' : Dir) :
    ‖gapResponse e c f p₀ p ν M κ k d z‖ ≤ I * k ^ 3 * ∫ s, ‖κ s‖ ∧
    ‖gapResponse e c f p₀ p ν M κ k d z - gapResponse e c f p₀ p ν M κ k d' z‖ ≤
      I * k ^ 4 * ((‖z‖ + η) * ‖ν d - ν d'‖ + |M (z, d) - M (z, d')|) * ∫ s, ‖κ s‖ := by
  have hκc : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  have hκi : Integrable κ := hκ.integrable_of_hasCompactSupport hκc
  have hI0 : 0 ≤ I := (integral_nonneg fun w => norm_nonneg _).trans hI
  have hk0 : 0 < k := one_pos.trans_le hk
  let g : Dir → Point → ℂ := fun d y =>
    stepAperture c f p₀ p z y * wave k (⟪ν d, y⟫ + M (z, d))
  have hg (d : Dir) : ContDiff ℝ ∞ (g d) := (contDiff_stepAperture hc hf p₀ p z).mul
    ((contDiff_wave k).comp ((contDiff_const.inner ℝ contDiff_id).add contDiff_const))
  have hgc (d : Dir) : HasCompactSupport (g d) := by
    have h1 : HasCompactSupport (stepAperture c f p₀ p z) := hcc.mul_right
    exact h1.mul_right
  have hform (d : Dir) : gapResponse e c f p₀ p ν M κ k d z =
      ∫ s, κ s * (wave k s * freeWave s (g d) z) := gapOp_free e hκ hκc k (hg d) (hgc d) z
  have hint (d : Dir) : Integrable fun s => κ s * (wave k s * freeWave s (g d) z) :=
    (hκ.mul ((contDiff_wave k).continuous.mul
      (continuous_freeWave_time (hg d) (hgc d) z))).integrable_of_hasCompactSupport hκc.mul_right
  constructor
  · rw [hform]
    refine (norm_integral_le_of_norm_le (hκi.norm.const_mul (I * k ^ 3))
      (ae_of_all _ fun s => ?_)).trans_eq (integral_const_mul _ _)
    rw [norm_mul, norm_mul, RowEvaluation.norm_wave, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (freeWave_plane_bounds hk hi hI s (ν d) (ν d) z (M (z, d)) (M (z, d))).1 (norm_nonneg _)
  · rw [hform, hform, ← integral_sub (hint d) (hint d')]
    refine (norm_integral_le_of_norm_le (hκi.norm.const_mul _)
      (ae_of_all _ fun s => ?_)).trans_eq (integral_const_mul _ _)
    rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, RowEvaluation.norm_wave, one_mul, mul_comm]
    by_cases hs : s ∈ tsupport κ
    · refine mul_le_mul_of_nonneg_right ((freeWave_plane_bounds hk hi hI s (ν d) (ν d') z
        (M (z, d)) (M (z, d'))).2.trans ?_) (norm_nonneg _)
      have h1 : |s| ≤ η := abs_le.mpr (hκs hs)
      gcongr
    · simp [image_eq_zero_of_notMem_tsupport hs]

/-- **The base integral of one plane wave** is bounded and Lipschitz in the direction, on compact
convex sets of directions, with constants of the size of a power of the frequency. -/
theorem exists_response_bounds (e : Point ≃ᵃⁱ[ℝ] Point) (hc₀ : Continuous c₀)
    (hc₀c : HasCompactSupport c₀) (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hf : ContDiff ℝ ∞ f) (p₀ p : Point) (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {K : Set Dir}
    (hK : IsCompact K) (hKc : Convex ℝ K) {η : ℝ} (hη : 0 ≤ η) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ κ : ℝ → ℂ, Continuous κ → tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k →
      (∀ d, ‖planeResponse e c₀ c f p₀ p ν M κ k d‖ ≤ A * k ^ 3 * ∫ s, ‖κ s‖) ∧
      ∀ d ∈ K, ∀ d' ∈ K, ‖planeResponse e c₀ c f p₀ p ν M κ k d -
        planeResponse e c₀ c f p₀ p ν M κ k d'‖ ≤ A * k ^ 4 * ‖d - d'‖ * ∫ s, ‖κ s‖ := by
  obtain ⟨I, hI, hstep⟩ := exists_step_bound hc hcc hf p₀ p hc₀c.isCompact
  obtain ⟨B₀, hB₀⟩ := hc₀c.isCompact.isBounded.exists_norm_le
  let B := |B₀|
  have hzB (z : Point) (hz : z ∈ tsupport c₀) : ‖z‖ ≤ B := (hB₀ z hz).trans (le_abs_self _)
  obtain ⟨L₁, hL₁, h1⟩ := exists_lipschitz_bound hν hK hKc
  obtain ⟨L₂, hL₂, h2⟩ := exists_lipschitz_bound hM
    ((isCompact_closedBall (0 : Point) B).prod hK) ((convex_closedBall (0 : Point) B).prod hKc)
  let J := ∫ z, ‖c₀ z‖
  have hJ : 0 ≤ J := integral_nonneg fun z => norm_nonneg _
  have hci : Integrable c₀ := hc₀.integrable_of_hasCompactSupport hc₀c
  let Q := (B + η) * L₁ + L₂
  have hB : 0 ≤ B := abs_nonneg _
  have hQ : 0 ≤ Q := by positivity
  refine ⟨J * (I * (1 + Q)), by positivity, fun κ hκ hκs k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hκc : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  let m := ∫ s, ‖κ s‖
  have hm : 0 ≤ m := integral_nonneg fun s => norm_nonneg _
  let g : Dir → Point → ℂ := gapResponse e c f p₀ p ν M κ k
  have hb (d : Dir) (z : Point) : ‖(c₀ z : ℂ) * g d z‖ ≤ ‖c₀ z‖ * (I * k ^ 3 * m) := by
    rw [norm_mul, Complex.norm_real]
    by_cases hz : z ∈ tsupport c₀
    · obtain ⟨i1, i2⟩ := hstep z hz k hk
      exact mul_le_mul_of_nonneg_left (gapResponse_bounds e hc hcc hf hκ hκs hk z i1 i2 d d).1
        (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hint (d : Dir) : Integrable fun z => (c₀ z : ℂ) * g d z :=
    (hci.norm.mul_const _).mono' ((Complex.continuous_ofReal.comp hc₀).measurable.mul
      (measurable_gapResponse e hc.continuous hf.continuous p₀ p hν hM
        (measurable_timeTest hκ hκc k) d)).aestronglyMeasurable (ae_of_all _ (hb d))
  constructor
  · intro d
    rw [planeResponse_eq]
    refine (norm_integral_le_of_norm_le (hci.norm.mul_const _) (ae_of_all _ (hb d))).trans ?_
    rw [integral_mul_const]
    change J * (I * k ^ 3 * m) ≤ J * (I * (1 + Q)) * k ^ 3 * m
    have h3 : J * (I * k ^ 3 * m) = J * (I * 1) * k ^ 3 * m := by ring
    rw [h3]
    gcongr
    linarith
  · intro d hd d' hd'
    rw [planeResponse_eq, planeResponse_eq, ← integral_sub (hint d) (hint d')]
    refine (norm_integral_le_of_norm_le (hci.norm.mul_const (I * k ^ 4 * (Q * ‖d - d'‖) * m))
      (ae_of_all _ fun z => ?_)).trans ?_
    · rw [← mul_sub, norm_mul, Complex.norm_real]
      by_cases hz : z ∈ tsupport c₀
      · obtain ⟨i1, i2⟩ := hstep z hz k hk
        refine mul_le_mul_of_nonneg_left ((gapResponse_bounds e hc hcc hf hκ hκs hk z i1 i2 d
          d').2.trans ?_) (norm_nonneg _)
        have h3 := h1 d' hd' d hd
        have hzb : z ∈ Metric.closedBall (0 : Point) B := mem_closedBall_zero_iff.mpr (hzB z hz)
        have h4 := h2 (z, d') ⟨hzb, hd'⟩ (z, d) ⟨hzb, hd⟩
        have h5 : ‖(z, d) - (z, d')‖ = ‖d - d'‖ := by
          rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
        rw [h5, Real.norm_eq_abs] at h4
        have h6 : (‖z‖ + η) * ‖ν d - ν d'‖ + |M (z, d) - M (z, d')| ≤ Q * ‖d - d'‖ := by
          calc _ ≤ (B + η) * (L₁ * ‖d - d'‖) + L₂ * ‖d - d'‖ := by
                have := hzB z hz
                gcongr
            _ = _ := by
                simp only [Q]
                ring
        gcongr
      · simp [image_eq_zero_of_notMem_tsupport hz]
    · rw [integral_mul_const]
      change J * (I * k ^ 4 * (Q * ‖d - d'‖) * m) ≤ J * (I * (1 + Q)) * k ^ 4 * ‖d - d'‖ * m
      have h3 : J * (I * k ^ 4 * (Q * ‖d - d'‖) * m) = J * (I * Q) * k ^ 4 * ‖d - d'‖ * m := by
        ring
      rw [h3]
      gcongr
      linarith

/-- The base integral of one plane wave is continuous in the direction. -/
theorem continuous_planeResponse (e : Point ≃ᵃⁱ[ℝ] Point) (hc₀ : Continuous c₀)
    (hc₀c : HasCompactSupport c₀) (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hf : ContDiff ℝ ∞ f) (p₀ p : Point) (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {κ : ℝ → ℂ}
    (hκ : Continuous κ) (hκc : HasCompactSupport κ) {k : ℝ} (hk : 1 ≤ k) :
    Continuous (planeResponse e c₀ c f p₀ p ν M κ k) := by
  obtain ⟨S, hS⟩ := hκc.isCompact.isBounded.exists_norm_le
  have hκs : tsupport κ ⊆ Icc (-|S|) |S| := fun s hs =>
    abs_le.mp ((hS s hs).trans (le_abs_self S))
  refine continuous_iff_continuousAt.mpr fun d => ?_
  obtain ⟨A, hA, h1⟩ := exists_response_bounds e hc₀ hc₀c hc hcc hf p₀ p hν hM
    (isCompact_closedBall d 1) (convex_closedBall d 1) (abs_nonneg S)
  have h2 := (h1 κ hκ hκs k hk).2
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h3 : Tendsto (fun d' => A * k ^ 4 * ‖d' - d‖ * ∫ s, ‖κ s‖) (𝓝 d) (𝓝 0) := by
    have h4 : Continuous fun d' : Dir => A * k ^ 4 * ‖d' - d‖ * ∫ s, ‖κ s‖ := by fun_prop
    simpa using h4.tendsto d
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
  filter_upwards [Metric.closedBall_mem_nhds d one_pos] with d' hd'
  exact h2 d' hd' d (Metric.mem_closedBall_self one_pos.le)

/-- **The base integral of one plane wave and the kernel of the short gap.** -/
theorem exists_response_kernel (e : Point ≃ᵃⁱ[ℝ] Point) (hc₀ : Continuous c₀)
    (hc₀c : HasCompactSupport c₀) (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hf : ContDiff ℝ ∞ f) (p₀ p : Point) {ρ : ℝ} (hρ : 0 < ρ)
    (hone : ∀ x ∈ tsupport c₀, ∀ r : Point, ‖r‖ < ρ → c (x + r) = 1) {C : Point → ℂ}
    (hC : Continuous C) (hCc : HasCompactSupport C) (hC1 : ∀ r : Point, ‖r‖ < ρ → C r = 1)
    (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) :
    ∃ η : ℝ, 0 < η ∧ ∀ b : Point → ℂ, ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball 0 (1 / 4) →
      ∀ R : ℝ, 0 < R → (∀ w, ‖w‖ < R → b w = 1) → (∀ w, ‖1 - b w‖ ≤ 1) → ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧
        ∀ κ : ℝ → ℂ, Continuous κ → tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k → ∀ d, ‖ν d‖ = 1 →
          ‖planeResponse e c₀ c f p₀ p ν M κ k d - ((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
            kernelResponse c₀ C f p₀ p b ν M κ k d‖ ≤ D / k ^ N * ∫ s, ‖κ s‖ := by
  obtain ⟨η, hη, h⟩ := exists_short_gap e hc hcc hf p₀ p hc₀c.isCompact hρ hone hC hCc hC1
  refine ⟨η, hη, fun b hb hbs R hR hb1 hb2 N => ?_⟩
  obtain ⟨D, hD, hgap⟩ := h b hb hbs R hR hb1 hb2 N
  have hbc : HasCompactSupport b := (isCompact_closedBall (0 : Point) (1 / 4)).of_isClosed_subset
    (isClosed_tsupport _) (hbs.trans Metric.ball_subset_closedBall)
  refine ⟨(∫ z, ‖c₀ z‖) * D, mul_nonneg (integral_nonneg fun z => norm_nonneg _) hD,
    fun κ hκ hκs k hk d hd => ?_⟩
  have hκc : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  have h1 : Continuous fun z => ∫ s, κ s * (wave k (dirPhase ν M z z d + s) *
      stepKernel C f p b s k ⟪z - p₀, p⟫ (ν d)) := by
    have h2 := (continuous_timeKernel hν hM hC hCc hf.continuous p₀ p hb.continuous hbc hκ hκc
      k).comp (by fun_prop : Continuous fun z : Point => (z, d))
    simpa only [Function.comp_def] using h2
  have h3 := norm_integral_aperture_le hc₀ hc₀c (measurable_gapResponse e hc.continuous
    hf.continuous p₀ p hν hM (measurable_timeTest hκ hκc k) d) h1
      (((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3) fun z hz => hgap κ hκ hκs (ν d) hd z hz (M (z, d)) k hk
  rw [planeResponse_eq]
  refine h3.trans_eq ?_
  ring

end HearingTetrahedra.Wave.PoleMoment
