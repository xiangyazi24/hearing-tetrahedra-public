import HearingTetrahedra.Wave.RowEvaluation.BaseSection
import HearingTetrahedra.Wave.RowEvaluation.DirectionWave
import HearingTetrahedra.Wave.RowEvaluation.PathSnoc
import HearingTetrahedra.Wave.ImageEvaluation.DirectedOrbit

/-!
# The integral over the marks at the base point

The last gap of a chain is short and free, and its two marks lie at the base point. If the front
that arrives there is a superposition of plane waves whose phase is affine in a chart of the
section, the integral over the marks equals the first moment of the law of the short time times
the integral over the closed directions, up to every power of the frequency.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The sum of the marks with the short gap between them. -/
def baseIntegral (e : Point ≃ᵃⁱ[ℝ] Point) (c₀ : Point → ℝ) (c : Point → ℂ) (f : ℝ → ℝ)
    (p₀ p : Point) (κ : ℝ → ℂ) (k : ℝ) (u : Point × Point → ℂ) : ℂ :=
  ∫ z, (c₀ z : ℂ) * gapOp (WaveModel.free.modes e) (timeTest κ k)
    (fun y => c y * (((f ⟪z - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) * u (z, y))) z

/-- The main term with the kernel of the short gap. -/
def baseKernelIntegral (c₀ : Point → ℝ) (C : Point → ℂ) (f : ℝ → ℝ) (p₀ p : Point) (b : Point → ℂ)
    (ν : Dir → Point) (M : Point × Dir → ℝ) (q : Dir → ℂ) (κ : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ z, (c₀ z : ℂ) * ∫ d, (∫ s, κ s * (wave k (dirPhase ν M z z d + s) *
    stepKernel C f p b s k ⟪z - p₀, p⟫ (ν d))) * q d

/-- The kernel of the short gap, integrated over the time, is continuous in the position and the
direction. -/
theorem continuous_timeKernel {ν : Dir → Point} {M : Point × Dir → ℝ} (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) {C : Point → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C)
    {f : ℝ → ℝ} (hf : Continuous f) (p₀ p : Point) {b : Point → ℂ} (hb : Continuous b)
    (hbc : HasCompactSupport b) {κ : ℝ → ℂ} (hκ : Continuous κ) (hκc : HasCompactSupport κ)
    (k : ℝ) : Continuous fun x : Point × Dir => ∫ s, κ s * (wave k (dirPhase ν M x.1 x.1 x.2 + s) *
      stepKernel C f p b s k ⟪x.1 - p₀, p⟫ (ν x.2)) := by
  have he : (fun x : Point × Dir => ∫ s, κ s * (wave k (dirPhase ν M x.1 x.1 x.2 + s) *
      stepKernel C f p b s k ⟪x.1 - p₀, p⟫ (ν x.2))) = fun x => ∫ s in tsupport κ,
        κ s * (wave k (dirPhase ν M x.1 x.1 x.2 + s) *
          stepKernel C f p b s k ⟪x.1 - p₀, p⟫ (ν x.2)) := by
    funext x
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
  rw [he]
  refine continuous_parametric_integral_of_continuous ?_ hκc.isCompact
  have h1 : Continuous fun x : (Point × Dir) × ℝ => dirPhase ν M x.1.1 x.1.1 x.1.2 :=
    continuous_dirPhase_comp hν hM (by fun_prop) (by fun_prop) (by fun_prop)
  have h2 : Continuous fun x : (Point × Dir) × ℝ =>
      stepKernel C f p b x.2 k ⟪x.1.1 - p₀, p⟫ (ν x.1.2) :=
    continuous_stepKernel_comp hC hCc hf p hb hbc k (hν.continuous.comp (by fun_prop))
      continuous_snd ((by fun_prop : Continuous fun x : (Point × Dir) × ℝ => x.1.1 - p₀).inner
        continuous_const)
  exact (hκ.comp continuous_snd).mul (((contDiff_wave k).continuous.comp
    (h1.add continuous_snd)).mul h2)

/-- The short gap at the base point, applied to a superposition of plane waves with the
increase of the function `f`. -/
def baseGap (e : Point ≃ᵃⁱ[ℝ] Point) (c : Point → ℂ) (f : ℝ → ℝ) (p₀ p : Point) (ν : Dir → Point)
    (M : Point × Dir → ℝ) (q : Dir → ℂ) (κ : ℝ → ℂ) (k : ℝ) (z : Point) : ℂ :=
  gapOp (WaveModel.free.modes e) (timeTest κ k)
    (fun y => c y * (((f ⟪z - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) * dirWave ν M q k z y)) z

/-- The main term of the short gap at the base point. -/
def baseTerm (C : Point → ℂ) (f : ℝ → ℝ) (p₀ p : Point) (b : Point → ℂ) (ν : Dir → Point)
    (M : Point × Dir → ℝ) (q : Dir → ℂ) (κ : ℝ → ℂ) (k : ℝ) (z : Point) : ℂ :=
  ∫ d, (∫ s, κ s * (wave k (dirPhase ν M z z d + s) *
    stepKernel C f p b s k ⟪z - p₀, p⟫ (ν d))) * q d

private theorem continuous_increase {f : ℝ → ℝ} (hf : Continuous f) (p₀ p : Point) :
    Continuous fun x : Point × Point => ((f ⟪x.1 - p₀, p⟫ - f ⟪x.2 - p₀, p⟫ : ℝ) : ℂ) := by
  have h1 : Continuous fun x : Point × Point => ⟪x.1 - p₀, p⟫ :=
    (continuous_fst.sub continuous_const).inner continuous_const
  have h2 : Continuous fun x : Point × Point => ⟪x.2 - p₀, p⟫ :=
    (continuous_snd.sub continuous_const).inner continuous_const
  exact Complex.continuous_ofReal.comp ((hf.comp h1).sub (hf.comp h2))

/-- The operator of a gap on a function that depends on the position is measurable. -/
theorem measurable_gapOp_diagonal (F : GapModes) {t : ℝ → ℂ} (ht : Measurable t)
    {X : Point → ℂ} (hX : Measurable X) {Φ : Point → Point → ℂ}
    (hΦ : Measurable fun x : Point × Point => Φ x.1 x.2) :
    Measurable fun z => gapOp F t (fun y => X y * Φ z y) z := by
  have h1 := measurable_gapOp_param F ht hX (P := Point) (Φ := fun x => Φ x.1 x.2) hΦ
  have h2 : Measurable fun z : Point => (z, z) := measurable_id.prodMk measurable_id
  simpa only [Function.comp_def] using h1.comp h2

/-- The increase of the step function times the superposition is measurable. -/
theorem measurable_increaseWave {f : ℝ → ℝ} (hf : Continuous f) (p₀ p : Point) {ν : Dir → Point}
    {M : Point × Dir → ℝ} (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {q : Dir → ℂ}
    (hq : Continuous q) (hqc : HasCompactSupport q) (k : ℝ) : Measurable fun x : Point × Point =>
      ((f ⟪x.1 - p₀, p⟫ - f ⟪x.2 - p₀, p⟫ : ℝ) : ℂ) * dirWave ν M q k x.1 x.2 :=
  (continuous_increase hf p₀ p).measurable.mul (continuous_dirWave_pair hν hM hq hqc k).measurable

/-- The short gap at the base point is measurable in the position. -/
theorem measurable_baseGap (e : Point ≃ᵃⁱ[ℝ] Point) {c : Point → ℂ} (hc : Continuous c)
    {f : ℝ → ℝ} (hf : Continuous f) (p₀ p : Point) {ν : Dir → Point} {M : Point × Dir → ℝ}
    (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {q : Dir → ℂ} (hq : Continuous q)
    (hqc : HasCompactSupport q) {κ : ℝ → ℂ} {k : ℝ} (htm : Measurable (timeTest κ k)) :
    Measurable (baseGap e c f p₀ p ν M q κ k) := by
  have h1 := measurable_gapOp_diagonal (WaveModel.free.modes e) htm hc.measurable
    (Φ := fun z y => ((f ⟪z - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) * dirWave ν M q k z y)
    (measurable_increaseWave hf p₀ p hν hM hq hqc k)
  unfold baseGap
  exact h1

/-- The main term is continuous in the position. -/
theorem continuous_baseTerm {ν : Dir → Point} {M : Point × Dir → ℝ} (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) {q : Dir → ℂ} (hq : Continuous q) (hqc : HasCompactSupport q)
    {C : Point → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C) {f : ℝ → ℝ}
    (hf : Continuous f) (p₀ p : Point) {b : Point → ℂ} (hb : Continuous b)
    (hbc : HasCompactSupport b) {κ : ℝ → ℂ} (hκ : Continuous κ) (hκc : HasCompactSupport κ)
    (k : ℝ) : Continuous (baseTerm C f p₀ p b ν M q κ k) := by
  have hT := continuous_timeKernel hν hM hC hCc hf p₀ p hb hbc hκ hκc k
  have h1 : baseTerm C f p₀ p b ν M q κ k = fun z => ∫ d in tsupport q,
      (∫ s, κ s * (wave k (dirPhase ν M z z d + s) *
        stepKernel C f p b s k ⟪z - p₀, p⟫ (ν d))) * q d := by
    funext z
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun d hd => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hd, mul_zero]
  rw [h1]
  exact continuous_parametric_integral_of_continuous (hT.mul (hq.comp continuous_snd))
    hqc.isCompact

/-- A pointwise estimate on the support of an aperture gives an estimate of the integrals. -/
theorem norm_integral_aperture_le {c₀ : Point → ℝ} (hc₀ : Continuous c₀)
    (hc₀c : HasCompactSupport c₀) {A A' : Point → ℂ} (hA : Measurable A) (hA' : Continuous A')
    (a : ℂ) {E : ℝ} (hpt : ∀ z ∈ tsupport c₀, ‖A z - a * A' z‖ ≤ E) :
    ‖(∫ z, (c₀ z : ℂ) * A z) - a * ∫ z, (c₀ z : ℂ) * A' z‖ ≤ (∫ z, ‖c₀ z‖) * E := by
  have hci : Integrable c₀ := hc₀.integrable_of_hasCompactSupport hc₀c
  let c₁ : Point → ℂ := fun z => (c₀ z : ℂ)
  have hc₁ : Continuous c₁ := Complex.continuous_ofReal.comp hc₀
  have hi' : Integrable fun z => a * (c₁ z * A' z) :=
    ((hc₁.mul hA').integrable_of_hasCompactSupport (HasCompactSupport.mul_right
      (hc₀c.comp_left (g := Complex.ofReal) rfl))).const_mul a
  have hle (z : Point) : ‖c₁ z * A z - a * (c₁ z * A' z)‖ ≤ ‖c₀ z‖ * E := by
    have h1 : c₁ z * A z - a * (c₁ z * A' z) = c₁ z * (A z - a * A' z) := by ring
    rw [h1, norm_mul, Complex.norm_real]
    by_cases hz : z ∈ tsupport c₀
    · exact mul_le_mul_of_nonneg_left (hpt z hz) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hdi : Integrable fun z => c₁ z * A z - a * (c₁ z * A' z) :=
    (hci.norm.mul_const _).mono' ((hc₁.measurable.mul hA).sub
      (measurable_const.mul (hc₁.mul hA').measurable)).aestronglyMeasurable (ae_of_all _ hle)
  have hi : Integrable fun z => c₁ z * A z :=
    (hdi.add hi').congr (ae_of_all _ fun z => sub_add_cancel _ _)
  rw [← integral_const_mul, ← integral_sub hi hi']
  exact (norm_integral_le_of_norm_le (hci.norm.mul_const E) (ae_of_all _ hle)).trans_eq
    (integral_mul_const _ _)

/-- An estimate for every direction gives an estimate for the superposition. -/
theorem norm_baseGap_sub_le (e : Point ≃ᵃⁱ[ℝ] Point) {c : Point → ℂ} (hc : Continuous c)
    (hcc : HasCompactSupport c) {f : ℝ → ℝ} (hf : Continuous f) (p₀ p : Point)
    {C : Point → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C)
    {ν : Dir → Point} {M : Point × Dir → ℝ} (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    {q : Dir → ℂ} (hq : Continuous q) (hqc : HasCompactSupport q) {b : Point → ℂ}
    (hb : Continuous b) (hbc : HasCompactSupport b) {κ : ℝ → ℂ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) {k : ℝ}
    (ht : Integrable (fun a => timeTest κ k ((WaveModel.free.modes e).frequency a))
      (WaveModel.free.modes e).measure) (z : Point) (a : ℂ) {E : ℝ}
    (hgap : ∀ d, q d ≠ 0 → ‖gapOp (WaveModel.free.modes e) (timeTest κ k) (fun y => c y *
      ((f ⟪z - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) * wave k (⟪ν d, y⟫ + M (z, d))) z -
        a * ∫ s, κ s * (wave k (⟪ν d, z⟫ + M (z, d) + s) *
          stepKernel C f p b s k ⟪z - p₀, p⟫ (ν d))‖ ≤ E) :
    ‖baseGap e c f p₀ p ν M q κ k z - a * baseTerm C f p₀ p b ν M q κ k z‖ ≤
      E * ∫ d, ‖q d‖ := by
  obtain ⟨B, hB0, hB⟩ := exists_mode_bound (W := .free) trivial e
  have hT := continuous_timeKernel hν hM hC hCc hf p₀ p hb hbc hκ hκc k
  have hTz : Continuous fun d => ∫ s, κ s * (wave k (dirPhase ν M z z d + s) *
      stepKernel C f p b s k ⟪z - p₀, p⟫ (ν d)) := by
    have h1 : Continuous fun d : Dir => (z, d) := continuous_const.prodMk continuous_id
    simpa only [Function.comp_def] using hT.comp h1
  let c' : Point → ℂ := fun y => c y * ((f ⟪z - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ)
  have hc' : Continuous c' := by
    have h1 : Continuous fun y : Point => (z, y) := continuous_const.prodMk continuous_id
    have h2 := (continuous_increase hf p₀ p).comp h1
    exact hc.mul (by simpa only [Function.comp_def] using h2)
  obtain ⟨h1, h2⟩ := gapOp_dirWave hB0 hB (measurable_timeTest hκ hκc k) ht hc' hcc.mul_right
    hν hM hq hqc k z z
  have h3 : baseGap e c f p₀ p ν M q κ k z = ∫ d, gapOp (WaveModel.free.modes e) (timeTest κ k)
      (fun y => c' y * wave k (⟪ν d, y⟫ + M (z, d))) z * q d := by
    rw [← h2]
    simp only [baseGap, c', mul_assoc]
  have h4 : Integrable fun d => a * ((∫ s, κ s * (wave k (dirPhase ν M z z d + s) *
      stepKernel C f p b s k ⟪z - p₀, p⟫ (ν d))) * q d) :=
    ((hTz.mul hq).integrable_of_hasCompactSupport hqc.mul_left).const_mul a
  rw [h3, baseTerm, ← integral_const_mul, ← integral_sub h1 h4]
  refine (norm_integral_le_of_norm_le ((hq.integrable_of_hasCompactSupport hqc).norm.const_mul E)
    (ae_of_all _ fun d => ?_)).trans_eq (integral_const_mul _ _)
  rw [← mul_assoc, ← sub_mul, norm_mul]
  by_cases hd : q d = 0
  · simp [hd]
  exact mul_le_mul_of_nonneg_right (hgap d hd) (norm_nonneg _)

/-- The marks at the base point, with the kernel of the short gap. -/
theorem exists_base_kernel (e : Point ≃ᵃⁱ[ℝ] Point) {c : Point → ℂ} (hc : ContDiff ℝ ∞ c)
    (hcc : HasCompactSupport c) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p₀ p : Point)
    {c₀ : Point → ℝ} (hc₀ : Continuous c₀) (hc₀c : HasCompactSupport c₀) {ρ : ℝ} (hρ : 0 < ρ)
    (hone : ∀ x ∈ tsupport c₀, ∀ r : Point, ‖r‖ < ρ → c (x + r) = 1) {C : Point → ℂ}
    (hC : Continuous C) (hCc : HasCompactSupport C) (hC1 : ∀ r : Point, ‖r‖ < ρ → C r = 1)
    {ν : Dir → Point} {M : Point × Dir → ℝ} (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    {q : Dir → ℂ} (hq : Continuous q) (hqc : HasCompactSupport q)
    (hν1 : ∀ d, q d ≠ 0 → ‖ν d‖ = 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ b : Point → ℂ, ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball 0 (1 / 4) →
      ∀ R : ℝ, 0 < R → (∀ w, ‖w‖ < R → b w = 1) → (∀ w, ‖1 - b w‖ ≤ 1) → ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧
        ∀ κ : ℝ → ℂ, Continuous κ → (∃ A, 0 ≤ A ∧ TestBound κ A) → tsupport κ ⊆ Icc (-η) η →
          ∀ k : ℝ, 1 ≤ k →
          ‖baseIntegral e c₀ c f p₀ p κ k (fun x => dirWave ν M q k x.1 x.2) -
            ((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3 * baseKernelIntegral c₀ C f p₀ p b ν M q κ k‖ ≤
              D / k ^ N * ∫ s, ‖κ s‖ := by
  obtain ⟨η, hη, h⟩ := exists_short_gap e hc hcc hf p₀ p hc₀c.isCompact hρ hone hC hCc hC1
  refine ⟨η, hη, fun b hb hbs R hR hb1 hb2 N => ?_⟩
  obtain ⟨D, hD, hgap⟩ := h b hb hbs R hR hb1 hb2 N
  have hbc : HasCompactSupport b := (isCompact_closedBall (0 : Point) (1 / 4)).of_isClosed_subset
    (isClosed_tsupport _) (hbs.trans Metric.ball_subset_closedBall)
  refine ⟨(∫ z, ‖c₀ z‖) * (D * ∫ d, ‖q d‖), mul_nonneg (integral_nonneg fun z => norm_nonneg _)
    (mul_nonneg hD (integral_nonneg fun d => norm_nonneg _)), fun κ hκ ⟨A₀, hA₀, hκA⟩ hκs k hk =>
      ?_⟩
  have hκc : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  obtain ⟨_, _, ht'⟩ := exists_test_constant
  have ht := (ht' (W := .free) trivial e hκ hκc hA₀ hκA k hk).1
  have h1 := norm_integral_aperture_le hc₀ hc₀c
    (measurable_baseGap e hc.continuous hf.continuous p₀ p hν hM hq hqc
      (measurable_timeTest hκ hκc k))
    (continuous_baseTerm hν hM hq hqc hC hCc hf.continuous p₀ p hb.continuous hbc hκ hκc k)
    (((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3) fun z hz =>
      norm_baseGap_sub_le e hc.continuous hcc hf.continuous p₀ p hC hCc hν hM hq hqc
        hb.continuous hbc hκ hκc ht z _ fun d hd =>
          hgap κ hκ hκs (ν d) (hν1 d hd) z hz (M (z, d)) k hk
  refine h1.trans_eq ?_
  ring

end HearingTetrahedra.Wave.RowEvaluation
