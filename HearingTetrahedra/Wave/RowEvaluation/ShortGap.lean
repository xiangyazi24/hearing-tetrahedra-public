import HearingTetrahedra.Wave.RowEvaluation.SectionFlux
import HearingTetrahedra.Wave.RowEvaluation.GapStep

/-!
# The short free gap between the two marks at a section

The two marks at the base point are joined by a short free gap. The weight is the increase of a
step function between the marks. The operator of this gap, applied to a cut-off plane wave, is
given by an explicit kernel with a cutoff of the frequencies, up to every power of the
frequency, uniformly in the position, the direction and the time.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The short time kernel with the increase of the step function, at the longitudinal
position `t`. -/
def stepKernel (C : Point → ℂ) (f : ℝ → ℝ) (p : Point) (b : Point → ℂ) (s k t : ℝ)
    (ν : Point) : ℂ :=
  ∫ r, C r * ((f t - f (t + ⟪r, p⟫) : ℝ) : ℂ) * shortKernel b ν s k r

/-- The short time kernel is continuous in all variables. -/
theorem continuous_shortKernel_joint {b : Point → ℂ} (hb : Continuous b)
    (hbc : HasCompactSupport b) (k : ℝ) :
    Continuous fun x : (Point × ℝ) × Point => shortKernel b x.1.1 x.1.2 k x.2 := by
  have he : (fun x : (Point × ℝ) × Point => shortKernel b x.1.1 x.1.2 k x.2) = fun x =>
      ∫ w in tsupport b, wave k (⟪x.2, w⟫ + -(x.1.2 * ‖x.1.1 - w‖)) * b w := by
    funext x
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
  rw [he]
  refine continuous_parametric_integral_of_continuous ?_ hbc.isCompact
  have h1 : Continuous fun z : ((Point × ℝ) × Point) × Point => ⟪z.1.2, z.2⟫ :=
    (continuous_snd.comp continuous_fst).inner continuous_snd
  exact ((contDiff_wave k).continuous.comp (h1.add (by fun_prop))).mul (hb.comp continuous_snd)

/-- The short time kernel along continuous variables. -/
theorem continuous_shortKernel_comp {P : Type*} [TopologicalSpace P] {b : Point → ℂ}
    (hb : Continuous b) (hbc : HasCompactSupport b) (k : ℝ) {ν r : P → Point} {s : P → ℝ}
    (hν : Continuous ν) (hs : Continuous s) (hr : Continuous r) :
    Continuous fun x => shortKernel b (ν x) (s x) k (r x) := by
  have h := (continuous_shortKernel_joint hb hbc k).comp ((hν.prodMk hs).prodMk hr)
  simpa only [Function.comp_def] using h

/-- The kernel with the step function is continuous in the direction, the time and the
position. -/
theorem continuous_stepKernel {C : Point → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C)
    {f : ℝ → ℝ} (hf : Continuous f) (p : Point) {b : Point → ℂ} (hb : Continuous b)
    (hbc : HasCompactSupport b) (k : ℝ) :
    Continuous fun x : (Point × ℝ) × ℝ => stepKernel C f p b x.1.2 k x.2 x.1.1 := by
  have he : (fun x : (Point × ℝ) × ℝ => stepKernel C f p b x.1.2 k x.2 x.1.1) = fun x =>
      ∫ r in tsupport C, C r * ((f x.2 - f (x.2 + ⟪r, p⟫) : ℝ) : ℂ) *
        shortKernel b x.1.1 x.1.2 k r := by
    funext x
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hr, zero_mul, zero_mul]
  rw [he]
  refine continuous_parametric_integral_of_continuous ?_ hCc.isCompact
  have h1 : Continuous fun z : ((Point × ℝ) × ℝ) × Point => ⟪z.2, p⟫ :=
    continuous_snd.inner continuous_const
  have h2 : Continuous fun z : ((Point × ℝ) × ℝ) × Point =>
      shortKernel b z.1.1.1 z.1.1.2 k z.2 :=
    continuous_shortKernel_comp hb hbc k (by fun_prop) (by fun_prop) (by fun_prop)
  exact ((hC.comp continuous_snd).mul (Complex.continuous_ofReal.comp ((hf.comp (by fun_prop)).sub
    (hf.comp ((by fun_prop : Continuous fun z : ((Point × ℝ) × ℝ) × Point => z.1.2).add
      h1))))).mul h2

/-- The kernel with the step function along continuous variables. -/
theorem continuous_stepKernel_comp {C : Point → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C)
    {f : ℝ → ℝ} (hf : Continuous f) (p : Point) {b : Point → ℂ} (hb : Continuous b)
    (hbc : HasCompactSupport b) (k : ℝ) {P : Type*} [TopologicalSpace P] {ν : P → Point}
    {s t : P → ℝ} (hν : Continuous ν) (hs : Continuous s) (ht : Continuous t) :
    Continuous fun x => stepKernel C f p b (s x) k (t x) (ν x) := by
  have h := (continuous_stepKernel hC hCc hf p hb hbc k).comp ((hν.prodMk hs).prodMk ht)
  simpa only [Function.comp_def] using h

/-- The operator of a free gap is an integral over the time. -/
theorem gapOp_free (e : Point ≃ᵃⁱ[ℝ] Point) {κ : ℝ → ℂ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) (k : ℝ) {f : Point → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : Point) :
    gapOp (WaveModel.free.modes e) (timeTest κ k) f x =
      ∫ s, κ s * (wave k s * freeWave s f x) := by
  rw [gapOp_images (M := .free) trivial e hκ hκc k hf hc (fun _ _ => mem_univ _) (mem_univ _)]
  have h1 (g : WaveModel.free.images.Element) :
      imageSign WaveModel.free.images g * ∫ s, κ s * (wave k s *
        freeWave s f (imageMotion WaveModel.free.images e g x)) =
          ∫ s, κ s * (wave k s * freeWave s f x) := by
    have h2 : imageMotion WaveModel.free.images e g x = x := e.symm_apply_apply x
    have h3 : imageSign WaveModel.free.images g = 1 := by
      change (((1 : ℤˣ) : ℤ) : ℂ) = 1
      simp
    rw [h2, h3, one_mul]
  have h4 : Fintype.card WaveModel.free.images.Element = 1 := Fintype.card_unit
  rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ, h4, one_smul]

/-- The operator of the short gap on a cut-off plane wave with the step weight. -/
theorem exists_short_gap (e : Point ≃ᵃⁱ[ℝ] Point) {c : Point → ℂ} (hc : ContDiff ℝ ∞ c)
    (hcc : HasCompactSupport c) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p₀ p : Point) {K : Set Point}
    (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) (hone : ∀ x ∈ K, ∀ r : Point, ‖r‖ < ρ → c (x + r) = 1)
    {C : Point → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C)
    (hC1 : ∀ r : Point, ‖r‖ < ρ → C r = 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ b : Point → ℂ, ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball 0 (1 / 4) →
      ∀ R : ℝ, 0 < R → (∀ w, ‖w‖ < R → b w = 1) → (∀ w, ‖1 - b w‖ ≤ 1) → ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧
        ∀ κ : ℝ → ℂ, Continuous κ → tsupport κ ⊆ Icc (-η) η → ∀ ν : Point, ‖ν‖ = 1 → ∀ x ∈ K,
          ∀ θ k : ℝ, 1 ≤ k → ‖gapOp (WaveModel.free.modes e) (timeTest κ k) (fun y => c y *
            ((f ⟪x - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) * wave k (⟪ν, y⟫ + θ)) x -
              ((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3 * ∫ s, κ s * (wave k (⟪ν, x⟫ + θ + s) *
                stepKernel C f p b s k ⟪x - p₀, p⟫ ν)‖ ≤ D / k ^ N * ∫ s, ‖κ s‖ := by
  let h : ℝ → ℝ := fun t => f (t - ⟪p₀, p⟫)
  have hh : ContDiff ℝ ∞ h := hf.comp (contDiff_id.sub contDiff_const)
  have hhx (x : Point) : h ⟪x, p⟫ = f ⟪x - p₀, p⟫ := by simp only [h, inner_sub_left]
  obtain ⟨η, hη, hcut⟩ := exists_cut_kernel hc hcc hh p hK hρ hone hC hCc hC1
  refine ⟨η, hη, fun b hb hbs R hR hb1 hb2 N => ?_⟩
  obtain ⟨D, hD⟩ := hcut b hb hbs R hR hb1 hb2 N
  have hbc : HasCompactSupport b := (isCompact_closedBall (0 : Point) (1 / 4)).of_isClosed_subset
    (isClosed_tsupport _) (hbs.trans Metric.ball_subset_closedBall)
  refine ⟨|D|, abs_nonneg D, fun κ hκ hκs ν hν x hx θ k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hκc : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  let g : Point → ℂ := fun y => c y * ((h ⟪x, p⟫ - h ⟪y, p⟫ : ℝ) : ℂ) * wave k ⟪ν, y⟫
  have hg : ContDiff ℝ ∞ g := (hc.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub
    (hh.comp (contDiff_id.inner ℝ contDiff_const))))).mul
      ((contDiff_wave k).comp (contDiff_const.inner ℝ contDiff_id))
  have hgc : HasCompactSupport g := hcc.mul_right.mul_right
  have he : (fun y => c y * ((f ⟪x - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) * wave k (⟪ν, y⟫ + θ)) =
      fun y => g y * wave k θ := by
    funext y
    simp only [g, hhx, wave_add]
    ring
  let S : ℝ → ℂ := fun s => stepKernel C f p b s k ⟪x - p₀, p⟫ ν
  have hS : Continuous S := continuous_stepKernel_comp hC hCc hf.continuous p hb.continuous hbc k
    continuous_const continuous_id continuous_const
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  let A : ℝ → ℂ := fun s => κ s * (wave k s * (freeWave s g x * wave k θ))
  let A' : ℝ → ℂ := fun s => κ s * (wave k (⟪ν, x⟫ + θ + s) * S s)
  have hA : Integrable A := (hκ.mul (hw.mul ((continuous_freeWave_time hg hgc x).mul
    continuous_const))).integrable_of_hasCompactSupport hκc.mul_right
  have hA' : Integrable A' := (hκ.mul ((hw.comp (by fun_prop)).mul
    hS)).integrable_of_hasCompactSupport hκc.mul_right
  have h1 : gapOp (WaveModel.free.modes e) (timeTest κ k) (fun y => c y *
      ((f ⟪x - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) * wave k (⟪ν, y⟫ + θ)) x = ∫ s, A s := by
    rw [he, gapOp_free e hκ hκc k (hg.mul contDiff_const) hgc.mul_right]
    simp only [freeWave_mul_const, A]
  have h2 (s : ℝ) (hs : |s| ≤ η) :
      ‖wave k s * (freeWave s g x * wave k θ) - ((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
        (wave k (⟪ν, x⟫ + θ + s) * S s)‖ ≤ |D| / k ^ N := by
    have h3 := hD ν s x hν hs hx k hk
    have h4 : ∫ r, C r * ((h ⟪x, p⟫ - h (⟪x, p⟫ + ⟪r, p⟫) : ℝ) : ℂ) * shortKernel b ν s k r =
        S s := by
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      have h5 : ⟪x, p⟫ + ⟪r, p⟫ - ⟪p₀, p⟫ = ⟪x - p₀, p⟫ + ⟪r, p⟫ := by
        rw [inner_sub_left]
        ring
      simp only [h, h5, ← inner_sub_left]
    rw [h4, finrank_euclideanSpace_fin] at h3
    have h6 : wave k s = wave k ⟪ν, x⟫ * wave k (s - ⟪ν, x⟫) := by
      rw [← wave_add]
      congr 1
      ring
    have h7 : wave k s * (freeWave s g x * wave k θ) - ((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
        (wave k (⟪ν, x⟫ + θ + s) * S s) = wave k (⟪ν, x⟫ + θ) * (wave k (s - ⟪ν, x⟫) *
          freeWave s g x - ((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3 * (wave k s * S s)) := by
      rw [wave_add k (⟪ν, x⟫ + θ) s, wave_add k ⟪ν, x⟫ θ, mul_sub, h6]
      ring
    rw [h7, norm_mul, norm_wave, one_mul]
    exact h3.trans (div_le_div_of_nonneg_right (le_abs_self D) (by positivity))
  rw [h1, ← integral_const_mul, ← integral_sub hA (hA'.const_mul _)]
  refine (norm_integral_le_of_norm_le ((hκ.integrable_of_hasCompactSupport
    hκc).norm.const_mul (|D| / k ^ N)) (ae_of_all _ fun s => ?_)).trans_eq (integral_const_mul _ _)
  by_cases hs : s ∈ tsupport κ
  · have h8 : A s - ((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3 * A' s = κ s * (wave k s *
        (freeWave s g x * wave k θ) - ((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
          (wave k (⟪ν, x⟫ + θ + s) * S s)) := by
      simp only [A, A']
      ring
    rw [h8, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h2 s (abs_le.mpr (hκs hs))) (norm_nonneg _)
  · simp [A, A', image_eq_zero_of_notMem_tsupport hs]

end HearingTetrahedra.Wave.RowEvaluation
