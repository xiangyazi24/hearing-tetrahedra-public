import HearingTetrahedra.Wave.RowEvaluation.ImageBounds
import HearingTetrahedra.Wave.RowEvaluation.LocalNonstationary
import HearingTetrahedra.Wave.RowEvaluation.GapStep

/-!
# Superpositions of plane waves over directions

A front is a superposition of plane waves whose directions depend on a parameter in space. Near
a position and a parameter where the phase is not stationary the superposition decays faster
than every power of the frequency. If the aperture is constant near the start of the ray of one
parameter, the superposition over nearby parameters passes a gap.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The parameters of the directions. -/
abbrev Dir := Fin 3 → ℝ

/-- The phase at the position `y` of the plane wave with parameter `d` and direction `ν d`. The
term `M` depends on a second position `z`. -/
def dirPhase (ν : Dir → Point) (M : Point × Dir → ℝ) (y z : Point) (d : Dir) : ℝ :=
  ⟪ν d, y⟫ + M (z, d)

/-- The superposition of the plane waves with the density `q`. -/
def dirWave (ν : Dir → Point) (M : Point × Dir → ℝ) (q : Dir → ℂ) (k : ℝ) (z y : Point) : ℂ :=
  ∫ d, wave k (dirPhase ν M y z d) * q d

variable {ν : Dir → Point} {M : Point × Dir → ℝ}

/-- The phase is smooth in all variables. -/
theorem contDiff_dirPhase (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) :
    ContDiff ℝ ∞ fun p : (Point × Point) × Dir => dirPhase ν M p.1.1 p.1.2 p.2 := by
  unfold dirPhase
  exact ((hν.comp contDiff_snd).inner ℝ (contDiff_fst.comp contDiff_fst)).add
    (hM.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))

/-- The phase along continuous variables. -/
theorem continuous_dirPhase_comp (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {P : Type*}
    [TopologicalSpace P] {y z : P → Point} {d : P → Dir} (hy : Continuous y) (hz : Continuous z)
    (hd : Continuous d) : Continuous fun x => dirPhase ν M (y x) (z x) (d x) := by
  have h := (contDiff_dirPhase hν hM).continuous.comp ((hy.prodMk hz).prodMk hd)
  simpa only [Function.comp_def] using h

/-- The superposition is bounded by the integral of the density. -/
theorem norm_dirWave_le (ν : Dir → Point) (M : Point × Dir → ℝ) (q : Dir → ℂ) (k : ℝ)
    (z y : Point) : ‖dirWave ν M q k z y‖ ≤ ∫ d, ‖q d‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, norm_wave, one_mul]

/-- The superposition is continuous in the two positions. -/
theorem continuous_dirWave (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {q : Dir → ℂ}
    (hq : Continuous q) (hc : HasCompactSupport q) (k : ℝ) :
    Continuous fun p : Point × Point => dirWave ν M q k p.2 p.1 := by
  have he : (fun p : Point × Point => dirWave ν M q k p.2 p.1) =
      fun p => ∫ d in tsupport q, wave k (dirPhase ν M p.1 p.2 d) * q d := by
    funext p
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun d hd => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hd, mul_zero]
  rw [he]
  refine continuous_parametric_integral_of_continuous ?_ hc.isCompact
  exact ((contDiff_wave k).continuous.comp (contDiff_dirPhase hν hM).continuous).mul
    (hq.comp continuous_snd)

/-- The superposition is continuous in the first position. -/
theorem continuous_dirWave_left (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {q : Dir → ℂ}
    (hq : Continuous q) (hc : HasCompactSupport q) (k : ℝ) (z : Point) :
    Continuous fun y => dirWave ν M q k z y := by
  have h : Continuous fun y : Point => (y, z) := continuous_id.prodMk continuous_const
  have h1 := (continuous_dirWave hν hM hq hc k).comp h
  simpa only [Function.comp_def] using h1

/-- The superposition is continuous in the two positions, with the earlier position first. -/
theorem continuous_dirWave_pair (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {q : Dir → ℂ}
    (hq : Continuous q) (hc : HasCompactSupport q) (k : ℝ) :
    Continuous fun x : Point × Point => dirWave ν M q k x.1 x.2 := by
  have h : Continuous fun x : Point × Point => (x.2, x.1) := continuous_snd.prodMk continuous_fst
  have h1 := (continuous_dirWave hν hM hq hc k).comp h
  simpa only [Function.comp_def] using h1

/-- Near positions and a parameter where the phase is not stationary, superpositions over nearby
parameters decay rapidly, uniformly in the positions. -/
theorem exists_direction_decay (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {y₀ z₀ : Point}
    {d₀ : Dir} (h : fderiv ℝ (dirPhase ν M y₀ z₀) d₀ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ V : Set Dir, IsOpen V ∧ d₀ ∈ V ∧ ∀ q : Dir → ℂ, ContDiff ℝ ∞ q →
      HasCompactSupport q → tsupport q ⊆ V → ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y z : Point,
        ‖y - y₀‖ ≤ r → ‖z - z₀‖ ≤ r → ∀ k : ℝ, 1 ≤ k → ‖dirWave ν M q k z y‖ ≤ D / k ^ N := by
  obtain ⟨e, he⟩ : ∃ e, fderiv ℝ (dirPhase ν M y₀ z₀) d₀ e ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h (ContinuousLinearMap.ext hcon)
  let Ψ : (Point × Point) × Dir → ℝ := fun p => dirPhase ν M p.1.1 p.1.2 p.2
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_dirPhase hν hM
  let v : Point × Point → Dir := fun _ => e
  have hv : ContDiff ℝ ∞ v := contDiff_const
  have h0 : sliceDeriv v Ψ ((y₀, z₀), d₀) ≠ 0 := by
    rw [← fderiv_slice v hΨ (y₀, z₀) d₀]
    exact he
  have hop : IsOpen {p | sliceDeriv v Ψ p ≠ 0} :=
    isOpen_ne_fun (contDiff_sliceDeriv hv hΨ).continuous continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hop _ h0
  let β : ContDiffBump ((y₀, z₀) : Point × Point) :=
    ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨ε / 4, by positivity, Metric.ball d₀ ε, Metric.isOpen_ball,
    Metric.mem_ball_self hε, fun q hq hqc hqs N => ?_⟩
  let g : (Point × Point) × Dir → ℂ := fun p => (β p.1 : ℂ) * q p.2
  have hg : ContDiff ℝ ∞ g :=
    ((Complex.ofRealCLM.contDiff.comp β.contDiff).comp contDiff_fst).mul (hq.comp contDiff_snd)
  have hgs : tsupport g ⊆ Metric.closedBall (y₀, z₀) (ε / 2) ×ˢ tsupport q := by
    refine closure_minimal (fun p hp => ?_) (Metric.isClosed_closedBall.prod (isClosed_tsupport q))
    have h1 : β p.1 ≠ 0 := fun h => hp (by simp [g, h])
    have h2 : q p.2 ≠ 0 := fun h => hp (by simp [g, h])
    exact ⟨Metric.ball_subset_closedBall (β.support_eq ▸ mem_support.mpr h1),
      subset_tsupport q h2⟩
  have hgc : HasCompactSupport g :=
    ((isCompact_closedBall _ _).prod hqc.isCompact).of_isClosed_subset (isClosed_tsupport _) hgs
  obtain ⟨D, hD, hb⟩ := exists_uniform_decay volume hΨ hv N hg hgc fun p hp => by
    refine hball ?_
    obtain ⟨h1, h2⟩ := hgs hp
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ((Metric.mem_closedBall.mp h1).trans_lt (by linarith)) (hqs h2)
  refine ⟨D, hD, fun y z hy hz k hk => ?_⟩
  have h1 : β (y, z) = 1 := by
    refine β.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_le hy hz
  have h2 := hb (y, z) k (one_pos.trans_le hk)
  simp only [g, h1, Complex.ofReal_one, one_mul] at h2
  exact h2

/-- The operator of a gap applied to a cut-off superposition. -/
theorem gapOp_dirWave {F : GapModes} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ a x, ‖F.mode a x‖ ≤ B)
    {t : ℝ → ℂ} (htm : Measurable t) (ht : Integrable (fun a => t (F.frequency a)) F.measure)
    {c : Point → ℂ} (hc : Continuous c) (hcc : HasCompactSupport c) (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) {q : Dir → ℂ} (hq : Continuous q) (hqc : HasCompactSupport q)
    (k : ℝ) (z x : Point) :
    Integrable (fun d => gapOp F t (fun y => c y * wave k (⟪ν d, y⟫ + M (z, d))) x * q d) ∧
      gapOp F t (fun y => c y * dirWave ν M q k z y) x =
        ∫ d, gapOp F t (fun y => c y * wave k (⟪ν d, y⟫ + M (z, d))) x * q d := by
  let Φ : Dir × Point → ℂ := fun p => wave k (dirPhase ν M p.2 z p.1) * q p.1
  have h1 : Continuous fun p : Dir × Point => dirPhase ν M p.2 z p.1 :=
    (contDiff_dirPhase hν hM).continuous.comp (by fun_prop : Continuous
      fun p : Dir × Point => ((p.2, z), p.1))
  have hΦ : Continuous Φ :=
    ((contDiff_wave k).continuous.comp h1).mul (hq.comp continuous_fst)
  obtain ⟨h2, h3⟩ := gapOp_integral (μ := (volume : Measure Dir)) hB0 hB htm ht hc.measurable
    (hc.integrable_of_hasCompactSupport hcc) hΦ.measurable
      (hq.integrable_of_hasCompactSupport hqc).norm (fun d y => by simp [Φ, norm_wave]) x
  have h4 (d : Dir) : gapOp F t (fun y => c y * Φ (d, y)) x =
      gapOp F t (fun y => c y * wave k (⟪ν d, y⟫ + M (z, d))) x * q d := by
    rw [← gapOp_mul_const]
    simp only [Φ, dirPhase, mul_assoc]
  simp only [h4] at h2 h3
  exact ⟨h2, h3⟩

/-- Passage of a gap for parameters near one parameter, if the aperture is constant near the
start of its ray and zero near the starts that belong to the other images. -/
theorem exists_constant_step {W : WaveModel} (hW : W.ByImages) (e : Point ≃ᵃⁱ[ℝ] Point)
    {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hs : ∀ y, c y ≠ 0 → e y ∈ W.images.chamber) (a : ℝ) (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) {d₀ : Dir} (hunit : ∀ᶠ d in 𝓝 d₀, ‖ν d‖ = 1) (x₁ : Point)
    (g₀ : W.images.Element) {ε₀ : ℂ} (hε₀ : ε₀ = 0 ∨ ε₀ = 1)
    (h1 : ∀ᶠ y in 𝓝 (imageMotion W.images e g₀ x₁ - a • ν d₀), c y = ε₀)
    (h0 : ∀ g, g ≠ g₀ → ∀ᶠ y in 𝓝 (imageMotion W.images e g x₁ - a • ν d₀), c y = 0) :
    ∃ V : Set Dir, IsOpen V ∧ d₀ ∈ V ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ q : Dir → ℂ, ContDiff ℝ ∞ q →
      HasCompactSupport q → tsupport q ⊆ V → ∀ κ : ℝ → ℂ, ContDiff ℝ ∞ κ →
        tsupport κ ⊆ Metric.closedBall a δ → ∫ s, κ s = 1 → ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧
          ∀ x z : Point, ‖x - x₁‖ ≤ δ → e x ∈ W.images.chamber → ∀ k : ℝ, 1 ≤ k →
            ‖gapOp (W.modes e) (timeTest κ k) (fun y => c y * dirWave ν M q k z y) x -
              ε₀ * (imageSign W.images g₀ *
                dirWave ν M q k z (imageMotion W.images e g₀ x))‖ ≤ D / k ^ N := by
  obtain ⟨δ, hδ, hstep⟩ := exists_gap_step hW e hc hcc hs a (ν d₀) x₁ g₀ hε₀ h1 h0
  obtain ⟨B, hB0, hB⟩ := exists_mode_bound hW e
  have hnear : ∀ᶠ d in 𝓝 d₀, ‖ν d‖ = 1 ∧ ‖ν d - ν d₀‖ ≤ δ := by
    refine hunit.and ?_
    have h2 := hν.continuous.continuousAt.eventually (Metric.closedBall_mem_nhds (ν d₀) hδ)
    filter_upwards [h2] with d hd
    simpa [dist_eq_norm] using hd
  obtain ⟨V, hV, hVo, hdV⟩ := mem_nhds_iff.mp hnear
  refine ⟨V, hVo, hdV, δ, hδ, fun q hq hqc hqs κ hκ hκs hκ1 N => ?_⟩
  have hκc : HasCompactSupport κ :=
    (isCompact_closedBall a δ).of_isClosed_subset (isClosed_tsupport _) hκs
  obtain ⟨D, hD, hb⟩ := hstep κ hκ.continuous hκs hκ1 N
  obtain ⟨C, _, ht⟩ := exists_test_integral hW e hκ hκc
  have hqi : Integrable q := hq.continuous.integrable_of_hasCompactSupport hqc
  refine ⟨D * ∫ d, ‖q d‖, mul_nonneg hD (integral_nonneg fun d => norm_nonneg _),
    fun x z hx hxc k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  obtain ⟨h2, h3⟩ := gapOp_dirWave hB0 hB (measurable_timeTest hκ.continuous hκc k) (ht k hk).1
    hc.continuous hcc hν hM hq.continuous hqc k z x
  let y := imageMotion W.images e g₀ x
  have hwc : Continuous fun d => wave k (dirPhase ν M y z d) :=
    (contDiff_wave k).continuous.comp ((contDiff_dirPhase hν hM).continuous.comp
      (by fun_prop : Continuous fun d : Dir => ((y, z), d)))
  have h4 : ε₀ * (imageSign W.images g₀ * dirWave ν M q k z y) =
      ∫ d, ε₀ * (imageSign W.images g₀ * wave k (⟪ν d, y⟫ + M (z, d))) * q d := by
    unfold dirWave
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    simp only [dirPhase]
    ring
  have h5 : Integrable fun d =>
      ε₀ * (imageSign W.images g₀ * wave k (⟪ν d, y⟫ + M (z, d))) * q d :=
    ((continuous_const.mul (continuous_const.mul hwc)).mul
      hq.continuous).integrable_of_hasCompactSupport hqc.mul_left
  rw [h3, h4, ← integral_sub h2 h5]
  refine (norm_integral_le_of_norm_le (hqi.norm.const_mul (D / k ^ N))
    (ae_of_all _ fun d => ?_)).trans_eq ?_
  · rw [← sub_mul, norm_mul]
    by_cases hd : d ∈ tsupport q
    · obtain ⟨h6, h7⟩ := hV (hqs hd)
      exact mul_le_mul_of_nonneg_right (hb (ν d) h6 h7 x hx hxc (M (z, d)) k hk) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hd]
  · rw [integral_const_mul]
    ring

end HearingTetrahedra.Wave.RowEvaluation
