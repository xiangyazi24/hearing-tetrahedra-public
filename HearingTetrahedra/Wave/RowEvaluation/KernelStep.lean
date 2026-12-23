import HearingTetrahedra.Wave.RowEvaluation.DirectionWave

/-!
# Transport of a front through one gap

A superposition of plane waves over a compact set of directions, cut off by an aperture, passes
a gap treated by images as a whole. The aperture must be one near the start of the ray for every
direction that is stationary for the central positions. For the other directions the integral
over the directions decays by itself.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate Manifold
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {ν : Dir → Point} {M : Point × Dir → ℝ}

/-- The transport statement for densities supported in `V`, with laws of the delay supported
within `δ` of `a`, and positions within `r` of the central ones. -/
def PassesGap (W : WaveModel) (e : Point ≃ᵃⁱ[ℝ] Point) (c : Point → ℂ) (a : ℝ)
    (ν : Dir → Point) (M : Point × Dir → ℝ) (x₁ z₁ : Point) (g₀ : W.images.Element)
    (V : Set Dir) (r δ : ℝ) : Prop :=
  ∀ q : Dir → ℂ, ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ V → ∀ κ : ℝ → ℂ,
    ContDiff ℝ ∞ κ → tsupport κ ⊆ Metric.closedBall a δ → ∫ s, κ s = 1 → ∀ N : ℕ,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ x z : Point, ‖x - x₁‖ ≤ r → ‖z - z₁‖ ≤ r → e x ∈ W.images.chamber →
        ∀ k : ℝ, 1 ≤ k →
          ‖gapOp (W.modes e) (timeTest κ k) (fun y => c y * dirWave ν M q k z y) x -
            imageSign W.images g₀ * dirWave ν M q k z (imageMotion W.images e g₀ x)‖ ≤ D / k ^ N

/-- An aperture that passes nothing of a front with density supported in `V`. -/
def StopsGap (W : WaveModel) (e : Point ≃ᵃⁱ[ℝ] Point) (c : Point → ℂ) (a : ℝ)
    (ν : Dir → Point) (M : Point × Dir → ℝ) (x₁ z₁ : Point) (V : Set Dir) (δ : ℝ) : Prop :=
  ∀ q : Dir → ℂ, ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ V → ∀ κ : ℝ → ℂ,
    ContDiff ℝ ∞ κ → tsupport κ ⊆ Metric.closedBall a δ → ∫ s, κ s = 1 → ∀ N : ℕ,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ x z : Point, ‖x - x₁‖ ≤ δ → ‖z - z₁‖ ≤ δ → e x ∈ W.images.chamber →
        ∀ k : ℝ, 1 ≤ k → ‖gapOp (W.modes e) (timeTest κ k)
          (fun y => c y * dirWave ν M q k z y) x‖ ≤ D / k ^ N

/-- Fronts with density supported in `V` decay rapidly near the positions `w` and `z₁`. -/
def DecaysNear (ν : Dir → Point) (M : Point × Dir → ℝ) (w z₁ : Point) (V : Set Dir)
    (r : ℝ) : Prop :=
  ∀ q : Dir → ℂ, ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ V → ∀ N : ℕ,
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y z : Point, ‖y - w‖ ≤ r → ‖z - z₁‖ ≤ r → ∀ k : ℝ, 1 ≤ k →
      ‖dirWave ν M q k z y‖ ≤ D / k ^ N

/-- The derivative of the phase in the parameter is the same at all points of the ray. -/
theorem fderiv_dirPhase_ray (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {d₀ : Dir}
    (hunit : ∀ᶠ d in 𝓝 d₀, ‖ν d‖ = 1) (y z : Point) (a : ℝ) :
    fderiv ℝ (dirPhase ν M (y - a • ν d₀) z) d₀ = fderiv ℝ (dirPhase ν M y z) d₀ := by
  have hdν : DifferentiableAt ℝ ν d₀ := (hν.differentiable (by simp)) d₀
  have hd : DifferentiableAt ℝ (dirPhase ν M y z) d₀ :=
    (((contDiff_dirPhase hν hM).comp (contDiff_prodMk_right (y, z))).differentiable (by simp)) d₀
  have h1 : (fun d => ⟪ν d, ν d⟫) =ᶠ[𝓝 d₀] fun _ => (1 : ℝ) := by
    filter_upwards [hunit] with d hd
    rw [real_inner_self_eq_norm_sq, hd, one_pow]
  have h2 (u : Dir) : ⟪fderiv ℝ ν d₀ u, ν d₀⟫ = 0 := by
    have h3 := congrArg (fun L : Dir →L[ℝ] ℝ => L u) h1.fderiv_eq
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply] at h3
    rw [fderiv_inner_apply ℝ hdν hdν, real_inner_comm] at h3
    linarith
  have h4 : dirPhase ν M (y - a • ν d₀) z = fun d => dirPhase ν M y z d - a * ⟪ν d, ν d₀⟫ := by
    funext d
    rw [dirPhase, dirPhase, inner_sub_right, real_inner_smul_right]
    ring
  have h5 : DifferentiableAt ℝ (fun d => ⟪ν d, ν d₀⟫) d₀ :=
    hdν.inner ℝ (differentiableAt_const _)
  ext1 u
  rw [h4, fderiv_fun_sub hd (h5.const_mul a), fderiv_const_mul h5]
  simp only [sub_apply, smul_apply, smul_eq_mul]
  rw [fderiv_inner_apply ℝ hdν (differentiableAt_const _), h2]
  simp

/-- A smooth aperture with small support that is one near its centre. -/
theorem exists_aperture (x : Point) {R : ℝ} (hR : 0 < R) : ∃ c : Point → ℝ, ContDiff ℝ ∞ c ∧
    HasCompactSupport c ∧ tsupport c ⊆ Metric.ball x R ∧ c =ᶠ[𝓝 x] 1 := by
  let β : ContDiffBump x := ⟨R / 4, R / 2, by positivity, by linarith⟩
  refine ⟨β, β.contDiff, β.hasCompactSupport, ?_, β.eventuallyEq_one⟩
  rw [β.tsupport_eq]
  exact Metric.closedBall_subset_ball (by change R / 2 < R; linarith)

/-- The part of a front near a point where it decays rapidly. The operator of a gap loses only a
power of the frequency. -/
private theorem norm_near_le {F : GapModes} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ a x, ‖F.mode a x‖ ≤ B)
    {t : ℝ → ℂ} (ht : Integrable (fun a => t (F.frequency a)) F.measure) {C : ℝ}
    {k : ℝ} (hk : 0 < k) (htC : ∫ a, ‖t (F.frequency a)‖ ∂F.measure ≤ C * k ^ 6) {w : Point}
    {r : ℝ} {c u : Point → ℂ} (hci : Integrable c) (hcs : ∀ y ∉ Metric.closedBall w r, c y = 0)
    {D : ℝ} (hD : 0 ≤ D) (N : ℕ) (hu : ∀ y ∈ Metric.closedBall w r, ‖u y‖ ≤ D / k ^ (N + 6))
    (x : Point) : ‖gapOp F t (fun y => c y * u y) x‖ ≤
      C * (B * B * ∫ y, ‖c y‖) * D / k ^ N := by
  let u' : Point → ℂ := (Metric.closedBall w r).indicator u
  have h2 : (fun y => c y * u y) = fun y => c y * u' y := by
    funext y
    by_cases hy : y ∈ Metric.closedBall w r
    · simp only [u', indicator_of_mem hy]
    · rw [hcs y hy, zero_mul, zero_mul]
  have h3 (y : Point) : ‖u' y‖ ≤ D / k ^ (N + 6) := by
    by_cases hy : y ∈ Metric.closedBall w r
    · simp only [u', indicator_of_mem hy]
      exact hu y hy
    · simp only [u', indicator_of_notMem hy, norm_zero]
      positivity
  have hJ : 0 ≤ ∫ y, ‖c y‖ := integral_nonneg fun y => norm_nonneg _
  rw [h2]
  refine (norm_gapOp_le hB0 hB ht hci le_rfl (by positivity) h3 x).trans ?_
  calc _ ≤ C * k ^ 6 * (B * B * ∫ y, ‖c y‖) * (D / k ^ (N + 6)) := by gcongr
    _ = _ := by
        rw [pow_add]
        field_simp

/-- The operator of a gap for an aperture that is split in two. -/
private theorem gapOp_split {F : GapModes} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ a x, ‖F.mode a x‖ ≤ B)
    {t : ℝ → ℂ} (htm : Measurable t) (ht : Integrable (fun a => t (F.frequency a)) F.measure)
    {c β u : Point → ℂ} (hc : Continuous c) (hcc : HasCompactSupport c) (hβ : Continuous β)
    (hu : Continuous u) (x : Point) : gapOp F t (fun y => c y * u y) x =
      gapOp F t (fun y => β y * c y * u y) x + gapOp F t (fun y => (1 - β y) * c y * u y) x := by
  have h2 {f : Point → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
      Measurable (fun y => f y * u y) ∧ Integrable fun y => f y * u y :=
    ⟨(hf.mul hu).measurable, (hf.mul hu).integrable_of_hasCompactSupport hfc.mul_right⟩
  have h3 := h2 (f := fun y => β y * c y) (hβ.mul hc) hcc.mul_left
  have h4 := h2 (f := fun y => (1 - β y) * c y) ((continuous_const.sub hβ).mul hc) hcc.mul_left
  rw [← gapOp_add hB0 hB htm ht h3.1 h3.2 h4.1 h4.2]
  congr 1
  funext y
  ring

/-- A split front: the near part decays by itself, the other part is given. -/
private theorem norm_split_le {F : GapModes} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a x, ‖F.mode a x‖ ≤ B) {t : ℝ → ℂ} (htm : Measurable t)
    (ht : Integrable (fun a => t (F.frequency a)) F.measure) {C k : ℝ} (hk : 0 < k)
    (htC : ∫ a, ‖t (F.frequency a)‖ ∂F.measure ≤ C * k ^ 6) {w : Point} {r : ℝ}
    {c β u : Point → ℂ} (hc : Continuous c) (hcc : HasCompactSupport c) (hβ : Continuous β)
    (hβ0 : ∀ y ∉ Metric.closedBall w r, β y * c y = 0) (hu : Continuous u) {D D' : ℝ}
    (hD : 0 ≤ D) (N : ℕ) (hb : ∀ y ∈ Metric.closedBall w r, ‖u y‖ ≤ D / k ^ (N + 6)) {x : Point}
    (hb' : ‖gapOp F t (fun y => (1 - β y) * c y * u y) x‖ ≤ D' / k ^ N) :
    ‖gapOp F t (fun y => c y * u y) x‖ ≤
      (C * (B * B * ∫ y, ‖β y * c y‖) * D + D') / k ^ N := by
  rw [gapOp_split hB0 hB htm ht hc hcc hβ hu, add_div]
  exact (norm_add_le _ _).trans (add_le_add (norm_near_le hB0 hB ht hk htC
    ((hβ.mul hc).integrable_of_hasCompactSupport hcc.mul_left) hβ0 hD N hb x) hb')

/-- An aperture that vanishes near all starts of the rays passes nothing. -/
private theorem exists_split_step {W : WaveModel} (hW : W.ByImages)
    (e : Point ≃ᵃⁱ[ℝ] Point) {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hs : ∀ y, c y ≠ 0 → e y ∈ W.images.chamber) (a : ℝ) (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) {d₀ : Dir} (hunit : ∀ᶠ d in 𝓝 d₀, ‖ν d‖ = 1) (x₁ z₁ : Point)
    (g₀ : W.images.Element) {β : Point → ℂ} (hβ : ContDiff ℝ ∞ β)
    (h0 : ∀ g, g ≠ g₀ → ∀ᶠ y in 𝓝 (imageMotion W.images e g x₁ - a • ν d₀), c y = 0)
    (h1 : ∀ᶠ y in 𝓝 (imageMotion W.images e g₀ x₁ - a • ν d₀), β y = 1) :
    ∃ V : Set Dir, IsOpen V ∧ d₀ ∈ V ∧ ∃ δ : ℝ, 0 < δ ∧
      StopsGap W e (fun y => (1 - β y) * c y) a ν M x₁ z₁ V δ := by
  obtain ⟨V, hV, hd, δ, hδ, h⟩ := exists_constant_step (c := fun y => (1 - β y) * c y) hW e
    ((contDiff_const.sub hβ).mul hc) hcc.mul_left
    (fun y hy => hs y fun h => hy (by rw [h, mul_zero])) a hν hM hunit x₁ g₀ (Or.inl rfl)
      (h1.mono fun y hy => by simp [hy]) fun g hg => (h0 g hg).mono fun y hy => by
        rw [hy, mul_zero]
  refine ⟨V, hV, hd, δ, hδ, fun q hq hqc hqs κ hκ hκs hκ1 N => ?_⟩
  obtain ⟨D, hD, hb⟩ := h q hq hqc hqs κ hκ hκs hκ1 N
  refine ⟨D, hD, fun x z hx _ hxc k hk => ?_⟩
  have h2 := hb x z hx hxc k hk
  rwa [zero_mul, sub_zero] at h2

/-- An aperture passes nothing if the front decays where the aperture is split off. -/
private theorem StopsGap.of_split {W : WaveModel} (hW : W.ByImages) {e : Point ≃ᵃⁱ[ℝ] Point}
    {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c) {a : ℝ}
    (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {x₁ z₁ w : Point} {β : Point → ℂ}
    (hβ : ContDiff ℝ ∞ β) {r δ : ℝ} (hβ0 : ∀ y ∉ Metric.closedBall w r, β y * c y = 0)
    {V V' : Set Dir} (hdec : DecaysNear ν M w z₁ V r)
    (h : StopsGap W e (fun y => (1 - β y) * c y) a ν M x₁ z₁ V' δ) :
    StopsGap W e c a ν M x₁ z₁ (V ∩ V') (min δ r) := by
  intro q hq hqc hqs κ hκ hκs hκ1 N
  obtain ⟨B, hB0, hB⟩ := exists_mode_bound hW e
  have hκc : HasCompactSupport κ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hκs
  obtain ⟨C, hC, ht⟩ := exists_test_integral hW e hκ hκc
  obtain ⟨D₁, hD₁, hb₁⟩ := hdec q hq hqc (hqs.trans inter_subset_left) (N + 6)
  obtain ⟨D₃, hD₃, hb₃⟩ := h q hq hqc (hqs.trans inter_subset_right) κ hκ
    (hκs.trans (Metric.closedBall_subset_closedBall (min_le_left _ _))) hκ1 N
  have hJ : 0 ≤ ∫ y, ‖β y * c y‖ := integral_nonneg fun y => norm_nonneg _
  refine ⟨C * (B * B * ∫ y, ‖β y * c y‖) * D₁ + D₃,
    add_nonneg (mul_nonneg (mul_nonneg hC (mul_nonneg (mul_nonneg hB0 hB0) hJ)) hD₁) hD₃,
      fun x z hx hz hxc k hk => ?_⟩
  have hu : Continuous fun y => dirWave ν M q k z y :=
    continuous_dirWave_left hν hM hq.continuous hqc k z
  refine norm_split_le hB0 hB (measurable_timeTest hκ.continuous hκc k) (ht k hk).1
    (one_pos.trans_le hk) (ht k hk).2 hc.continuous hcc hβ.continuous hβ0 hu hD₁ N
      (fun y hy => hb₁ y z ?_ (hz.trans (min_le_right _ _)) k hk)
        (hb₃ x z (hx.trans (min_le_left _ _)) (hz.trans (min_le_left _ _)) hxc k hk)
  rw [← dist_eq_norm]
  exact hy

/-- Transport near a parameter that is not stationary: both sides decay rapidly. -/
private theorem exists_nonstationary_step {W : WaveModel} (hW : W.ByImages)
    (e : Point ≃ᵃⁱ[ℝ] Point) {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hs : ∀ y, c y ≠ 0 → e y ∈ W.images.chamber) (a : ℝ) (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) {d₀ : Dir} (hunit : ∀ᶠ d in 𝓝 d₀, ‖ν d‖ = 1) (x₁ z₁ : Point)
    (g₀ : W.images.Element)
    (h0 : ∀ g, g ≠ g₀ → ∀ᶠ y in 𝓝 (imageMotion W.images e g x₁ - a • ν d₀), c y = 0)
    {r₁ : ℝ} (hr₁ : 0 < r₁) {V₁ : Set Dir} (hV₁ : IsOpen V₁) (hd₁ : d₀ ∈ V₁)
    (hdec : DecaysNear ν M (imageMotion W.images e g₀ x₁ - a • ν d₀) z₁ V₁ r₁) :
    ∃ V : Set Dir, IsOpen V ∧ d₀ ∈ V ∧ ∃ δ : ℝ, 0 < δ ∧ StopsGap W e c a ν M x₁ z₁ V δ := by
  obtain ⟨β, hβ, _, hβs, hβ1⟩ := exists_aperture (imageMotion W.images e g₀ x₁ - a • ν d₀) hr₁
  have hβ' : ContDiff ℝ ∞ fun y => (β y : ℂ) := Complex.ofRealCLM.contDiff.comp hβ
  obtain ⟨V₃, hV₃, hd₃, δ, hδ, h⟩ := exists_split_step hW e hc hcc hs a hν hM hunit x₁ z₁ g₀ hβ'
    h0 (hβ1.mono fun y hy => by rw [hy, Pi.one_apply, Complex.ofReal_one])
  refine ⟨V₁ ∩ V₃, hV₁.inter hV₃, ⟨hd₁, hd₃⟩, min δ r₁, lt_min hδ hr₁,
    StopsGap.of_split hW hc hcc hν hM hβ' (fun y hy => ?_) hdec h⟩
  rw [image_eq_zero_of_notMem_tsupport fun h => hy (Metric.ball_subset_closedBall (hβs h)),
    Complex.ofReal_zero, zero_mul]

/-- Transport for densities supported near one parameter. -/
theorem exists_local_step {W : WaveModel} (hW : W.ByImages) (e : Point ≃ᵃⁱ[ℝ] Point)
    {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hs : ∀ y, c y ≠ 0 → e y ∈ W.images.chamber) (a : ℝ) (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) {d₀ : Dir} (hunit : ∀ᶠ d in 𝓝 d₀, ‖ν d‖ = 1) (x₁ z₁ : Point)
    (g₀ : W.images.Element)
    (h0 : ∀ g, g ≠ g₀ → imageMotion W.images e g x₁ - a • ν d₀ ∉ tsupport c)
    (h1 : fderiv ℝ (dirPhase ν M (imageMotion W.images e g₀ x₁) z₁) d₀ = 0 →
      ∀ᶠ y in 𝓝 (imageMotion W.images e g₀ x₁ - a • ν d₀), c y = 1) :
    ∃ V : Set Dir, IsOpen V ∧ d₀ ∈ V ∧ ∃ δ : ℝ, 0 < δ ∧
      PassesGap W e c a ν M x₁ z₁ g₀ V δ δ := by
  have h0' (g : W.images.Element) (hg : g ≠ g₀) :
      ∀ᶠ y in 𝓝 (imageMotion W.images e g x₁ - a • ν d₀), c y = 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (h0 g hg)
  by_cases hcrit : fderiv ℝ (dirPhase ν M (imageMotion W.images e g₀ x₁) z₁) d₀ = 0
  · obtain ⟨V, hV, hd, δ, hδ, h⟩ := exists_constant_step hW e hc hcc hs a hν hM hunit x₁ g₀
      (Or.inr rfl) (h1 hcrit) h0'
    refine ⟨V, hV, hd, δ, hδ, fun q hq hqc hqs κ hκ hκs hκ1 N => ?_⟩
    obtain ⟨D, hD, hb⟩ := h q hq hqc hqs κ hκ hκs hκ1 N
    exact ⟨D, hD, fun x z hx _ hxc k hk => by simpa using hb x z hx hxc k hk⟩
  have hcrit' : fderiv ℝ (dirPhase ν M (imageMotion W.images e g₀ x₁ - a • ν d₀) z₁) d₀ ≠ 0 := by
    rw [fderiv_dirPhase_ray hν hM hunit]
    exact hcrit
  obtain ⟨r₁, hr₁, V₁, hV₁, hd₁, hdec₁⟩ := exists_direction_decay hν hM hcrit'
  obtain ⟨r₂, hr₂, V₂, hV₂, hd₂, hdec₂⟩ := exists_direction_decay hν hM hcrit
  obtain ⟨V₃, hV₃, hd₃, δ, hδ, h⟩ := exists_nonstationary_step hW e hc hcc hs a hν hM hunit
    x₁ z₁ g₀ h0' hr₁ hV₁ hd₁ hdec₁
  refine ⟨V₂ ∩ V₃, hV₂.inter hV₃, ⟨hd₂, hd₃⟩, min δ r₂, lt_min hδ hr₂,
    fun q hq hqc hqs κ hκ hκs hκ1 N => ?_⟩
  obtain ⟨D₂, hD₂, hb₂⟩ := hdec₂ q hq hqc (hqs.trans inter_subset_left) N
  obtain ⟨D₃, hD₃, hb₃⟩ := h q hq hqc (hqs.trans inter_subset_right) κ hκ
    (hκs.trans (Metric.closedBall_subset_closedBall (min_le_left _ _))) hκ1 N
  refine ⟨D₃ + D₂, by positivity, fun x z hx hz hxc k hk => ?_⟩
  have hG : ‖imageMotion W.images e g₀ x - imageMotion W.images e g₀ x₁‖ ≤ r₂ := by
    rw [← dist_eq_norm, (imageMotion W.images e g₀).dist_map, dist_eq_norm]
    exact hx.trans (min_le_right _ _)
  have h2 : ‖imageSign W.images g₀‖ = 1 := by
    unfold imageSign
    rcases Int.units_eq_one_or (W.images.sign g₀) with h | h <;> simp [h]
  rw [add_div]
  refine (norm_sub_le _ _).trans (add_le_add (hb₃ x z (hx.trans (min_le_left _ _))
    (hz.trans (min_le_left _ _)) hxc k hk) ?_)
  rw [norm_mul, h2, one_mul]
  exact hb₂ _ z hG (hz.trans (min_le_right _ _)) k hk

/-- Transport of a front through one gap, uniformly for positions near the central ones and for
delays near `a`. -/
theorem exists_kernel_step {W : WaveModel} (hW : W.ByImages) (e : Point ≃ᵃⁱ[ℝ] Point)
    {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hs : ∀ y, c y ≠ 0 → e y ∈ W.images.chamber) (a : ℝ) (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) {K : Set Dir} (hK : IsCompact K)
    (hunit : ∀ d₀ ∈ K, ∀ᶠ d in 𝓝 d₀, ‖ν d‖ = 1) (x₁ z₁ : Point) (g₀ : W.images.Element)
    (h0 : ∀ d ∈ K, ∀ g, g ≠ g₀ → imageMotion W.images e g x₁ - a • ν d ∉ tsupport c)
    (h1 : ∀ d ∈ K, fderiv ℝ (dirPhase ν M (imageMotion W.images e g₀ x₁) z₁) d = 0 →
      ∀ᶠ y in 𝓝 (imageMotion W.images e g₀ x₁ - a • ν d), c y = 1) :
    ∃ δ : ℝ, 0 < δ ∧ PassesGap W e c a ν M x₁ z₁ g₀ K δ δ := by
  have hloc (d : K) := exists_local_step hW e hc hcc hs a hν hM (hunit d d.2) x₁ z₁ g₀
    (h0 d d.2) (h1 d d.2)
  choose V hVo hdV δ hδ hpass using hloc
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover V hVo fun d hd => mem_iUnion.mpr ⟨⟨d, hd⟩, hdV _⟩
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ i : T, δ₀ ≤ δ i := by
    by_cases hne : Nonempty T
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i : T => δ i
      exact ⟨δ i, hδ i, hi⟩
    · exact ⟨1, one_pos, fun i => (hne ⟨i⟩).elim⟩
  refine ⟨δ₀, hδ₀, fun q hq hqc hqs κ hκ hκs hκ1 N => ?_⟩
  have hκc : HasCompactSupport κ :=
    (isCompact_closedBall a δ₀).of_isClosed_subset (isClosed_tsupport _) hκs
  have hcov : tsupport q ⊆ ⋃ i : T, V i := by
    intro d hd
    obtain ⟨i, hi, h2⟩ := mem_iUnion₂.mp (hT (hqs hd))
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, h2⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Dir)
    (isClosed_tsupport q) (fun i : T => V i) (fun i => hVo i) hcov
  let Q : T → Dir → ℂ := fun i d => q d * (f i d : ℂ)
  have hQ (i : T) : ContDiff ℝ ∞ (Q i) :=
    hq.mul (Complex.ofRealCLM.contDiff.comp (f i).contMDiff.contDiff)
  have hQc (i : T) : HasCompactSupport (Q i) := hqc.mul_right
  have hQs (i : T) : tsupport (Q i) ⊆ V i := by
    refine (tsupport_mul_subset_right.trans ?_).trans (hf i)
    exact closure_mono fun d hd h => hd (by simp [h])
  have hsum (d : Dir) : ∑ i, Q i d = q d := by
    simp only [Q, ← Finset.mul_sum]
    by_cases hd : d ∈ tsupport q
    · have h2 := f.sum_eq_one hd
      rw [finsum_eq_sum_of_fintype] at h2
      rw [← Complex.ofReal_sum, h2, Complex.ofReal_one, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hd, zero_mul]
  obtain ⟨B, hB0, hB⟩ := exists_mode_bound hW e
  obtain ⟨C, _, ht⟩ := exists_test_integral hW e hκ hκc
  choose D hD hb using fun i : T => hpass i (Q i) (hQ i) (hQc i) (hQs i) κ hκ
    (hκs.trans (Metric.closedBall_subset_closedBall (hle i))) hκ1 N
  refine ⟨∑ i, D i, Finset.sum_nonneg fun i _ => hD i, fun x z hx hz hxc k hk => ?_⟩
  let t := timeTest κ k
  have hgap {p : Dir → ℂ} (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p) :=
    gapOp_dirWave hB0 hB (measurable_timeTest hκ.continuous hκc k) (ht k hk).1
      hc.continuous hcc hν hM hp.continuous hpc k z x
  have h2 : gapOp (W.modes e) t (fun y => c y * dirWave ν M q k z y) x =
      ∑ i, gapOp (W.modes e) t (fun y => c y * dirWave ν M (Q i) k z y) x := by
    rw [(hgap hq hqc).2, Finset.sum_congr rfl fun i _ => (hgap (hQ i) (hQc i)).2,
      ← integral_finsetSum _ fun i _ => (hgap (hQ i) (hQc i)).1]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    beta_reduce
    rw [← Finset.mul_sum, hsum]
  let y := imageMotion W.images e g₀ x
  have h3 : dirWave ν M q k z y = ∑ i, dirWave ν M (Q i) k z y := by
    unfold dirWave
    have hw : Continuous fun d => wave k (dirPhase ν M y z d) :=
      (contDiff_wave k).continuous.comp ((contDiff_dirPhase hν hM).continuous.comp
        (by fun_prop : Continuous fun d : Dir => ((y, z), d)))
    have h4 := integral_finsetSum (μ := volume) (f := fun i d =>
      wave k (dirPhase ν M y z d) * Q i d) Finset.univ fun i _ => (hw.mul
        (hQ i).continuous).integrable_of_hasCompactSupport (hQc i).mul_left
    rw [← h4]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    beta_reduce
    rw [← Finset.mul_sum, hsum]
  change ‖gapOp (W.modes e) t (fun y => c y * dirWave ν M q k z y) x -
    imageSign W.images g₀ * dirWave ν M q k z y‖ ≤ _
  rw [h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    hb i x z (hx.trans (hle i)) (hz.trans (hle i)) hxc k hk)

end HearingTetrahedra.Wave.RowEvaluation
