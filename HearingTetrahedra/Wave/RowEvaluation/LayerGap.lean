import HearingTetrahedra.Wave.RowEvaluation.LayerWave
import HearingTetrahedra.Wave.RowEvaluation.KernelStep

/-!
# Transport of a family of fronts through one gap

A family of superpositions of plane waves passes a gap treated by images, uniformly in the
parameter over a compact set. The aperture must be one near the start of the ray for every
direction that is stationary at a parameter of the set.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate Manifold
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ν : Dir → Point}
  {M : P × Dir → ℝ}

/-- The transport statement for a family of densities supported in `V`, with laws of the delay
supported within `δ` of `a`, positions within `δ` of the central one, and parameters within `δ`
of the set `S`. -/
def LayerGap (W : WaveModel) (e : Point ≃ᵃⁱ[ℝ] Point) (c : Point → ℂ) (a : ℝ)
    (ν : Dir → Point) (M : P × Dir → ℝ) (x₁ : Point) (g₀ : W.images.Element) (S : Set P)
    (V : Set Dir) (δ : ℝ) : Prop :=
  ∀ q : P × Dir → ℂ, ContDiff ℝ ∞ q → HasCompactSupport q → (∀ x ∈ tsupport q, x.2 ∈ V) →
    ∀ κ : ℝ → ℂ, ContDiff ℝ ∞ κ → tsupport κ ⊆ Metric.closedBall a δ → ∫ s, κ s = 1 → ∀ N : ℕ,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ (x : Point) (p : P), ‖x - x₁‖ ≤ δ → (∃ p₁ ∈ S, ‖p - p₁‖ ≤ δ) →
        e x ∈ W.images.chamber → ∀ k : ℝ, 1 ≤ k →
          ‖gapOp (W.modes e) (timeTest κ k) (fun y => c y * layerWave ν M q k p y) x -
            imageSign W.images g₀ * layerWave ν M q k p (imageMotion W.images e g₀ x)‖ ≤
              D / k ^ N

/-- Smaller tolerances and directions keep the transport. -/
theorem LayerGap.mono {W : WaveModel} {e : Point ≃ᵃⁱ[ℝ] Point} {c : Point → ℂ} {a : ℝ}
    {x₁ : Point} {g₀ : W.images.Element} {S : Set P} {V V' : Set Dir} {δ δ' : ℝ}
    (h : LayerGap W e c a ν M x₁ g₀ S V δ) (hV : V' ⊆ V) (hδ : δ' ≤ δ) :
    LayerGap W e c a ν M x₁ g₀ S V' δ' := by
  intro q hq hqc hqs κ hκ hκs hκ1 N
  obtain ⟨D, hD, hb⟩ := h q hq hqc (fun x hx => hV (hqs x hx)) κ hκ
    (hκs.trans (Metric.closedBall_subset_closedBall hδ)) hκ1 N
  exact ⟨D, hD, fun x p hx ⟨p₁, hp₁, hp⟩ => hb x p (hx.trans hδ) ⟨p₁, hp₁, hp.trans hδ⟩⟩

/-- The part of a wave near a point where it decays rapidly. The operator of a gap loses only a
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

/-- Transport near a parameter and a stationary direction. -/
private theorem exists_stationary_layer {W : WaveModel} (hW : W.ByImages)
    (e : Point ≃ᵃⁱ[ℝ] Point) {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hs : ∀ y, c y ≠ 0 → e y ∈ W.images.chamber) (a : ℝ) (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) {d₀ : Dir} (hunit : ∀ᶠ d in 𝓝 d₀, ‖ν d‖ = 1) (x₁ : Point) (S : Set P)
    (g₀ : W.images.Element)
    (h0 : ∀ g, g ≠ g₀ → ∀ᶠ y in 𝓝 (imageMotion W.images e g x₁ - a • ν d₀), c y = 0)
    (h1 : ∀ᶠ y in 𝓝 (imageMotion W.images e g₀ x₁ - a • ν d₀), c y = 1) :
    ∃ V : Set Dir, IsOpen V ∧ d₀ ∈ V ∧ ∃ δ : ℝ, 0 < δ ∧ LayerGap W e c a ν M x₁ g₀ S V δ := by
  obtain ⟨V, hV, hd, δ, hδ, h⟩ := exists_uniform_step hW e hc hcc hs a hν hunit x₁ g₀
    (Or.inr rfl) h1 h0
  refine ⟨V, hV, hd, δ, hδ, fun q hq hqc hqs κ hκ hκs hκ1 N => ?_⟩
  obtain ⟨D, hD, hb⟩ := h κ hκ hκs hκ1 N
  obtain ⟨hsl, C, hC, hint⟩ := slice_density hq hqc hqs
  refine ⟨D * C, by positivity, fun x p hx _ hxc k hk => ?_⟩
  have h2 := hb _ (contDiff_sliceShift hM p) _ (hsl p).1 (hsl p).2.1 (hsl p).2.2 x 0 hx hxc k hk
  rw [one_mul] at h2
  refine h2.trans ?_
  have := hint p
  have hk0 : 0 < k := one_pos.trans_le hk
  gcongr

/-- Transport near a parameter and a direction that is not stationary: both sides decay
rapidly. -/
private theorem exists_nonstationary_layer [FiniteDimensional ℝ P] {W : WaveModel}
    (hW : W.ByImages) (e : Point ≃ᵃⁱ[ℝ] Point) {c : Point → ℂ} (hc : ContDiff ℝ ∞ c)
    (hcc : HasCompactSupport c) (hs : ∀ y, c y ≠ 0 → e y ∈ W.images.chamber) (a : ℝ)
    (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {d₀ : Dir} (hunit : ∀ᶠ d in 𝓝 d₀, ‖ν d‖ = 1)
    (x₁ : Point) (p₁ : P) (g₀ : W.images.Element)
    (h0 : ∀ g, g ≠ g₀ → ∀ᶠ y in 𝓝 (imageMotion W.images e g x₁ - a • ν d₀), c y = 0)
    (hcrit : fderiv ℝ (dirPhase ν (sliceShift M p₁) (imageMotion W.images e g₀ x₁) 0) d₀ ≠ 0) :
    ∃ V : Set Dir, IsOpen V ∧ d₀ ∈ V ∧ ∃ δ : ℝ, 0 < δ ∧
      LayerGap W e c a ν M x₁ g₀ {p₁} V δ := by
  have hcrit' : fderiv ℝ (dirPhase ν (sliceShift M p₁)
      (imageMotion W.images e g₀ x₁ - a • ν d₀) 0) d₀ ≠ 0 := by
    rw [fderiv_dirPhase_ray hν (contDiff_sliceShift hM p₁) hunit]
    exact hcrit
  obtain ⟨r₁, hr₁, V₁, hV₁, hd₁, hdec₁⟩ := exists_layer_decay hν hM hcrit'
  obtain ⟨r₂, hr₂, V₂, hV₂, hd₂, hdec₂⟩ := exists_layer_decay hν hM hcrit
  obtain ⟨β, hβ, _, hβs, hβ1⟩ := exists_aperture (imageMotion W.images e g₀ x₁ - a • ν d₀) hr₁
  have hβ' : ContDiff ℝ ∞ fun y => (β y : ℂ) := Complex.ofRealCLM.contDiff.comp hβ
  have hc' : ContDiff ℝ ∞ fun y => (1 - (β y : ℂ)) * c y := (contDiff_const.sub hβ').mul hc
  obtain ⟨V₃, hV₃, hd₃, δ, hδ, h⟩ := exists_uniform_step (c := fun y => (1 - (β y : ℂ)) * c y) hW e
    hc' hcc.mul_left (fun y hy => hs y fun h => hy (by rw [h, mul_zero])) a hν hunit x₁ g₀
      (Or.inl rfl) (hβ1.mono fun y hy => by
        rw [hy, Pi.one_apply, Complex.ofReal_one, sub_self, zero_mul])
      fun g hg => (h0 g hg).mono fun y hy => by rw [hy, mul_zero]
  let δ' := min δ (min r₁ r₂)
  have hδ1 : δ' ≤ δ := min_le_left _ _
  have hδ2 : δ' ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ' ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨V₁ ∩ (V₂ ∩ V₃), hV₁.inter (hV₂.inter hV₃), ⟨hd₁, hd₂, hd₃⟩, δ',
    lt_min hδ (lt_min hr₁ hr₂), fun q hq hqc hqs κ hκ hκs hκ1 N => ?_⟩
  obtain ⟨B, hB0, hB⟩ := exists_mode_bound hW e
  have hκc : HasCompactSupport κ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hκs
  obtain ⟨C, hC, ht⟩ := exists_test_integral hW e hκ hκc
  obtain ⟨D₁, hD₁, hb₁⟩ := hdec₁ q hq hqc (fun x hx => (hqs x hx).1) (N + 6)
  obtain ⟨D₂, hD₂, hb₂⟩ := hdec₂ q hq hqc (fun x hx => (hqs x hx).2.1) N
  obtain ⟨D₃, hD₃, hb₃⟩ := h κ hκ (hκs.trans (Metric.closedBall_subset_closedBall hδ1)) hκ1 N
  obtain ⟨hsl, C', hC', hint⟩ := slice_density hq hqc fun x hx => (hqs x hx).2.2
  have hJ : 0 ≤ ∫ y, ‖(β y : ℂ) * c y‖ := integral_nonneg fun y => norm_nonneg _
  let E := C * (B * B * ∫ y, ‖(β y : ℂ) * c y‖) * D₁
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hC (mul_nonneg (mul_nonneg hB0 hB0) hJ)) hD₁
  refine ⟨E + D₃ * C' + D₂, by positivity, fun x p hx ⟨p', hp', hp⟩ hxc k hk => ?_⟩
  rw [mem_singleton_iff.mp hp'] at hp
  have hk0 : 0 < k := one_pos.trans_le hk
  have hu : Continuous (layerWave ν M q k p) := continuous_dirWave_left hν
    (contDiff_sliceShift hM p) (hsl p).1.continuous (hsl p).2.1 k 0
  have hfirst : ‖gapOp (W.modes e) (timeTest κ k)
      (fun y => (β y : ℂ) * c y * layerWave ν M q k p y) x‖ ≤ E / k ^ N := by
    refine norm_near_le hB0 hB (ht k hk).1 hk0 (ht k hk).2
      (w := imageMotion W.images e g₀ x₁ - a • ν d₀) (r := r₁)
      ((hβ'.continuous.mul hc.continuous).integrable_of_hasCompactSupport hcc.mul_left)
      (fun y hy => ?_) hD₁ N (fun y hy => ?_) x
    · rw [Pi.mul_apply,
        image_eq_zero_of_notMem_tsupport fun h => hy (Metric.ball_subset_closedBall (hβs h)),
        Complex.ofReal_zero, zero_mul]
    · refine hb₁ y p ?_ (hp.trans hδ2) k hk
      rw [← dist_eq_norm]
      exact hy
  have hsecond : ‖gapOp (W.modes e) (timeTest κ k)
      (fun y => (1 - (β y : ℂ)) * c y * layerWave ν M q k p y) x‖ ≤ D₃ * C' / k ^ N := by
    have h2 := hb₃ _ (contDiff_sliceShift hM p) _ (hsl p).1 (hsl p).2.1 (hsl p).2.2 x 0
      (hx.trans hδ1) hxc k hk
    rw [zero_mul, sub_zero] at h2
    refine h2.trans ?_
    have := hint p
    gcongr
  have hG : ‖imageMotion W.images e g₀ x - imageMotion W.images e g₀ x₁‖ ≤ r₂ := by
    rw [← dist_eq_norm, (imageMotion W.images e g₀).dist_map, dist_eq_norm]
    exact hx.trans hδ3
  have hsign : ‖imageSign W.images g₀‖ = 1 := by
    unfold imageSign
    rcases Int.units_eq_one_or (W.images.sign g₀) with h | h <;> simp [h]
  rw [gapOp_split hB0 hB (measurable_timeTest hκ.continuous hκc k) (ht k hk).1 hc.continuous hcc
    hβ'.continuous hu, add_div, add_div]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hfirst hsecond)) ?_)
  rw [norm_mul, hsign, one_mul]
  exact hb₂ _ p hG (hp.trans hδ3) k hk

/-- Transport for a finite cover of the directions. -/
private theorem LayerGap.of_cover {W : WaveModel} (hW : W.ByImages) {e : Point ≃ᵃⁱ[ℝ] Point}
    {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c) {a : ℝ}
    (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) {x₁ : Point} {g₀ : W.images.Element} {S : Set P}
    {K : Set Dir} {ι : Type*} [Fintype ι] {V : ι → Set Dir} (hVo : ∀ i, IsOpen (V i))
    (hK : K ⊆ ⋃ i, V i) {δ : ℝ} (h : ∀ i, LayerGap W e c a ν M x₁ g₀ S (V i) δ) :
    LayerGap W e c a ν M x₁ g₀ S K δ := by
  intro q hq hqc hqs κ hκ hκs hκ1 N
  have hκc : HasCompactSupport κ :=
    (isCompact_closedBall a δ).of_isClosed_subset (isClosed_tsupport _) hκs
  have hJ : IsCompact (Prod.snd '' tsupport q) := hqc.isCompact.image continuous_snd
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Dir) hJ.isClosed V hVo
    (by rintro _ ⟨x, hx, rfl⟩; exact hK (hqs x hx))
  let Q : ι → P × Dir → ℂ := fun i x => q x * (f i x.2 : ℂ)
  have hQ (i : ι) : ContDiff ℝ ∞ (Q i) :=
    hq.mul (Complex.ofRealCLM.contDiff.comp ((f i).contMDiff.contDiff.comp contDiff_snd))
  have hQc (i : ι) : HasCompactSupport (Q i) := hqc.mul_right
  have hQs (i : ι) : ∀ x ∈ tsupport (Q i), x.2 ∈ V i := by
    have h1 : tsupport (Q i) ⊆ Prod.snd ⁻¹' tsupport (f i) := by
      refine closure_minimal (fun x hx => subset_tsupport _ fun h => hx ?_)
        ((isClosed_tsupport _).preimage continuous_snd)
      change q x * _ = 0
      rw [h, Complex.ofReal_zero, mul_zero]
    exact fun x hx => hf i (h1 hx)
  have hsum (x : P × Dir) : ∑ i, Q i x = q x := by
    simp only [Q, ← Finset.mul_sum]
    by_cases hx : x ∈ tsupport q
    · have h2 := f.sum_eq_one (mem_image_of_mem Prod.snd hx)
      rw [finsum_eq_sum_of_fintype] at h2
      rw [← Complex.ofReal_sum, h2, Complex.ofReal_one, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  obtain ⟨B, hB0, hB⟩ := exists_mode_bound hW e
  obtain ⟨C, _, ht⟩ := exists_test_integral hW e hκ hκc
  choose D hD hb using fun i => h i (Q i) (hQ i) (hQc i) (hQs i) κ hκ hκs hκ1 N
  refine ⟨∑ i, D i, Finset.sum_nonneg fun i _ => hD i, fun x p hx hp hxc k hk => ?_⟩
  have hsl (i : ι) := (slice_density (hQ i) (hQc i) (hQs i)).1 p
  have hsq := (slice_density hq hqc hqs).1 p
  let t := timeTest κ k
  have hgap {u : Dir → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :=
    gapOp_dirWave hB0 hB (measurable_timeTest hκ.continuous hκc k) (ht k hk).1
      hc.continuous hcc hν (contDiff_sliceShift hM p) hu.continuous huc k 0 x
  have h2 : gapOp (W.modes e) t (fun y => c y * layerWave ν M q k p y) x =
      ∑ i, gapOp (W.modes e) t (fun y => c y * layerWave ν M (Q i) k p y) x := by
    simp only [layerWave]
    rw [(hgap hsq.1 hsq.2.1).2, Finset.sum_congr rfl fun i _ => (hgap (hsl i).1 (hsl i).2.1).2,
      ← integral_finsetSum _ fun i _ => (hgap (hsl i).1 (hsl i).2.1).1]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    beta_reduce
    rw [← Finset.mul_sum, hsum]
  let y := imageMotion W.images e g₀ x
  have h3 : layerWave ν M q k p y = ∑ i, layerWave ν M (Q i) k p y := by
    unfold layerWave dirWave
    have hw : Continuous fun d => wave k (dirPhase ν (sliceShift M p) y 0 d) :=
      (contDiff_wave k).continuous.comp ((contDiff_dirPhase hν
        (contDiff_sliceShift hM p)).continuous.comp
          (by fun_prop : Continuous fun d : Dir => ((y, (0 : Point)), d)))
    have h4 := integral_finsetSum (μ := volume) (f := fun i d =>
      wave k (dirPhase ν (sliceShift M p) y 0 d) * Q i (p, d)) Finset.univ fun i _ => (hw.mul
        (hsl i).1.continuous).integrable_of_hasCompactSupport (hsl i).2.1.mul_left
    rw [← h4]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    beta_reduce
    rw [← Finset.mul_sum, hsum]
  change ‖gapOp (W.modes e) t (fun y => c y * layerWave ν M q k p y) x -
    imageSign W.images g₀ * layerWave ν M q k p y‖ ≤ _
  rw [h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i x p hx hp hxc k hk)

/-- A positive lower bound of finitely many positive numbers. -/
private theorem exists_lower {ι : Type*} [Finite ι] {δ : ι → ℝ} (h : ∀ i, 0 < δ i) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ i, δ₀ ≤ δ i := by
  by_cases hne : Nonempty ι
  · obtain ⟨i, hi⟩ := Finite.exists_min δ
    exact ⟨δ i, h i, hi⟩
  · exact ⟨1, one_pos, fun i => (hne ⟨i⟩).elim⟩

/-- Transport of a family of fronts through one gap, uniformly for positions near the central one,
for delays near `a` and for parameters near a compact set. -/
theorem exists_layer_step [FiniteDimensional ℝ P] {W : WaveModel} (hW : W.ByImages)
    (e : Point ≃ᵃⁱ[ℝ] Point) {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hs : ∀ y, c y ≠ 0 → e y ∈ W.images.chamber) (a : ℝ) (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) {K : Set Dir} (hK : IsCompact K) {S : Set P} (hS : IsCompact S)
    (hunit : ∀ d₀ ∈ K, ∀ᶠ d in 𝓝 d₀, ‖ν d‖ = 1) (x₁ : Point) (g₀ : W.images.Element)
    (h0 : ∀ d ∈ K, ∀ g, g ≠ g₀ → imageMotion W.images e g x₁ - a • ν d ∉ tsupport c)
    (h1 : ∀ p ∈ S, ∀ d ∈ K,
      fderiv ℝ (dirPhase ν (sliceShift M p) (imageMotion W.images e g₀ x₁) 0) d = 0 →
        ∀ᶠ y in 𝓝 (imageMotion W.images e g₀ x₁ - a • ν d), c y = 1) :
    ∃ δ : ℝ, 0 < δ ∧ LayerGap W e c a ν M x₁ g₀ S K δ := by
  have hloc (p : P) (hp : p ∈ S) (d : K) : ∃ V : Set Dir, IsOpen V ∧ (d : Dir) ∈ V ∧
      ∃ δ : ℝ, 0 < δ ∧ LayerGap W e c a ν M x₁ g₀ {p} V δ := by
    have h0' (g : W.images.Element) (hg : g ≠ g₀) :
        ∀ᶠ y in 𝓝 (imageMotion W.images e g x₁ - a • ν d), c y = 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (h0 d d.2 g hg)
    by_cases hcrit :
        fderiv ℝ (dirPhase ν (sliceShift M p) (imageMotion W.images e g₀ x₁) 0) d = 0
    · exact exists_stationary_layer hW e hc hcc hs a hν hM (hunit d d.2) x₁ {p} g₀ h0'
        (h1 p hp d d.2 hcrit)
    · exact exists_nonstationary_layer hW e hc hcc hs a hν hM (hunit d d.2) x₁ p g₀ h0' hcrit
  have hpoint (p : S) : ∃ δ : ℝ, 0 < δ ∧ LayerGap W e c a ν M x₁ g₀ {(p : P)} K δ := by
    choose V hVo hdV δ hδ hpass using hloc p p.2
    obtain ⟨T, hT⟩ := hK.elim_finite_subcover V hVo fun d hd =>
      mem_iUnion.mpr ⟨⟨d, hd⟩, hdV _⟩
    obtain ⟨δ₀, hδ₀, hle⟩ := exists_lower fun i : T => hδ i
    refine ⟨δ₀, hδ₀, LayerGap.of_cover hW hc hcc hν hM (V := fun i : T => V i)
      (fun i => hVo i) (fun d hd => ?_) fun i => (hpass i).mono subset_rfl (hle i)⟩
    obtain ⟨i, hi, h2⟩ := mem_iUnion₂.mp (hT hd)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, h2⟩
  choose δ hδ hpass using hpoint
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover (fun p : S => Metric.ball (p : P) (δ p / 2))
    (fun p => Metric.isOpen_ball) fun p hp =>
      mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (half_pos (hδ _))⟩
  obtain ⟨δ₀, hδ₀, hle⟩ := exists_lower fun i : T => half_pos (hδ i)
  have hle' (i : T) : δ₀ ≤ δ i := (hle i).trans (half_le_self (hδ i).le)
  refine ⟨δ₀, hδ₀, fun q hq hqc hqs κ hκ hκs hκ1 N => ?_⟩
  choose D hD hb using fun i : T => hpass i q hq hqc hqs κ hκ
    (hκs.trans (Metric.closedBall_subset_closedBall (hle' i))) hκ1 N
  refine ⟨∑ i, D i, Finset.sum_nonneg fun i _ => hD i, fun x p hx ⟨p₁, hp₁, hp⟩ hxc k hk => ?_⟩
  obtain ⟨i, hi, h2⟩ := mem_iUnion₂.mp (hT hp₁)
  have hk0 : 0 < k := one_pos.trans_le hk
  have h3 : ‖p - i‖ ≤ δ i := by
    rw [Metric.mem_ball, dist_eq_norm] at h2
    calc _ = ‖(p - p₁) + (p₁ - i)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖p - p₁‖ + ‖p₁ - i‖ := norm_add_le _ _
      _ ≤ δ i / 2 + δ i / 2 := add_le_add (hp.trans (hle ⟨i, hi⟩)) h2.le
      _ = _ := add_halves _
  refine (hb ⟨i, hi⟩ x p (hx.trans (hle' ⟨i, hi⟩)) ⟨i, rfl, h3⟩ hxc k hk).trans ?_
  gcongr
  exact Finset.single_le_sum (f := D) (fun j _ => hD j) (Finset.mem_univ (⟨i, hi⟩ : T))

end HearingTetrahedra.Wave.RowEvaluation
