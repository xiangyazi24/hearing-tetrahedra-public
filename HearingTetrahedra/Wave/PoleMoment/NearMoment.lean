import HearingTetrahedra.Wave.PoleMoment.PoleSection
import HearingTetrahedra.Wave.PoleMoment.SliceResponse

/-!
# The marks at the base point and a density concentrated at the pole

The base integral of a front whose density has a simple pole is, near the pole, the principal
value over the closed directions. For every value of the coordinate across the pole the integral
over the transverse frequency is rapidly close to its value on the closed directions, and it is
Lipschitz in this coordinate with a constant of polynomial size. The two bounds give the
principal value.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

/-- The product of a function with support in a set and a function which is Lipschitz on this
set. -/
theorem norm_mul_sub_mul_le {E : Type*} [NormedAddCommGroup E] {H P : E → ℂ} {K : Set E}
    {B Λ B' Λ' : ℝ} (hΛ : 0 ≤ Λ) (hH0 : ∀ x ∉ K, H x = 0) (hH : ∀ x, ‖H x‖ ≤ B)
    (hHL : ∀ x y, ‖H x - H y‖ ≤ Λ * ‖x - y‖) (hP : ∀ x, ‖P x‖ ≤ B')
    (hΛ' : 0 ≤ Λ') (hPL : ∀ x ∈ K, ∀ y ∈ K, ‖P x - P y‖ ≤ Λ' * ‖x - y‖) (x y : E) :
    ‖H x * P x - H y * P y‖ ≤ (Λ * B' + B * Λ') * ‖x - y‖ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hH x)
  have h1 (z : E) : ‖(H x - H y) * P z‖ ≤ Λ * B' * ‖x - y‖ := by
    rw [norm_mul]
    calc _ ≤ Λ * ‖x - y‖ * B' := mul_le_mul (hHL x y) (hP z) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h0 : 0 ≤ B * Λ' * ‖x - y‖ := by positivity
  by_cases hx : x ∈ K
  · by_cases hy : y ∈ K
    · have h2 : H x * P x - H y * P y = (H x - H y) * P y + H x * (P x - P y) := by ring
      rw [h2]
      refine (norm_add_le _ _).trans ?_
      have h3 : ‖H x * (P x - P y)‖ ≤ B * Λ' * ‖x - y‖ := by
        rw [norm_mul, mul_assoc]
        exact mul_le_mul (hH x) (hPL x hx y hy) (norm_nonneg _) hB
      linarith [h1 y]
    · have h2 : H x * P x - H y * P y = (H x - H y) * P x := by rw [hH0 y hy]; ring
      rw [h2]
      linarith [h1 x]
  · have h2 : H x * P x - H y * P y = (H x - H y) * P y := by rw [hH0 x hx]; ring
    rw [h2]
    linarith [h1 y]

/-- A smooth function with compact support is bounded and Lipschitz. -/
theorem exists_smooth_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℂ}
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x, ‖H x‖ ≤ B) ∧ ∀ x y, ‖H x - H y‖ ≤ B * ‖x - y‖ := by
  obtain ⟨B, hB⟩ := hH.continuous.bounded_above_of_compact_support hHc
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hHc hH (by simp)
  refine ⟨max B C, C.2.trans (le_max_right _ _), fun x => (hB x).trans (le_max_left _ _),
    fun x y => (hC.norm_sub_le x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- The odd part of a Lipschitz function with bounded support, divided by the variable, is
integrable. -/
theorem integrable_odd_part {e : ℝ → ℂ} (he : Continuous e) {Λ ℓ : ℝ} (hΛ : 0 ≤ Λ)
    (hs : ∀ v, ℓ < |v| → e v = 0) (hL : ∀ v v', ‖e v - e v'‖ ≤ Λ * |v - v'|) :
    Integrable fun v : ℝ => (e v - e (-v)) / (2 * (v : ℂ)) := by
  have hm : Measurable fun v : ℝ => (e v - e (-v)) / (2 * (v : ℂ)) :=
    (he.sub (he.comp continuous_neg)).measurable.div
      (measurable_const.mul Complex.measurable_ofReal)
  refine Integrable.mono' (g := (Icc (-ℓ) ℓ).indicator fun _ => Λ)
    ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp)))
      hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  by_cases hv : |v| ≤ ℓ
  · rw [indicator_of_mem (show v ∈ Icc (-ℓ) ℓ from abs_le.mp hv), norm_div]
    have h4 : ‖(2 * (v : ℂ))‖ = 2 * |v| := by simp
    rw [h4]
    refine div_le_of_le_mul₀ (by positivity) hΛ ((hL v (-v)).trans_eq ?_)
    rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
  · have hv' := not_le.mp hv
    rw [hs v hv', hs (-v) (by rwa [abs_neg]), sub_self, zero_div, norm_zero]
    exact indicator_nonneg (fun _ _ => hΛ) v

/-- The principal value is linear. -/
theorem poleValue_sub_mul {e g : ℝ → ℂ} (c : ℂ)
    (he : Integrable fun v : ℝ => (e v - e (-v)) / (2 * (v : ℂ)))
    (hg : Integrable fun v : ℝ => (g v - g (-v)) / (2 * (v : ℂ))) :
    poleValue e - c * poleValue g = poleValue fun v => e v - c * g v := by
  simp only [poleValue]
  rw [← integral_const_mul, ← integral_sub he (hg.const_mul c)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  ring

variable {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point} {ν : Dir → Point}
  {M : Point × Dir → ℝ} {τ : ℝ} {a₀ : Dir} {ρ : ℝ} {χ : Plane × ℝ → Dir} {J : Plane × ℝ → ℂ}
  {Ψ ζ : Plane × ℝ → ℝ} {ε : ℝ}

/-- The density of the closed directions: the density of the chart, the numerator of the front and
the longitudinal component. -/
def closedNumer (o : OrthonormalBasis (Fin 3) ℝ Point) (ν : Dir → Point) (χ : Plane × ℝ → Dir)
    (J : Plane × ℝ → ℂ) (n : Dir → ℂ) (u : ℝ) : ℂ :=
  J (0, u) * n (χ (0, u)) * ((⟪ν (χ (0, u)), o 0⟫ : ℝ) : ℂ)

/-- The density of the closed directions is smooth with compact support. -/
theorem PoleSection.closedNumer_facts (h : PoleSection o p₀ ν M τ a₀ ρ χ J Ψ ζ ε) {n : Dir → ℂ}
    (hn : ContDiff ℝ ∞ n) (hs : tsupport n ⊆ Metric.closedBall a₀ ρ) :
    ContDiff ℝ ∞ (closedNumer o ν χ J n) ∧ HasCompactSupport (closedNumer o ν χ J n) := by
  have hj : ContDiff ℝ ∞ fun u : ℝ => ((0 : Plane), u) := contDiff_const.prodMk contDiff_id
  obtain ⟨C, hC, hz⟩ := h.exists_compact
  refine ⟨((h.jacobian.comp hj).mul (hn.comp (h.chart.comp hj))).mul
    (Complex.ofRealCLM.contDiff.comp ((h.dir.comp (h.chart.comp hj)).inner ℝ contDiff_const)),
      HasCompactSupport.intro (hC.image continuous_snd) fun u hu => ?_⟩
  rw [closedNumer, (hz n (fun d hd => image_eq_zero_of_notMem_tsupport fun h1 => hd (hs h1)) (0, u)
    fun h5 => hu ⟨_, h5, rfl⟩).1, zero_mul]

/-- The bounds of the base integral of one plane wave in the chart and in the directions. -/
theorem PoleSection.exists_chart_bounds (h : PoleSection o p₀ ν M τ a₀ ρ χ J Ψ ζ ε)
    (e : Point ≃ᵃⁱ[ℝ] Point) {c₀ : Point → ℝ} (hc₀ : Continuous c₀) (hc₀c : HasCompactSupport c₀)
    {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (p : Point) {η : ℝ} (hη : 0 ≤ η) {n : Dir → ℂ} (hn : ContDiff ℝ ∞ n)
    (hs : tsupport n ⊆ Metric.closedBall a₀ ρ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ κ : ℝ → ℂ, Continuous κ → tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k →
      (∀ d d', ‖n d * planeResponse e c₀ c f p₀ p ν M κ k d -
        n d' * planeResponse e c₀ c f p₀ p ν M κ k d'‖ ≤ A * k ^ 4 * (∫ s, ‖κ s‖) * ‖d - d'‖) ∧
      ∀ x x', ‖J x * (n (χ x) * planeResponse e c₀ c f p₀ p ν M κ k (χ x)) -
        J x' * (n (χ x') * planeResponse e c₀ c f p₀ p ν M κ k (χ x'))‖ ≤
          A * k ^ 4 * (∫ s, ‖κ s‖) * ‖x - x'‖ := by
  obtain ⟨C, hC, hz⟩ := h.exists_compact
  have hn0 : ∀ d ∉ Metric.closedBall a₀ ρ, n d = 0 := fun d hd =>
    image_eq_zero_of_notMem_tsupport fun h1 => hd (hs h1)
  obtain ⟨R₁, hR₁⟩ := hC.isBounded.exists_norm_le
  let K' : Set (Plane × ℝ) := Metric.closedBall 0 |R₁|
  have hCK : ∀ x ∈ C, x ∈ K' := fun x hx =>
    mem_closedBall_zero_iff.mpr ((hR₁ x hx).trans (le_abs_self _))
  have hK' : IsCompact K' := isCompact_closedBall _ _
  obtain ⟨R₂, hR₂⟩ := ((hK'.image h.chart.continuous).union
    (isCompact_closedBall a₀ ρ)).isBounded.exists_norm_le
  obtain ⟨A₀, hA₀, hresp⟩ := exists_response_bounds e hc₀ hc₀c hc hcc hf p₀ p h.dir h.shift
    (isCompact_closedBall (0 : Dir) R₂) (convex_closedBall (0 : Dir) R₂) hη
  obtain ⟨L₁, hL₁, h1⟩ := exists_lipschitz_bound h.chart hK' (convex_closedBall _ _)
  obtain ⟨B₁, hB₁, b1, b2⟩ := exists_smooth_bounds hn
    ((isCompact_closedBall a₀ ρ).of_isClosed_subset (isClosed_tsupport _) hs)
  let H : Plane × ℝ → ℂ := fun x => J x * n (χ x)
  obtain ⟨B₂, hB₂, b3, b4⟩ := exists_smooth_bounds (H := H) (h.jacobian.mul (hn.comp h.chart))
    (HasCompactSupport.intro hC fun x hx => (hz n hn0 x hx).1)
  refine ⟨B₁ * A₀ + B₁ * A₀ + (B₂ * A₀ + B₂ * (A₀ * L₁)), by positivity,
    fun κ hκ hκs k hk => ?_⟩
  obtain ⟨r1, r2⟩ := hresp κ hκ hκs k hk
  let m := ∫ s, ‖κ s‖
  have hm : 0 ≤ m := integral_nonneg fun s => norm_nonneg _
  have hk0 : 0 < k := one_pos.trans_le hk
  have hk3 : k ^ 3 ≤ k ^ 4 := pow_le_pow_right₀ hk (by norm_num)
  have r1' (d : Dir) : ‖planeResponse e c₀ c f p₀ p ν M κ k d‖ ≤ A₀ * k ^ 4 * m :=
    (r1 d).trans (by gcongr)
  constructor
  · intro d d'
    refine (norm_mul_sub_mul_le (K := Metric.closedBall a₀ ρ) (B := B₁) (Λ := B₁)
      (B' := A₀ * k ^ 4 * m) (Λ' := A₀ * k ^ 4 * m) hB₁ hn0 b1 b2 r1'
        (by positivity) (fun x hx y hy => ?_) d d').trans ?_
    · refine (r2 x (mem_closedBall_zero_iff.mpr (hR₂ x (Or.inr hx))) y
        (mem_closedBall_zero_iff.mpr (hR₂ y (Or.inr hy)))).trans_eq ?_
      ring
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h3 : 0 ≤ (B₂ * A₀ + B₂ * (A₀ * L₁)) * k ^ 4 * m := by positivity
      change _ ≤ (B₁ * A₀ + B₁ * A₀ + (B₂ * A₀ + B₂ * (A₀ * L₁))) * k ^ 4 * m
      linarith
  · intro x x'
    rw [← mul_assoc, ← mul_assoc]
    refine (norm_mul_sub_mul_le (H := H) (P := fun x => planeResponse e c₀ c f p₀ p ν M κ k (χ x))
      (K := K') (B := B₂) (Λ := B₂) (B' := A₀ * k ^ 4 * m) (Λ' := A₀ * k ^ 4 * m * L₁) hB₂
        (fun x hx => (hz n hn0 x fun h2 => hx (hCK x h2)).1) b3 b4
          (fun x => r1' _) (by positivity) (fun x hx y hy => ?_) x x').trans ?_
    · refine (r2 _ (mem_closedBall_zero_iff.mpr (hR₂ _ (Or.inl ⟨x, hx, rfl⟩))) _
        (mem_closedBall_zero_iff.mpr (hR₂ _ (Or.inl ⟨y, hy, rfl⟩)))).trans ?_
      have h3 := h1 y hy x hx
      calc _ ≤ A₀ * k ^ 4 * (L₁ * ‖x - y‖) * m := by gcongr
        _ = _ := by ring
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h3 : 0 ≤ (B₁ * A₀ + B₁ * A₀) * k ^ 4 * m := by positivity
      change _ ≤ (B₁ * A₀ + B₁ * A₀ + (B₂ * A₀ + B₂ * (A₀ * L₁))) * k ^ 4 * m
      linarith

/-- The principal value over the closed directions has a Lipschitz numerator, with a constant of
the size of the frequency. -/
theorem exists_wave_bounds {Ψ₀ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ₀) {Q : ℝ → ℂ} (hQ : ContDiff ℝ ∞ Q)
    (hQc : HasCompactSupport Q) : ∃ A : ℝ, 0 ≤ A ∧ ∀ k : ℝ, 1 ≤ k → ∀ v v',
      ‖wave k (Ψ₀ v) * Q v - wave k (Ψ₀ v') * Q v'‖ ≤ A * k * |v - v'| := by
  obtain ⟨R, hR⟩ := hQc.isCompact.isBounded.exists_norm_le
  obtain ⟨L, hL, h1⟩ := exists_lipschitz_bound hΨ (isCompact_closedBall (0 : ℝ) R)
    (convex_closedBall _ _)
  obtain ⟨B, hB, b1, b2⟩ := exists_smooth_bounds hQ hQc
  refine ⟨B + B * L, by positivity, fun k hk v v' => ?_⟩
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  rw [mul_comm (wave k (Ψ₀ v)), mul_comm (wave k (Ψ₀ v'))]
  refine (norm_mul_sub_mul_le (H := Q) (P := fun v => wave k (Ψ₀ v))
    (K := Metric.closedBall (0 : ℝ) R) (B := B) (Λ := B) (B' := 1) (Λ' := k * L) hB
      (fun x hx => image_eq_zero_of_notMem_tsupport fun h2 =>
        hx (mem_closedBall_zero_iff.mpr (hR x h2))) b1 b2 (fun x => (RowEvaluation.norm_wave _ _).le)
          (by positivity) (fun x hx y hy => ?_) v v').trans ?_
  · refine (norm_wave_sub_le hk0 _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 y hy x hx) hk0
  · rw [Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    nlinarith

/-- **The base integral near the pole.** The numerator `n` is supported where the coordinate
across the pole is small. -/
theorem PoleSection.exists_near_moment (h : PoleSection o p₀ ν M τ a₀ ρ χ J Ψ ζ ε)
    (e : Point ≃ᵃⁱ[ℝ] Point) {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    {σ : ℝ} {a : Plane → ℝ} {l : ℝ → ℝ} {C b : Point → ℝ} (hm : BaseMarks c p₀ σ a l C b)
    {r₁ : ℝ} (hr₁ : r₁ < σ / 32) {f : ℝ → ℝ} (hf : StepFunction r₁ f) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ ∀ n : Dir → ℂ, ContDiff ℝ ∞ n →
      tsupport n ⊆ Metric.closedBall a₀ ρ → ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ κ : ℝ → ℂ, Continuous κ →
        tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k →
          ((∀ d, n d ≠ 0 → |poleCoord τ d| ≤ δ) →
            ‖(∫ d, (n d * planeResponse e (frameAperture o p₀ a l) c f p₀ (o 0) ν M κ k d -
              n (poleReflection τ d) * planeResponse e (frameAperture o p₀ a l) c f p₀ (o 0) ν M κ k
                (poleReflection τ d)) / (2 * (poleCoord τ d : ℂ))) -
              ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * (∫ s : ℝ, (s : ℂ) * κ s) *
                poleValue (fun v => wave k (Ψ (0, v)) * closedNumer o ν χ J n v)‖ ≤
                  D / k ^ N * ∫ s, ‖κ s‖) ∧
          ‖(∫ p : ℝ × ℝ, n (polePlane τ p) * planeResponse e (frameAperture o p₀ a l) c f p₀ (o 0)
              ν M κ k (polePlane τ p)) - ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 *
                (∫ s : ℝ, (s : ℂ) * κ s) * (wave k (Ψ (0, 0)) * closedNumer o ν χ J n 0)‖ ≤
                  D / k ^ N * ∫ s, ‖κ s‖ := by
  obtain ⟨hc₀, hc₀c, _, _⟩ := hm.first o
  obtain ⟨δ, hδ, η, hη, hslice⟩ := exists_slice_response (o := o) (p₀ := p₀) e h.dir h.shift
    h.chart h.length h.slope h.length_zero h.slope_zero h.radius h.unit_near h.slope_closed hc hcc
    hm hr₁ hf
  refine ⟨δ, hδ, η, hη, fun n hn hns N => ?_⟩
  obtain ⟨K₀, hK₀, hz⟩ := h.exists_compact
  have hn0 : ∀ d ∉ Metric.closedBall a₀ ρ, n d = 0 := fun d hd =>
    image_eq_zero_of_notMem_tsupport fun h1 => hd (hns h1)
  let H : Plane × ℝ → ℂ := fun x => J x * n (χ x)
  have hH : ContDiff ℝ ∞ H := h.jacobian.mul (hn.comp h.chart)
  have hHc : HasCompactSupport H := HasCompactSupport.intro hK₀ fun x hx => (hz n hn0 x hx).1
  obtain ⟨D₀, hD₀, h0⟩ := hslice H hH hHc (fun x hx => by
    have h1 : χ x ∈ Metric.closedBall a₀ ρ := by
      by_contra h2
      exact hx (by simp [H, hn0 _ h2])
    exact ⟨h.unit _ h1, h.phase x h1⟩) (2 * N + 4)
  obtain ⟨A, hA, hbounds⟩ := h.exists_chart_bounds e hc₀.continuous hc₀c hc hcc hf.smooth (o 0)
    hη.le hn hns
  obtain ⟨hQ, hQc⟩ := h.closedNumer_facts hn hns
  have hj : ContDiff ℝ ∞ fun u : ℝ => ((0 : Plane), u) := contDiff_const.prodMk contDiff_id
  obtain ⟨A', hA', hwave⟩ := exists_wave_bounds (h.length.comp hj) hQ hQc
  let S : Set Plane := Prod.fst '' K₀
  have hS : IsCompact S := hK₀.image continuous_fst
  let Λ₀ : ℝ := A * volume.real S + (2 * Real.pi) ^ 2 * η * A'
  have hΛ₀ : 0 ≤ Λ₀ := by positivity
  refine ⟨2 * Λ₀ * δ + 2 * D₀, by positivity, fun κ hκ hκs k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hκc : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  let m := ∫ s, ‖κ s‖
  have hm0 : 0 ≤ m := integral_nonneg fun s => norm_nonneg _
  let P : Dir → ℂ := planeResponse e (frameAperture o p₀ a l) c f p₀ (o 0) ν M κ k
  have hP : Continuous P := continuous_planeResponse e hc₀.continuous hc₀c hc hcc hf.smooth p₀
    (o 0) h.dir h.shift hκ hκc hk
  have hnP : Continuous fun d => n d * P d := hn.continuous.mul hP
  have hnP0 : ∀ d ∉ Metric.closedBall a₀ ρ, n d * P d = 0 := fun d hd => by
    rw [hn0 d hd, zero_mul]
  let c₂ : ℂ := ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * ∫ s : ℝ, (s : ℂ) * κ s
  let E₁ : ℝ → ℂ := fun v => ∫ w, J (w, v) * (n (χ (w, v)) * P (χ (w, v)))
  let E₂ : ℝ → ℂ := fun v => wave k (Ψ (0, v)) * closedNumer o ν χ J n v
  have hclose (v : ℝ) (hv : |v| ≤ δ) : ‖E₁ v - c₂ * E₂ v‖ ≤ D₀ / k ^ (2 * N + 4) * m := by
    have h1 := h0 κ hκ hκs k hk v hv
    have h2 : E₁ v = ∫ w, H (w, v) * P (χ (w, v)) := by
      simp only [E₁, H, mul_assoc]
    have h3 : c₂ * E₂ v = ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * ((∫ s : ℝ, (s : ℂ) * κ s) *
        (wave k (Ψ (0, v)) * (H (0, v) * ((⟪ν (χ (0, v)), o 0⟫ : ℝ) : ℂ)))) := by
      simp only [c₂, E₂, H, closedNumer]
      ring
    rw [h2, h3]
    exact h1
  have hpow : D₀ / k ^ (2 * N + 4) ≤ D₀ / k ^ N :=
    div_le_div_of_nonneg_left hD₀ (by positivity) (pow_le_pow_right₀ hk (by omega))
  constructor
  swap
  · have h1 := h.integral_plane hnP hnP0
    rw [h1]
    refine (hclose 0 (by simpa using hδ.le)).trans ?_
    refine mul_le_mul_of_nonneg_right (hpow.trans ?_) hm0
    gcongr
    have : 0 ≤ 2 * Λ₀ * δ := by positivity
    linarith
  intro hnear
  obtain ⟨b1, b2⟩ := hbounds κ hκ hκs k hk
  rw [h.principal_value hnP hnP0 (by positivity) b1 (by positivity) b2]
  -- the two numerators
  let T : Plane × ℝ → ℂ := fun x => J x * (n (χ x) * P (χ x))
  have hT : Continuous T := h.jacobian.continuous.mul (hnP.comp h.chart.continuous)
  have hTz (w : Plane) (hw : w ∉ S) (v : ℝ) : T (w, v) = 0 :=
    (hz _ hnP0 (w, v) fun h5 => hw ⟨_, h5, rfl⟩).1
  have hE₁S (v : ℝ) : E₁ v = ∫ w in S, T (w, v) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => hTz w hw v).symm
  have hE₁ : Continuous E₁ := by
    rw [show E₁ = fun v => ∫ w in S, T (w, v) from funext hE₁S]
    exact continuous_parametric_integral_of_continuous (f := fun (v : ℝ) (w : Plane) => T (w, v))
      (hT.comp continuous_swap) hS
  have hE₂ : Continuous E₂ := ((contDiff_wave k).continuous.comp
    (h.length.continuous.comp hj.continuous)).mul hQ.continuous
  have hL₁ (v v' : ℝ) : ‖E₁ v - E₁ v'‖ ≤ A * k ^ 4 * m * volume.real S * |v - v'| := by
    have hi (v : ℝ) : IntegrableOn (fun w => T (w, v)) S :=
      (hT.comp (by fun_prop : Continuous fun w : Plane => (w, v))).continuousOn.integrableOn_compact
        hS
    rw [hE₁S, hE₁S, ← integral_sub (hi v) (hi v')]
    refine (norm_setIntegral_le_of_norm_le_const (C := A * k ^ 4 * m * |v - v'|)
      hS.measure_lt_top fun w _ => ?_).trans_eq (by ring)
    refine (b2 (w, v) (w, v')).trans_eq ?_
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      Real.norm_eq_abs]
  have hc₂ : ‖c₂‖ ≤ (2 * Real.pi) ^ 2 * (η * m) := by
    simp only [c₂]
    rw [norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      gcongr
      exact div_le_self (by positivity) hk
    · refine (norm_integral_le_of_norm_le ((hκ.integrable_of_hasCompactSupport hκc).norm.const_mul
        η) (ae_of_all _ fun s => ?_)).trans_eq (integral_const_mul _ _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hs : s ∈ tsupport κ
      · exact mul_le_mul_of_nonneg_right (abs_le.mpr (hκs hs)) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hs]
  have hL₂ (v v' : ℝ) : ‖E₂ v - E₂ v'‖ ≤ A' * k * |v - v'| := hwave k hk v v'
  have hzero (v : ℝ) (hv : δ < |v|) : (∀ w, T (w, v) = 0) ∧ E₂ v = 0 := by
    have h2 (w : Plane) : n (χ (w, v)) = 0 := by
      by_contra h3
      have h4 : χ (w, v) ∈ Metric.closedBall a₀ ρ := by
        by_contra h5
        exact h3 (hn0 _ h5)
      have h5 := hnear _ h3
      rw [h.coord _ h4] at h5
      exact absurd h5 (not_le.mpr hv)
    exact ⟨fun w => by simp [T, h2], by simp [E₂, closedNumer, h2]⟩
  have hE₁0 (v : ℝ) (hv : δ < |v|) : E₁ v = 0 := by
    rw [hE₁S]
    simp only [(hzero v hv).1, integral_zero]
  have hi₁ := integrable_odd_part hE₁ (by positivity) hE₁0 hL₁
  have hi₂ := integrable_odd_part hE₂ (by positivity) (fun v hv => (hzero v hv).2) hL₂
  change ‖poleValue E₁ - c₂ * poleValue E₂‖ ≤ _
  rw [poleValue_sub_mul c₂ hi₁ hi₂]
  have hkN : 1 ≤ k ^ (N + 4) := one_le_pow₀ hk
  refine (norm_poleValue_le (ε := D₀ / k ^ (2 * N + 4) * m) (Λ := Λ₀ * k ^ 4 * m) (ℓ := δ)
    (r := δ / k ^ (N + 4)) (by positivity) (by positivity) (by positivity) (div_le_self hδ.le hkN)
      (fun v hv => by rw [hE₁0 v hv, (hzero v hv).2, mul_zero, sub_zero]) (fun v => ?_)
        fun v v' => ?_).trans_eq ?_
  · by_cases hv : |v| ≤ δ
    · exact hclose v hv
    · rw [hE₁0 v (not_le.mp hv), (hzero v (not_le.mp hv)).2, mul_zero, sub_zero, norm_zero]
      positivity
  · have h6 : E₁ v - c₂ * E₂ v - (E₁ v' - c₂ * E₂ v') =
        (E₁ v - E₁ v') - c₂ * (E₂ v - E₂ v') := by ring
    rw [h6]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h7 : k ≤ k ^ 4 := le_self_pow₀ hk (by norm_num)
    calc _ ≤ A * k ^ 4 * m * volume.real S * |v - v'| +
          (2 * Real.pi) ^ 2 * (η * m) * (A' * k ^ 4 * |v - v'|) := by
            refine add_le_add (hL₁ v v') (mul_le_mul hc₂ ((hL₂ v v').trans ?_) (norm_nonneg _)
              (by positivity))
            gcongr
      _ = _ := by
            simp only [Λ₀]
            ring
  · change _ = (2 * Λ₀ * δ + 2 * D₀) / k ^ N * m
    have h8 : k ^ (2 * N + 4) = k ^ N * k ^ (N + 4) := by
      rw [← pow_add]
      congr 1
      ring
    rw [h8, pow_add k N 4]
    field_simp

end HearingTetrahedra.Wave.PoleMoment
