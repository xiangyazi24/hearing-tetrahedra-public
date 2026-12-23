import HearingTetrahedra.Wave.PoleMoment.FarMoment
import HearingTetrahedra.Wave.PoleMoment.NearMoment
import HearingTetrahedra.Wave.PoleMoment.PoleSuperposition

/-!
# The marks at the base point and a front with a pole

The base integral of a front with a simple pole whose hyperplane passes transversally through an
isolated closed direction. It is the principal value over the closed directions plus the value
of the density on the hyperplane at the central direction, times the first moment of the law of
the short time.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

/-- An even smooth cutoff on the line with small support, and the smooth function
`(1 - X t) / t`. -/
theorem exists_pole_cutoff {δ : ℝ} (hδ : 0 < δ) : ∃ X : ℝ → ℝ, ContDiff ℝ ∞ X ∧
    (∀ t, X (-t) = X t) ∧ X =ᶠ[𝓝 0] 1 ∧ (∀ t, X t ≠ 0 → |t| ≤ δ) ∧
      ContDiff ℝ ∞ fun t => (1 - X t) / t := by
  obtain ⟨χ, h⟩ := exists_lineCutoff
  let X : ℝ → ℝ := fun t => χ (t / (δ / 2))
  have hX : ContDiff ℝ ∞ X := h.smooth.comp (contDiff_id.div_const _)
  have h1 : X =ᶠ[𝓝 0] 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hδ)] with t ht
    refine h.one _ ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht
    rw [abs_div, abs_of_pos (half_pos hδ)]
    exact div_le_one_of_le₀ ht (half_pos hδ).le
  refine ⟨X, hX, fun t => ?_, h1, fun t ht => ?_, contDiff_iff_contDiffAt.mpr fun t => ?_⟩
  · simp only [X, neg_div, h.even]
  · by_contra h2
    refine ht (h.zero _ ?_)
    rw [abs_div, abs_of_pos (half_pos hδ), le_div_iff₀ (half_pos hδ)]
    linarith
  · by_cases ht : t = 0
    · rw [ht]
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h1] with s hs
      rw [hs, Pi.one_apply, sub_self, zero_div]
    · exact (contDiff_const.sub hX).contDiffAt.div contDiffAt_id ht

variable {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point} {ν : Dir → Point}
  {M : Point × Dir → ℝ} {τ : ℝ} {a₀ : Dir} {ρ : ℝ} {χ : Plane × ℝ → Dir} {J : Plane × ℝ → ℂ}
  {Ψ ζ : Plane × ℝ → ℝ} {ε : ℝ}

/-- **The base integral of a front with a pole at an isolated closed direction.** The front has the
numerator `n` and the density `Q` on the hyperplane of the pole. Smooth densities near the centre
have the data of a section, which gives the part away from the pole. -/
theorem PoleSection.exists_pole_moment (h : PoleSection o p₀ ν M τ a₀ ρ χ J Ψ ζ ε)
    (hfar : ∀ q : Dir → ℂ, ContDiff ℝ ∞ q → tsupport q ⊆ Metric.closedBall a₀ ρ →
      ∃ χ' J' Ψ' ζ' ε', SectionData o p₀ ν M q χ' J' Ψ' ζ' ε' ∧ χ' 0 = a₀)
    (e : Point ≃ᵃⁱ[ℝ] Point) {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    {σ : ℝ} {a : Plane → ℝ} {l : ℝ → ℝ} {C b : Point → ℝ} (hm : BaseMarks c p₀ σ a l C b)
    {r₁ : ℝ} (hr₁ : r₁ < σ / 32) {f : ℝ → ℝ} (hf : StepFunction r₁ f) {n Q : Dir → ℂ}
    (hn : ContDiff ℝ ∞ n) (hns : tsupport n ⊆ Metric.closedBall a₀ ρ) (hQ : ContDiff ℝ ∞ Q)
    (hQs : tsupport Q ⊆ Metric.closedBall a₀ ρ) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ X : ℝ → ℝ, ContDiff ℝ ∞ X ∧ (∀ t, X (-t) = X t) ∧ X =ᶠ[𝓝 0] 1 ∧
      (∀ t, X t ≠ 0 → |t| ≤ δ₁) ∧ ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ κ : ℝ → ℂ,
        Continuous κ → (∃ A, 0 ≤ A ∧ TestBound κ A) → tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k →
          ‖baseIntegral e (frameAperture o p₀ a l) c f p₀ (o 0) κ k
              (fun x => poleWave τ ν M n (fun p => Q (polePlane τ p)) k x.1 x.2) -
            ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * (∫ s : ℝ, (s : ℂ) * κ s) *
              (poleValue (fun v => wave k (Ψ (0, v)) * ((X v : ℂ) * closedNumer o ν χ J n v)) +
                wave k (Ψ (0, 0)) * closedNumer o ν χ J Q 0)‖ ≤ D / k ^ N * ∫ s, ‖κ s‖ := by
  obtain ⟨hc₀, hc₀c, _, _⟩ := hm.first o
  obtain ⟨δ, hδ, η₁, hη₁, hnear⟩ := h.exists_near_moment e hc hcc hm hr₁ hf
  obtain ⟨X, hX, hXe, hX1, hXs, hXd⟩ := exists_pole_cutoff (lt_min hδ hδ₁)
  have hpole : ContDiff ℝ ∞ (poleCoord τ) :=
    ((contDiff_apply ℝ ℝ 1).sub (contDiff_const.mul (contDiff_apply ℝ ℝ 2)))
  have hcast := Complex.ofRealCLM.contDiff (n := ∞)
  let n₁ : Dir → ℂ := fun d => n d * (X (poleCoord τ d) : ℂ)
  let n₂ : Dir → ℂ := fun d => n d * (((1 - X (poleCoord τ d)) / poleCoord τ d : ℝ) : ℂ)
  have hn₁ : ContDiff ℝ ∞ n₁ := hn.mul (hcast.comp (hX.comp hpole))
  have hn₂ : ContDiff ℝ ∞ n₂ := hn.mul (hcast.comp (hXd.comp hpole))
  have hs₁ : tsupport n₁ ⊆ Metric.closedBall a₀ ρ := tsupport_mul_subset_left.trans hns
  have hs₂ : tsupport n₂ ⊆ Metric.closedBall a₀ ρ := tsupport_mul_subset_left.trans hns
  have hc₂ : HasCompactSupport n₂ :=
    (isCompact_closedBall a₀ ρ).of_isClosed_subset (isClosed_tsupport _) hs₂
  obtain ⟨χ', J', Ψ', ζ', ε', hS, h0⟩ := hfar n₂ hn₂ hs₂
  have hzero : n₂ =ᶠ[𝓝 (χ' 0)] 0 := by
    rw [h0]
    have h1 := hpole.continuous.tendsto a₀
    rw [h.centre] at h1
    filter_upwards [h1.eventually hX1] with d hd
    simp [n₂, hd]
  obtain ⟨η₂, hη₂, hfarm⟩ := exists_far_moment hS hzero e hc hcc hm hr₁ hf
  refine ⟨X, hX, hXe, hX1, fun t ht => (hXs t ht).trans (min_le_right _ _), min η₁ η₂,
    lt_min hη₁ hη₂, fun N => ?_⟩
  obtain ⟨D₁, hD₁, h₁⟩ := hnear n₁ hn₁ hs₁ N
  obtain ⟨D₂, hD₂, h₂⟩ := hnear Q hQ hQs N
  obtain ⟨D₃, hD₃, h₃⟩ := hfarm N
  refine ⟨D₁ + D₂ + D₃, by positivity, fun κ hκ hκA hκs k hk => ?_⟩
  have hκc : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  have hκ₁ : tsupport κ ⊆ Icc (-η₁) η₁ :=
    hκs.trans (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hκ₂ : tsupport κ ⊆ Icc (-η₂) η₂ :=
    hκs.trans (Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  have htm : Measurable (timeTest κ k) := measurable_timeTest hκ hκc k
  obtain ⟨A, hA, hκA'⟩ := hκA
  obtain ⟨_, _, htest⟩ := exists_test_constant
  have ht := (htest (W := .free) trivial e hκ hκc hA hκA' k hk).1
  have hplane : Continuous (polePlane τ) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [polePlane] <;> fun_prop
  let q : ℝ × ℝ → ℂ := fun p => Q (polePlane τ p)
  have hq : Continuous q := hQ.continuous.comp hplane
  have hqc : HasCompactSupport q := by
    refine HasCompactSupport.intro (isCompact_closedBall (a₀ 0, a₀ 1) ρ) fun p hp => ?_
    by_contra h2
    have h3 := hQs (subset_tsupport Q h2)
    rw [Metric.mem_closedBall] at h3
    exact hp (Metric.mem_closedBall.mpr
      (max_le ((dist_le_pi_dist _ _ 0).trans h3) ((dist_le_pi_dist _ _ 1).trans h3)))
  obtain ⟨_, s0⟩ := baseIntegral_poleWave e hc₀.continuous hc₀c hc.continuous hcc
    hf.smooth.continuous p₀ (o 0) htm ht hk h.sign h.dir h.shift hn h.centre hns hq hqc
  obtain ⟨i1, _⟩ := baseIntegral_poleWave e hc₀.continuous hc₀c hc.continuous hcc
    hf.smooth.continuous p₀ (o 0) htm ht hk h.sign h.dir h.shift hn₁ h.centre hs₁ hq hqc
  obtain ⟨i2, s2⟩ := baseIntegral_dirWave e hc₀.continuous hc₀c hc.continuous hcc
    hf.smooth.continuous p₀ (o 0) htm ht h.dir h.shift hn₂.continuous hc₂
  have hsum (d : Dir) : n d / (poleCoord τ d : ℂ) = n₁ d / (poleCoord τ d : ℂ) + n₂ d := by
    simp only [n₁, n₂]
    push_cast
    ring
  have s3 := integral_pairedResponse_split e p₀ (o 0) h.sign hsum i1 i2
  have hvalue : (fun v => wave k (Ψ (0, v)) * closedNumer o ν χ J n₁ v) =
      fun v => wave k (Ψ (0, v)) * ((X v : ℂ) * closedNumer o ν χ J n v) := by
    funext v
    congr 1
    by_cases hv : χ (0, v) ∈ Metric.closedBall a₀ ρ
    · simp only [closedNumer, n₁, h.coord _ hv]
      ring
    · have h2 : n (χ (0, v)) = 0 := image_eq_zero_of_notMem_tsupport fun h3 => hv (hns h3)
      simp [closedNumer, n₁, h2]
  have b1 := (h₁ κ hκ hκ₁ k hk).1 fun d hd =>
    (hXs _ fun h2 => hd (by simp [n₁, h2])).trans (min_le_left _ _)
  have b2 := (h₂ κ hκ hκ₁ k hk).2
  have b3 := h₃ κ hκ ⟨A, hA, hκA'⟩ hκ₂ k hk
  rw [hvalue] at b1
  rw [s2] at b3
  rw [s0, s3]
  refine (?_ : _ ≤ D₁ / k ^ N * (∫ s, ‖κ s‖) + D₂ / k ^ N * (∫ s, ‖κ s‖) +
    D₃ / k ^ N * ∫ s, ‖κ s‖).trans_eq (by ring)
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3))
  congr 1
  simp only [pairedResponse, q]
  ring

end HearingTetrahedra.Wave.PoleMoment
