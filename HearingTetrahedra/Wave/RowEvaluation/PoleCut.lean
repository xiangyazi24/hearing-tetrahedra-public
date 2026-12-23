import HearingTetrahedra.Wave.RowEvaluation.PlacedFront
import HearingTetrahedra.Wave.RowEvaluation.BaseFlux
import HearingTetrahedra.Wave.RowEvaluation.PoleSplit

/-!
# Kernels on a bounded set of positions

A principal value is bounded on bounded sets of positions, but not uniformly on the whole space.
Only positions near the marks matter, so the kernels are set to zero away from a large ball.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

open Classical in
/-- The kernel for frequencies at least one and positions of norm at most `A`, and zero
otherwise. -/
def cutKernel (K : ℝ → Point × Point → ℂ) (A l : ℝ) (x : Point × Point) : ℂ :=
  if 1 ≤ l ∧ ‖x.1‖ ≤ A ∧ ‖x.2‖ ≤ A then K l x else 0

variable {K : ℝ → Point × Point → ℂ} {A : ℝ}

/-- The kernel is unchanged on the ball. -/
theorem cutKernel_eq {l : ℝ} (hl : 1 ≤ l) {x : Point × Point} (h1 : ‖x.1‖ ≤ A) (h2 : ‖x.2‖ ≤ A) :
    cutKernel K A l x = K l x := if_pos ⟨hl, h1, h2⟩

/-- The kernel on the ball is measurable. -/
theorem measurable_cutKernel (hK : ∀ l, Measurable (K l)) (A l : ℝ) :
    Measurable (cutKernel K A l) := by
  classical
  have h1 : MeasurableSet {x : Point × Point | 1 ≤ l ∧ ‖x.1‖ ≤ A ∧ ‖x.2‖ ≤ A} :=
    (MeasurableSet.const _).inter ((measurableSet_le measurable_fst.norm measurable_const).inter
      (measurableSet_le measurable_snd.norm measurable_const))
  exact Measurable.ite h1 (hK l) measurable_const

/-- The kernel on the ball is bounded. -/
theorem bounded_cutKernel (h : ∀ l, 1 ≤ l → ∃ c : ℝ, ∀ x : Point × Point, ‖x.1‖ ≤ A →
    ‖x.2‖ ≤ A → ‖K l x‖ ≤ c) (l : ℝ) : ∃ c, ∀ x, ‖cutKernel K A l x‖ ≤ c := by
  classical
  by_cases hl : 1 ≤ l
  · obtain ⟨c, hc⟩ := h l hl
    refine ⟨max c 0, fun x => ?_⟩
    unfold cutKernel
    split_ifs with h1
    · exact (hc x h1.2.1 h1.2.2).trans (le_max_left _ _)
    · rw [norm_zero]
      exact le_max_right _ _
  · refine ⟨0, fun x => ?_⟩
    rw [cutKernel, if_neg fun h1 => hl h1.1, norm_zero]

/-- The kernel on the ball is still the front, if the ball contains the marks. -/
theorem HasFront.cut {F : GapModes} {κ : ℝ → ℂ} {y₀ z₀ : Point} {δ : ℝ}
    (h : HasFront F κ K y₀ z₀ δ) (h1 : ‖y₀‖ + δ ≤ A) (h2 : ‖z₀‖ + δ ≤ A) :
    HasFront F κ (cutKernel K A) y₀ z₀ δ := by
  intro N
  obtain ⟨C, l₀, hC, h3⟩ := h N
  refine ⟨C, max l₀ 1, hC, fun l hl W hW hWs => ?_⟩
  have h4 : ∫ z, cutKernel K A l z * W z = ∫ z, K l z * W z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    by_cases hz : W z = 0
    · rw [hz, mul_zero, mul_zero]
    · obtain ⟨h5, h6⟩ := hWs (subset_tsupport W hz)
      rw [Metric.mem_ball, dist_eq_norm] at h5 h6
      have h7 := norm_add_le (z.1 - y₀) y₀
      have h8 := norm_add_le (z.2 - z₀) z₀
      rw [sub_add_cancel] at h7 h8
      rw [cutKernel_eq ((le_max_right _ _).trans hl) (by linarith) (by linarith)]
  rw [h4]
  exact h3 l ((le_max_left _ _).trans hl) W hW hWs

/-- The integral at the base point does not change, if the ball contains the marks. -/
theorem baseIntegral_cut (e : Point ≃ᵃⁱ[ℝ] Point) {c₀ : Point → ℝ} {c : Point → ℂ} (f : ℝ → ℝ)
    (p₀ p : Point) (κ : ℝ → ℂ) {k : ℝ} (hk : 1 ≤ k) (h0 : ∀ y, c₀ y ≠ 0 → ‖y‖ ≤ A)
    (h1 : ∀ y, c y ≠ 0 → ‖y‖ ≤ A) : baseIntegral e c₀ c f p₀ p κ k (cutKernel K A k) =
      baseIntegral e c₀ c f p₀ p κ k (K k) := by
  unfold baseIntegral
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  by_cases hz : c₀ z = 0
  · rw [hz, Complex.ofReal_zero, zero_mul, zero_mul]
  · congr 2
    funext y
    by_cases hy : c y = 0
    · rw [hy, zero_mul, zero_mul]
    · rw [cutKernel_eq (x := (z, y)) hk (h0 z hz) (h1 y hy)]

variable {τ : ℝ} {ν : Dir → Point} {M : Point × Dir → ℝ} {n : Dir → ℂ} {a : Dir} {ρ : ℝ}

/-- A front with a pole is bounded on bounded sets of positions. -/
theorem exists_poleWave_bound (hτ : τ = 1 ∨ τ = -1) (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    (hn : ContDiff ℝ ∞ n) (ha : poleCoord τ a = 0) (hs : tsupport n ⊆ Metric.closedBall a ρ)
    (q : ℝ × ℝ → ℂ) (A : ℝ) {k : ℝ} (hk : 1 ≤ k) : ∃ c : ℝ, ∀ z y : Point, ‖z‖ ≤ A → ‖y‖ ≤ A →
      ‖poleWave τ ν M n q k z y‖ ≤ c := by
  obtain ⟨C, hC, h1⟩ := exists_pair_bound hτ hν hM hn ha hs A
  refine ⟨C * k * volume.real (Metric.closedBall a ρ) + ∫ p, ‖q p‖, fun z y hz hy => ?_⟩
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall a ρ)
      fun d hd => by rw [pair_eq_zero hτ ha hs k z y hd, zero_div]]
    refine norm_setIntegral_le_of_norm_le_const (isCompact_closedBall a ρ).measure_lt_top
      fun d _ => ?_
    rw [norm_div, Complex.norm_ofNat]
    exact (div_le_self (norm_nonneg _) one_le_two).trans (h1 k hk z y hz hy d)
  · refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, norm_wave, one_mul]

end HearingTetrahedra.Wave.RowEvaluation
