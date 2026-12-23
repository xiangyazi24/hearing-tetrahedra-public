import HearingTetrahedra.Wave.RowEvaluation.BaseFlux
import HearingTetrahedra.Wave.RowEvaluation.PathSnoc
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The marks at the base point and superpositions

The integral over the two marks at the base point commutes with superpositions of the arriving
wave. Only the values of the wave near the marks matter, so a bound on a bounded set of
positions is enough. This applies to the paired density of a principal value.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

variable {c₀ : Point → ℝ} {c : Point → ℂ} {f : ℝ → ℝ} {κ : ℝ → ℂ} {k B : ℝ}

/-- **The integral over the marks commutes with superpositions.** -/
theorem baseIntegral_superpose (e : Point ≃ᵃⁱ[ℝ] Point) (hc₀ : Continuous c₀)
    (hc₀c : HasCompactSupport c₀) (hc : Continuous c) (hcc : HasCompactSupport c)
    (hf : Continuous f) (p₀ p : Point) (htm : Measurable (timeTest κ k))
    (ht : Integrable (fun a => timeTest κ k ((WaveModel.free.modes e).frequency a))
      (WaveModel.free.modes e).measure) (hB : 0 ≤ B) (h0 : ∀ z, c₀ z ≠ 0 → ‖z‖ ≤ B)
    (h1 : ∀ y, c y ≠ 0 → ‖y‖ ≤ B) {P : Type} [MeasurableSpace P] {μ : Measure P} [SFinite μ]
    {Θ : P → Point × Point → ℂ} (hΘ : Measurable fun q : P × (Point × Point) => Θ q.1 q.2)
    {θ : P → ℝ} (hθ : Integrable θ μ)
    (hb : ∀ d z y, ‖z‖ ≤ B → ‖y‖ ≤ B → ‖Θ d (z, y)‖ ≤ θ d) :
    Integrable (fun d => baseIntegral e c₀ c f p₀ p κ k (Θ d)) μ ∧
      baseIntegral e c₀ c f p₀ p κ k (fun x => ∫ d, Θ d x ∂μ) =
        ∫ d, baseIntegral e c₀ c f p₀ p κ k (Θ d) ∂μ := by
  obtain ⟨B', hB0, hB'⟩ := exists_mode_bound (W := .free) trivial e
  let F := WaveModel.free.modes e
  let t := timeTest κ k
  let w : Point × Point → ℝ := fun x => f ⟪x.1 - p₀, p⟫ - f ⟪x.2 - p₀, p⟫
  have hw : Continuous w := (hf.comp ((by fun_prop : Continuous fun x : Point × Point =>
    x.1 - p₀).inner continuous_const)).sub (hf.comp ((by fun_prop : Continuous
      fun x : Point × Point => x.2 - p₀).inner continuous_const))
  let S : Set (Point × Point) := Metric.closedBall 0 B ×ˢ Metric.closedBall 0 B
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hSm (z y : Point) : (z, y) ∈ S ↔ ‖z‖ ≤ B ∧ ‖y‖ ≤ B := by
    simp only [S, mem_prod, mem_closedBall_zero_iff]
  obtain ⟨E, hE⟩ := hS.exists_bound_of_continuousOn hw.continuousOn
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0 ((hSm 0 0).mpr (by simpa using hB)))
  have hθ0 (d : P) : 0 ≤ θ d :=
    (norm_nonneg _).trans (hb d 0 0 (by simpa using hB) (by simpa using hB))
  let Φ : (Point × P) × Point → ℂ := fun q =>
    S.indicator (fun x => (w x : ℂ) * Θ q.1.2 x) (q.1.1, q.2)
  have hΦ : Measurable Φ := by
    have h2 : Measurable fun q : (Point × P) × Point =>
        (w (q.1.1, q.2) : ℂ) * Θ q.1.2 (q.1.1, q.2) := by
      refine (Complex.measurable_ofReal.comp (hw.measurable.comp (by fun_prop))).mul ?_
      exact hΘ.comp (g := fun q : P × (Point × Point) => Θ q.1 q.2)
        (f := fun q : (Point × P) × Point => (q.1.2, (q.1.1, q.2))) (by fun_prop)
    have h3 : MeasurableSet ((fun q : (Point × P) × Point => (q.1.1, q.2)) ⁻¹' S) :=
      (by fun_prop : Measurable fun q : (Point × P) × Point => (q.1.1, q.2)) hS.measurableSet
    exact h2.indicator h3
  have hΦb (q : (Point × P) × Point) : ‖Φ q‖ ≤ E * θ q.1.2 := by
    by_cases hq : (q.1.1, q.2) ∈ S
    · simp only [Φ]
      rw [indicator_of_mem hq, norm_mul, Complex.norm_real]
      obtain ⟨h2, h3⟩ := (hSm _ _).mp hq
      exact mul_le_mul (hE _ hq) (hb _ _ _ h2 h3) (norm_nonneg _) hE0
    · simp only [Φ]
      rw [indicator_of_notMem hq, norm_zero]
      exact mul_nonneg hE0 (hθ0 _)
  have hci : Integrable c := hc.integrable_of_hasCompactSupport hcc
  let G : Point × P → ℂ := fun q => (c₀ q.1 : ℂ) * gapOp F t (fun y => c y * Φ (q, y)) q.1
  have hG : Measurable G := by
    have h2 := (measurable_gapOp_param F htm hc.measurable hΦ).comp
      (measurable_id.prodMk measurable_fst : Measurable fun q : Point × P => (q, q.1))
    exact (Complex.measurable_ofReal.comp (hc₀.measurable.comp measurable_fst)).mul h2
  let A := (∫ a, ‖t (F.frequency a)‖ ∂F.measure) * (B' * B' * ∫ y, ‖c y‖) * E
  have hGb (q : Point × P) : ‖G q‖ ≤ ‖c₀ q.1‖ * (A * θ q.2) := by
    simp only [G]
    rw [norm_mul, Complex.norm_real]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_gapOp_le hB0 hB' ht hci le_rfl (mul_nonneg hE0 (hθ0 q.2))
      (fun y => hΦb (q, y)) q.1).trans_eq ?_
    simp only [A]
    ring
  have hGi : Integrable G ((volume : Measure Point).prod μ) :=
    ((hc₀.integrable_of_hasCompactSupport hc₀c).norm.mul_prod (hθ.const_mul A)).mono'
      hG.aestronglyMeasurable (ae_of_all _ hGb)
  have hval (d : P) : baseIntegral e c₀ c f p₀ p κ k (Θ d) = ∫ z, G (z, d) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : c₀ z = 0
    · simp [G, hz]
    simp only [G]
    congr 2
    funext y
    by_cases hy : c y = 0
    · simp [hy]
    have h2 : (z, y) ∈ S := (hSm z y).mpr ⟨h0 z hz, h1 y hy⟩
    simp only [Φ]
    rw [indicator_of_mem h2]
  have hsum : baseIntegral e c₀ c f p₀ p κ k (fun x => ∫ d, Θ d x ∂μ) =
      ∫ z, ∫ d, G (z, d) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : c₀ z = 0
    · simp [G, hz]
    have h2 := (gapOp_integral (μ := μ) hB0 hB' htm ht hc.measurable hci
      (Φ := fun q : P × Point => Φ ((z, q.1), q.2)) (hΦ.comp (by fun_prop)) (hθ.const_mul E)
        (fun d y => hΦb ((z, d), y)) z).2
    simp only [G, integral_const_mul]
    rw [← h2]
    congr 2
    funext y
    by_cases hy : c y = 0
    · simp [hy]
    have h3 : (z, y) ∈ S := (hSm z y).mpr ⟨h0 z hz, h1 y hy⟩
    simp only [Φ]
    simp only [indicator_of_mem h3, integral_const_mul]
    rfl
  refine ⟨hGi.integral_prod_right.congr (ae_of_all _ fun d => (hval d).symm), ?_⟩
  rw [hsum, integral_integral_swap (f := fun (z : Point) (d : P) => G (z, d)) hGi]
  exact integral_congr_ae (ae_of_all _ fun d => (hval d).symm)

/-- The integral over the marks is linear in the arriving wave. Only bounds near the marks are
needed. -/
theorem baseIntegral_linear (e : Point ≃ᵃⁱ[ℝ] Point) (hc₀ : Continuous c₀)
    (hc₀c : HasCompactSupport c₀) (hc : Continuous c) (hcc : HasCompactSupport c)
    (hf : Continuous f) (p₀ p : Point) (htm : Measurable (timeTest κ k))
    (ht : Integrable (fun a => timeTest κ k ((WaveModel.free.modes e).frequency a))
      (WaveModel.free.modes e).measure) (hB : 0 ≤ B) (h0 : ∀ z, c₀ z ≠ 0 → ‖z‖ ≤ B)
    (h1 : ∀ y, c y ≠ 0 → ‖y‖ ≤ B) {u v : Point × Point → ℂ} (hu : Measurable u)
    (hv : Measurable v) {U : ℝ} (hub : ∀ z y, ‖z‖ ≤ B → ‖y‖ ≤ B → ‖u (z, y)‖ ≤ U)
    (hvb : ∀ z y, ‖z‖ ≤ B → ‖y‖ ≤ B → ‖v (z, y)‖ ≤ U) (a b : ℂ) :
    baseIntegral e c₀ c f p₀ p κ k (fun x => a * u x + b * v x) =
      a * baseIntegral e c₀ c f p₀ p κ k u + b * baseIntegral e c₀ c f p₀ p κ k v := by
  have hconst (a : ℂ) (u : Point × Point → ℂ) : baseIntegral e c₀ c f p₀ p κ k
      (fun x => a * u x) = a * baseIntegral e c₀ c f p₀ p κ k u := by
    unfold baseIntegral
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    have h2 : (fun y => c y * (((f ⟪z - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) * (a * u (z, y)))) =
        fun y => c y * (((f ⟪z - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) * u (z, y)) * a := by
      funext y
      ring
    rw [h2, gapOp_mul_const]
    ring
  let Θ : Bool → Point × Point → ℂ := fun i x => if i then a * u x else b * v x
  have hΘ : Measurable fun q : Bool × (Point × Point) => Θ q.1 q.2 := by
    refine measurable_from_prod_countable_right fun i => ?_
    cases i
    · simpa [Θ] using hv.const_mul b
    · simpa [Θ] using hu.const_mul a
  have hU : 0 ≤ U := (norm_nonneg _).trans (hub 0 0 (by simpa using hB) (by simpa using hB))
  have h2 := (baseIntegral_superpose e hc₀ hc₀c hc hcc hf p₀ p htm ht hB h0 h1
    (μ := Measure.count) hΘ (θ := fun _ => (‖a‖ + ‖b‖) * U) (integrable_const _)
      fun i z y hz hy => by
        have ha := mul_nonneg (norm_nonneg a) hU
        have hb := mul_nonneg (norm_nonneg b) hU
        cases i
        · simp only [Θ, Bool.false_eq_true, if_false, norm_mul]
          linarith [mul_le_mul_of_nonneg_left (hvb z y hz hy) (norm_nonneg b)]
        · simp only [Θ, if_true, norm_mul]
          linarith [mul_le_mul_of_nonneg_left (hub z y hz hy) (norm_nonneg a)]).2
  simp only [integral_count, Fintype.sum_bool, Θ, if_true, Bool.false_eq_true, if_false,
    hconst] at h2
  exact h2

/-- A superposition is measurable and bounded near the marks. -/
theorem superposition_facts {P : Type} [MeasurableSpace P] {μ : Measure P} [SFinite μ]
    {Θ : P → Point × Point → ℂ} (hΘ : Measurable fun q : P × (Point × Point) => Θ q.1 q.2)
    {θ : P → ℝ} (hθ : Integrable θ μ)
    (hb : ∀ d z y, ‖z‖ ≤ B → ‖y‖ ≤ B → ‖Θ d (z, y)‖ ≤ θ d) :
    (Measurable fun x => ∫ d, Θ d x ∂μ) ∧
      ∀ z y, ‖z‖ ≤ B → ‖y‖ ≤ B → ‖∫ d, Θ d (z, y) ∂μ‖ ≤ ∫ d, θ d ∂μ :=
  ⟨(StronglyMeasurable.integral_prod_left (μ := μ)
      (f := fun (d : P) (x : Point × Point) => Θ d x) hΘ.stronglyMeasurable).measurable,
    fun z y hz hy => norm_integral_le_of_norm_le hθ (ae_of_all _ fun d => hb d z y hz hy)⟩

end HearingTetrahedra.Wave.PoleMoment
