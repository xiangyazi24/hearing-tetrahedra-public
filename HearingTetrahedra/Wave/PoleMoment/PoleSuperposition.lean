import HearingTetrahedra.Wave.PoleMoment.PlaneResponse
import HearingTetrahedra.Wave.PoleMoment.SuperposedMarks
import HearingTetrahedra.Wave.RowEvaluation.PoleSplit

/-!
# The base integral of a front with a pole as a principal value

The base integral of a front with a simple pole is the principal value of the base integrals of
the plane waves, plus the integral over the hyperplane of the pole. A cutoff in the coordinate
across the hyperplane splits off a smooth density.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

variable {c₀ : Point → ℝ} {c : Point → ℂ} {f : ℝ → ℝ} {κ : ℝ → ℂ} {k : ℝ} {τ : ℝ}
  {ν : Dir → Point} {M : Point × Dir → ℝ} {n : Dir → ℂ} {a : Dir} {ρ : ℝ}

/-- The numerator of the principal value of the base integrals, on both sides of the pole. -/
def pairedResponse (e : Point ≃ᵃⁱ[ℝ] Point) (c₀ : Point → ℝ) (c : Point → ℂ) (f : ℝ → ℝ)
    (p₀ p : Point) (τ : ℝ) (ν : Dir → Point) (M : Point × Dir → ℝ) (n : Dir → ℂ) (κ : ℝ → ℂ)
    (k : ℝ) (d : Dir) : ℂ :=
  (n d * planeResponse e c₀ c f p₀ p ν M κ k d - n (poleReflection τ d) *
    planeResponse e c₀ c f p₀ p ν M κ k (poleReflection τ d)) / (2 * (poleCoord τ d : ℂ))

/-- The phase of a plane wave is measurable in the direction and the two positions. -/
theorem measurable_phase (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) (k : ℝ) :
    Measurable fun q : Dir × (Point × Point) => wave k (dirPhase ν M q.2.2 q.2.1 q.1) :=
  ((contDiff_wave k).continuous.comp (continuous_dirPhase_comp hν hM (by fun_prop) (by fun_prop)
    continuous_fst)).measurable

/-- The two marks at the base point have a common bound for the positions where their apertures do
not vanish. -/
theorem exists_marks_bound (hc₀c : HasCompactSupport c₀) (hcc : HasCompactSupport c) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ z, c₀ z ≠ 0 → ‖z‖ ≤ B) ∧ ∀ y, c y ≠ 0 → ‖y‖ ≤ B := by
  obtain ⟨B₀, h0⟩ := hc₀c.isCompact.isBounded.exists_norm_le
  obtain ⟨B₁, h1⟩ := hcc.isCompact.isBounded.exists_norm_le
  exact ⟨max 0 (max B₀ B₁), le_max_left _ _, fun z hz => (h0 z (subset_tsupport c₀ hz)).trans
    ((le_max_left _ _).trans (le_max_right _ _)), fun y hy => (h1 y (subset_tsupport c hy)).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The plane wave with the parameter `d` as a function of the two marks. -/
def planeMark (ν : Dir → Point) (M : Point × Dir → ℝ) (k : ℝ) (d : Dir) (x : Point × Point) : ℂ :=
  wave k (dirPhase ν M x.2 x.1 d)

/-- The plane wave is a measurable function of the marks. -/
theorem measurable_planeMark (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) (k : ℝ) (d : Dir) :
    Measurable (planeMark ν M k d) :=
  ((contDiff_wave k).continuous.comp (continuous_dirPhase_comp hν hM continuous_snd continuous_fst
    continuous_const)).measurable

/-- The plane wave is bounded. -/
theorem norm_planeMark_le (d : Dir) (x : Point × Point) : ‖planeMark ν M k d x‖ ≤ 1 :=
  (RowEvaluation.norm_wave _ _).le

/-- The base integral of a combination of two plane waves. -/
theorem baseIntegral_two (e : Point ≃ᵃⁱ[ℝ] Point) (hc₀ : Continuous c₀)
    (hc₀c : HasCompactSupport c₀) (hc : Continuous c) (hcc : HasCompactSupport c)
    (hf : Continuous f) (p₀ p : Point) (htm : Measurable (timeTest κ k))
    (ht : Integrable (fun a => timeTest κ k ((WaveModel.free.modes e).frequency a))
      (WaveModel.free.modes e).measure) (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    (α β : ℂ) (d d' : Dir) :
    baseIntegral e c₀ c f p₀ p κ k (fun x => α * planeMark ν M k d x + β * planeMark ν M k d' x) =
      α * planeResponse e c₀ c f p₀ p ν M κ k d + β * planeResponse e c₀ c f p₀ p ν M κ k d' := by
  obtain ⟨B, hB, h0, h1⟩ := exists_marks_bound hc₀c hcc
  have h2 (d : Dir) : planeResponse e c₀ c f p₀ p ν M κ k d =
      baseIntegral e c₀ c f p₀ p κ k (planeMark ν M k d) := rfl
  have hb (d : Dir) (z y : Point) (_ : ‖z‖ ≤ B) (_ : ‖y‖ ≤ B) : ‖planeMark ν M k d (z, y)‖ ≤ 1 :=
    norm_planeMark_le d (z, y)
  rw [h2 d, h2 d']
  exact baseIntegral_linear (u := planeMark ν M k d) (v := planeMark ν M k d') (U := 1) e hc₀ hc₀c
    hc hcc hf p₀ p htm ht hB h0 h1 (measurable_planeMark hν hM k d)
      (measurable_planeMark hν hM k d') (hb d) (hb d') α β

/-- The base integral of a superposition of plane waves over any space of directions. -/
theorem baseIntegral_planes (e : Point ≃ᵃⁱ[ℝ] Point) (hc₀ : Continuous c₀)
    (hc₀c : HasCompactSupport c₀) (hc : Continuous c) (hcc : HasCompactSupport c)
    (hf : Continuous f) (p₀ p : Point) (htm : Measurable (timeTest κ k))
    (ht : Integrable (fun a => timeTest κ k ((WaveModel.free.modes e).frequency a))
      (WaveModel.free.modes e).measure) (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    {P : Type} [MeasurableSpace P] {μ : Measure P} [SFinite μ] {g : P → Dir} (hg : Measurable g)
    {q : P → ℂ} (hq : Measurable q) (hqi : Integrable q μ) :
    (Measurable fun x : Point × Point => ∫ w, wave k (dirPhase ν M x.2 x.1 (g w)) * q w ∂μ) ∧
    (∀ z y : Point, ‖∫ w, wave k (dirPhase ν M y z (g w)) * q w ∂μ‖ ≤ ∫ w, ‖q w‖ ∂μ) ∧
    Integrable (fun w => q w * planeResponse e c₀ c f p₀ p ν M κ k (g w)) μ ∧
      baseIntegral e c₀ c f p₀ p κ k (fun x => ∫ w, wave k (dirPhase ν M x.2 x.1 (g w)) * q w ∂μ) =
        ∫ w, q w * planeResponse e c₀ c f p₀ p ν M κ k (g w) ∂μ := by
  obtain ⟨B, hB, h0, h1⟩ := exists_marks_bound hc₀c hcc
  let Φ : P → Point × Point → ℂ := fun w x => wave k (dirPhase ν M x.2 x.1 (g w)) * q w
  have hΦ : Measurable fun w : P × (Point × Point) => Φ w.1 w.2 :=
    ((measurable_phase hν hM k).comp ((hg.comp measurable_fst).prodMk measurable_snd)).mul
      (hq.comp measurable_fst)
  have hb (w : P) (x : Point × Point) : ‖Φ w x‖ ≤ ‖q w‖ := by
    simp only [Φ]
    rw [norm_mul, RowEvaluation.norm_wave, one_mul]
  have htwo (w : P) : baseIntegral e c₀ c f p₀ p κ k (Φ w) =
      q w * planeResponse e c₀ c f p₀ p ν M κ k (g w) := by
    have h2 := baseIntegral_two e hc₀ hc₀c hc hcc hf p₀ p htm ht hν hM (q w) 0 (g w) (g w)
    simp only [zero_mul, add_zero] at h2
    rw [← h2]
    congr 1
    funext y
    exact mul_comm _ _
  obtain ⟨i, s⟩ := baseIntegral_superpose e hc₀ hc₀c hc hcc hf p₀ p htm ht hB h0 h1 hΦ hqi.norm
    fun d z y _ _ => hb d (z, y)
  obtain ⟨m, _⟩ := superposition_facts (B := B) hΦ hqi.norm fun d z y _ _ => hb d (z, y)
  simp only [htwo] at i s
  exact ⟨m, fun z y => norm_integral_le_of_norm_le hqi.norm (ae_of_all _ fun w => hb w (z, y)),
    i, s⟩

/-- The part of a front given by the paired density, near the marks. -/
theorem baseIntegral_pair (e : Point ≃ᵃⁱ[ℝ] Point) (hc₀ : Continuous c₀)
    (hc₀c : HasCompactSupport c₀) (hc : Continuous c) (hcc : HasCompactSupport c)
    (hf : Continuous f) (p₀ p : Point) (htm : Measurable (timeTest κ k))
    (ht : Integrable (fun a => timeTest κ k ((WaveModel.free.modes e).frequency a))
      (WaveModel.free.modes e).measure) (hk : 1 ≤ k) (hτ : τ = 1 ∨ τ = -1) (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) (hn : ContDiff ℝ ∞ n) (ha : poleCoord τ a = 0)
    (hs : tsupport n ⊆ Metric.closedBall a ρ) {B : ℝ} (hB : 0 ≤ B)
    (h0 : ∀ z, c₀ z ≠ 0 → ‖z‖ ≤ B) (h1 : ∀ y, c y ≠ 0 → ‖y‖ ≤ B) :
    (Measurable fun x : Point × Point => ∫ d, (poleTerm τ ν M n k x.1 x.2 d +
      poleTerm τ ν M n k x.1 x.2 (poleReflection τ d)) / 2) ∧
    (∃ U : ℝ, ∀ z y : Point, ‖z‖ ≤ B → ‖y‖ ≤ B → ‖∫ d, (poleTerm τ ν M n k z y d +
      poleTerm τ ν M n k z y (poleReflection τ d)) / 2‖ ≤ U) ∧
    Integrable (pairedResponse e c₀ c f p₀ p τ ν M n κ k) ∧
      baseIntegral e c₀ c f p₀ p κ k (fun x => ∫ d, (poleTerm τ ν M n k x.1 x.2 d +
        poleTerm τ ν M n k x.1 x.2 (poleReflection τ d)) / 2) =
          ∫ d, pairedResponse e c₀ c f p₀ p τ ν M n κ k d := by
  have hR := continuous_poleReflection τ
  let Θ : Dir → Point × Point → ℂ := fun d x => (poleTerm τ ν M n k x.1 x.2 d +
    poleTerm τ ν M n k x.1 x.2 (poleReflection τ d)) / 2
  have hΘ : Measurable fun q : Dir × (Point × Point) => Θ q.1 q.2 := by
    have h2 := measurable_poleTerm (τ := τ) hν hM hn k
    have h3 := h2.comp (measurable_snd.prodMk measurable_fst :
      Measurable fun q : Dir × (Point × Point) => (q.2, q.1))
    have h4 := h2.comp (measurable_snd.prodMk (hR.measurable.comp measurable_fst) :
      Measurable fun q : Dir × (Point × Point) => (q.2, poleReflection τ q.1))
    exact (h3.add h4).div_const 2
  obtain ⟨A, hA, hpair⟩ := exists_pair_bound hτ hν hM hn ha hs B
  let θ : Dir → ℝ := (Metric.closedBall a ρ).indicator fun _ => A * k
  have hθ : Integrable θ := (integrable_indicator_iff
    Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (isCompact_closedBall a ρ).measure_lt_top.ne)
  have hΘb (d : Dir) (z y : Point) (hz : ‖z‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖Θ d (z, y)‖ ≤ θ d := by
    simp only [Θ, θ]
    by_cases hd : d ∈ Metric.closedBall a ρ
    · rw [indicator_of_mem hd, norm_div, Complex.norm_ofNat]
      exact (div_le_self (norm_nonneg _) one_le_two).trans (hpair k hk z y hz hy d)
    · rw [indicator_of_notMem hd, pair_eq_zero hτ ha hs k z y hd, zero_div, norm_zero]
  have hone (d : Dir) : baseIntegral e c₀ c f p₀ p κ k (Θ d) =
      pairedResponse e c₀ c f p₀ p τ ν M n κ k d := by
    have h2 := baseIntegral_two e hc₀ hc₀c hc hcc hf p₀ p htm ht hν hM
      (n d / (2 * (poleCoord τ d : ℂ))) (-(n (poleReflection τ d) / (2 * (poleCoord τ d : ℂ)))) d
        (poleReflection τ d)
    have h3 : Θ d = fun x => n d / (2 * (poleCoord τ d : ℂ)) * planeMark ν M k d x +
        -(n (poleReflection τ d) / (2 * (poleCoord τ d : ℂ))) *
          planeMark ν M k (poleReflection τ d) x := by
      funext x
      simp only [Θ, planeMark, poleTerm, poleCoord_reflection hτ, Complex.ofReal_neg,
        div_eq_mul_inv, mul_inv, inv_neg]
      ring
    rw [h3, h2, pairedResponse]
    simp only [div_eq_mul_inv]
    ring
  obtain ⟨i, s⟩ := baseIntegral_superpose e hc₀ hc₀c hc hcc hf p₀ p htm ht hB h0 h1 hΘ hθ hΘb
  obtain ⟨m, b⟩ := superposition_facts hΘ hθ hΘb
  simp only [hone] at i s
  exact ⟨m, ⟨_, b⟩, i, s⟩

/-- **The base integral of a front with a pole** is the principal value of the base integrals of
the plane waves plus the integral over the hyperplane. -/
theorem baseIntegral_poleWave (e : Point ≃ᵃⁱ[ℝ] Point) (hc₀ : Continuous c₀)
    (hc₀c : HasCompactSupport c₀) (hc : Continuous c) (hcc : HasCompactSupport c)
    (hf : Continuous f) (p₀ p : Point) (htm : Measurable (timeTest κ k))
    (ht : Integrable (fun a => timeTest κ k ((WaveModel.free.modes e).frequency a))
      (WaveModel.free.modes e).measure) (hk : 1 ≤ k) (hτ : τ = 1 ∨ τ = -1) (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) (hn : ContDiff ℝ ∞ n) (ha : poleCoord τ a = 0)
    (hs : tsupport n ⊆ Metric.closedBall a ρ) {q : ℝ × ℝ → ℂ} (hq : Continuous q)
    (hqc : HasCompactSupport q) :
    Integrable (pairedResponse e c₀ c f p₀ p τ ν M n κ k) ∧
      baseIntegral e c₀ c f p₀ p κ k (fun x => poleWave τ ν M n q k x.1 x.2) =
        (∫ d, pairedResponse e c₀ c f p₀ p τ ν M n κ k d) +
          ∫ x : ℝ × ℝ, q x * planeResponse e c₀ c f p₀ p ν M κ k (polePlane τ x) := by
  obtain ⟨B, hB, h0, h1⟩ := exists_marks_bound hc₀c hcc
  have hplane : Continuous (polePlane τ) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [polePlane] <;> fun_prop
  obtain ⟨m1, ⟨U, b1⟩, i1, s1⟩ := baseIntegral_pair e hc₀ hc₀c hc hcc hf p₀ p htm ht hk hτ hν hM hn
    ha hs hB h0 h1
  have hqi : Integrable q :=
    hq.integrable_of_hasCompactSupport hqc
  obtain ⟨m2, b2, _, s2⟩ := baseIntegral_planes e hc₀ hc₀c hc hcc hf p₀ p htm ht hν hM
    hplane.measurable hq.measurable hqi
  have h2 := baseIntegral_linear e hc₀ hc₀c hc hcc hf p₀ p htm ht hB h0 h1 m1 m2
    (U := max U (∫ p : ℝ × ℝ, ‖q p‖)) (fun z y hz hy => (b1 z y hz hy).trans (le_max_left _ _))
      (fun z y _ _ => (b2 z y).trans (le_max_right _ _)) 1 1
  simp only [one_mul] at h2
  refine ⟨i1, ?_⟩
  rw [← s1, ← s2, ← h2]
  rfl

/-- The base integral of a front with a smooth density as a superposition. -/
theorem baseIntegral_dirWave (e : Point ≃ᵃⁱ[ℝ] Point) (hc₀ : Continuous c₀)
    (hc₀c : HasCompactSupport c₀) (hc : Continuous c) (hcc : HasCompactSupport c)
    (hf : Continuous f) (p₀ p : Point) (htm : Measurable (timeTest κ k))
    (ht : Integrable (fun a => timeTest κ k ((WaveModel.free.modes e).frequency a))
      (WaveModel.free.modes e).measure) (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) {q : Dir → ℂ} (hq : Continuous q) (hqc : HasCompactSupport q) :
    Integrable (fun d => q d * planeResponse e c₀ c f p₀ p ν M κ k d) ∧
      baseIntegral e c₀ c f p₀ p κ k (fun x => dirWave ν M q k x.1 x.2) =
        ∫ d, q d * planeResponse e c₀ c f p₀ p ν M κ k d :=
  (baseIntegral_planes e hc₀ hc₀c hc hcc hf p₀ p htm ht hν hM measurable_id hq.measurable
    (hq.integrable_of_hasCompactSupport hqc)).2.2

/-- **A cutoff at the pole.** The numerator is the sum of a part near the hyperplane and of a
smooth density times the coordinate. -/
theorem integral_pairedResponse_split (e : Point ≃ᵃⁱ[ℝ] Point) (p₀ p : Point)
    (hτ : τ = 1 ∨ τ = -1) {n₁ q : Dir → ℂ}
    (hsum : ∀ d, n d / (poleCoord τ d : ℂ) = n₁ d / (poleCoord τ d : ℂ) + q d)
    (hi₁ : Integrable (pairedResponse e c₀ c f p₀ p τ ν M n₁ κ k))
    (hi : Integrable fun d => q d * planeResponse e c₀ c f p₀ p ν M κ k d) :
    ∫ d, pairedResponse e c₀ c f p₀ p τ ν M n κ k d =
      (∫ d, pairedResponse e c₀ c f p₀ p τ ν M n₁ κ k d) +
        ∫ d, q d * planeResponse e c₀ c f p₀ p ν M κ k d := by
  let Q : Dir → ℂ := fun d => q d * planeResponse e c₀ c f p₀ p ν M κ k d
  have hiR : Integrable fun d => Q (poleReflection τ d) := integrable_poleReflection hτ hi
  have h1 (d : Dir) : pairedResponse e c₀ c f p₀ p τ ν M n κ k d =
      pairedResponse e c₀ c f p₀ p τ ν M n₁ κ k d + (Q d + Q (poleReflection τ d)) / 2 := by
    have h2 := hsum d
    have h3 := hsum (poleReflection τ d)
    rw [poleCoord_reflection hτ, Complex.ofReal_neg] at h3
    simp only [div_eq_mul_inv, inv_neg] at h2 h3
    simp only [pairedResponse, Q, div_eq_mul_inv, mul_inv]
    linear_combination (planeResponse e c₀ c f p₀ p ν M κ k d / 2) * h2 +
      (planeResponse e c₀ c f p₀ p ν M κ k (poleReflection τ d) / 2) * h3
  simp only [h1]
  have hQ : Integrable Q := hi
  have h2 : ∫ d, (Q d + Q (poleReflection τ d)) = 2 * ∫ d, Q d := by
    rw [integral_add hQ hiR, integral_poleReflection hτ Q, two_mul]
  have h3 : Integrable fun d => (Q d + Q (poleReflection τ d)) / 2 := (hQ.add hiR).div_const 2
  rw [integral_add hi₁ h3]
  congr 1
  rw [integral_div]
  exact (congrArg (· / 2) h2).trans (mul_div_cancel_left₀ _ two_ne_zero)

end HearingTetrahedra.Wave.PoleMoment
