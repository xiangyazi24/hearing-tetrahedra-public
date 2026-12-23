import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals of holomorphic families

A bounded measurable family of holomorphic functions on a disc has a
holomorphic integral. A family `T w θ` is called tame at `(w₀, θ₀)` when it is
such a family for `θ` near `θ₀`. If a function of `(w, θ)` agrees near every
point of a compact interval of `θ` with a tame family, its integral over the
interval is the restriction of an analytic function of `w`.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open Filter MeasureTheory Metric Set
open scoped Topology

/-- A bounded family of holomorphic functions on a disc has a holomorphic integral. -/
theorem differentiableOn_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {F : ℂ → α → ℂ} {w₀ : ℂ} {r C : ℝ}
    (hm : ∀ w ∈ ball w₀ r, AEStronglyMeasurable (F w) μ)
    (hd : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun w => F w a) (ball w₀ r))
    (hC : ∀ᵐ a ∂μ, ∀ w ∈ ball w₀ r, ‖F w a‖ ≤ C) :
    DifferentiableOn ℂ (fun w => ∫ a, F w a ∂μ) (ball w₀ r) := by
  intro w hw
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
  have hin {x : ℂ} (hx : x ∈ ball w (ε / 2)) : closedBall x (ε / 4) ⊆ ball w₀ r := by
    refine Subset.trans (fun z hz => ?_) hsub
    have h1 := mem_ball.mp hx
    have h2 := mem_closedBall.mp hz
    exact mem_ball.mpr (by linarith [dist_triangle z x w])
  have hmem {x : ℂ} (hx : x ∈ ball w (ε / 2)) : x ∈ ball w₀ r :=
    hin hx (mem_closedBall_self (by linarith))
  have hderiv : ∀ᵐ a ∂μ, ∀ x ∈ ball w (ε / 2),
      HasDerivAt (fun w => F w a) (deriv (fun w => F w a) x) x := by
    filter_upwards [hd] with a ha x hx
    exact (ha.differentiableAt (isOpen_ball.mem_nhds (hmem hx))).hasDerivAt
  have hbound : ∀ᵐ a ∂μ, ∀ x ∈ ball w (ε / 2), ‖deriv (fun w => F w a) x‖ ≤ C / (ε / 4) := by
    filter_upwards [hd, hC] with a ha hb x hx
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith)
      (ha.diffContOnCl_ball (hin hx)) fun z hz => hb z (hin hx (sphere_subset_closedBall hz))
  have hself : w ∈ ball w (ε / 2) := mem_ball_self (by linarith)
  have hmeas : AEStronglyMeasurable (fun a => deriv (fun w => F w a) w) μ := by
    let h : ℕ → ℂ := fun n => (((ε / 2) / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hpos (n : ℕ) : 0 < (ε / 2) / ((n : ℝ) + 2) := by positivity
    have h0 : Tendsto h atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have : Tendsto (fun n : ℕ => (ε / 2) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        have := (Complex.continuous_ofReal.tendsto 0).comp this
        rwa [Complex.ofReal_zero] at this
      · exact Complex.ofReal_ne_zero.mpr (hpos n).ne'
    have hball (n : ℕ) : w + h n ∈ ball w (ε / 2) := by
      rw [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg (hpos n).le]
      apply div_lt_self (by linarith)
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n a => (h n)⁻¹ • (F (w + h n) a - F w a)) (fun n => ?_) ?_
    · have := ((hm _ (hmem (hball n))).sub (hm _ hw)).const_smul (h n)⁻¹
      exact this
    · filter_upwards [hderiv] with a ha
      exact (ha w hself).tendsto_slope_zero.comp h0
  have hint : Integrable (F w) μ :=
    Integrable.of_bound (hm w hw) C (by filter_upwards [hC] with a ha using ha w hw)
  have hnear : ∀ᶠ x in 𝓝 w, AEStronglyMeasurable (F x) μ := by
    filter_upwards [isOpen_ball.mem_nhds hw] with x hx using hm x hx
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_ball.mem_nhds hself) hnear
    hint hmeas hbound (integrable_const _) hderiv).2.differentiableAt.differentiableWithinAt

/-- A bounded measurable family of holomorphic functions of `w` near `w₀`, for `θ` near `θ₀`. -/
def Tame (T : ℂ → ℝ → ℂ) (w₀ : ℂ) (θ₀ : ℝ) : Prop :=
  ∃ r > 0, ∃ C : ℝ,
    (∀ w ∈ ball w₀ r, AEStronglyMeasurable (T w) (volume.restrict (ball θ₀ r))) ∧
    (∀ θ ∈ ball θ₀ r, DifferentiableOn ℂ (fun w => T w θ) (ball w₀ r)) ∧
    ∀ θ ∈ ball θ₀ r, ∀ w ∈ ball w₀ r, ‖T w θ‖ ≤ C

variable {S T : ℂ → ℝ → ℂ} {w₀ : ℂ} {θ₀ : ℝ}

/-- Two tame families share a disc and an interval. -/
private theorem Tame.common (hS : Tame S w₀ θ₀) (hT : Tame T w₀ θ₀) :
    ∃ r > 0, ∃ C ≥ 0,
      ((∀ w ∈ ball w₀ r, AEStronglyMeasurable (S w) (volume.restrict (ball θ₀ r))) ∧
        (∀ θ ∈ ball θ₀ r, DifferentiableOn ℂ (fun w => S w θ) (ball w₀ r)) ∧
        ∀ θ ∈ ball θ₀ r, ∀ w ∈ ball w₀ r, ‖S w θ‖ ≤ C) ∧
      (∀ w ∈ ball w₀ r, AEStronglyMeasurable (T w) (volume.restrict (ball θ₀ r))) ∧
        (∀ θ ∈ ball θ₀ r, DifferentiableOn ℂ (fun w => T w θ) (ball w₀ r)) ∧
        ∀ θ ∈ ball θ₀ r, ∀ w ∈ ball w₀ r, ‖T w θ‖ ≤ C := by
  obtain ⟨r, hr, C, h1, h2, h3⟩ := hS
  obtain ⟨s, hs, D, k1, k2, k3⟩ := hT
  have hrs : min r s ≤ r := min_le_left _ _
  have hsr : min r s ≤ s := min_le_right _ _
  refine ⟨min r s, lt_min hr hs, max 0 (max C D), le_max_left _ _, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun w hw => (h1 w (ball_subset_ball hrs hw)).mono_measure
      (Measure.restrict_mono (ball_subset_ball hrs) le_rfl)
  · exact fun θ hθ => (h2 θ (ball_subset_ball hrs hθ)).mono (ball_subset_ball hrs)
  · exact fun θ hθ w hw => (h3 θ (ball_subset_ball hrs hθ) w (ball_subset_ball hrs hw)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun w hw => (k1 w (ball_subset_ball hsr hw)).mono_measure
      (Measure.restrict_mono (ball_subset_ball hsr) le_rfl)
  · exact fun θ hθ => (k2 θ (ball_subset_ball hsr hθ)).mono (ball_subset_ball hsr)
  · exact fun θ hθ w hw => (k3 θ (ball_subset_ball hsr hθ) w (ball_subset_ball hsr hw)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- Sums of tame families are tame. -/
theorem Tame.add (hS : Tame S w₀ θ₀) (hT : Tame T w₀ θ₀) :
    Tame (fun w θ => S w θ + T w θ) w₀ θ₀ := by
  obtain ⟨r, hr, C, -, ⟨h1, h2, h3⟩, k1, k2, k3⟩ := hS.common hT
  exact ⟨r, hr, C + C, fun w hw => (h1 w hw).add (k1 w hw),
    fun θ hθ => (h2 θ hθ).add (k2 θ hθ),
    fun θ hθ w hw => (norm_add_le _ _).trans (add_le_add (h3 θ hθ w hw) (k3 θ hθ w hw))⟩

/-- Products of tame families are tame. -/
theorem Tame.mul (hS : Tame S w₀ θ₀) (hT : Tame T w₀ θ₀) :
    Tame (fun w θ => S w θ * T w θ) w₀ θ₀ := by
  obtain ⟨r, hr, C, hC, ⟨h1, h2, h3⟩, k1, k2, k3⟩ := hS.common hT
  exact ⟨r, hr, C * C, fun w hw => (h1 w hw).mul (k1 w hw),
    fun θ hθ => (h2 θ hθ).mul (k2 θ hθ),
    fun θ hθ w hw => (norm_mul_le _ _).trans
      (mul_le_mul (h3 θ hθ w hw) (k3 θ hθ w hw) (norm_nonneg _) hC)⟩

/-- A constant is tame. -/
theorem tame_const (c : ℂ) : Tame (fun _ _ => c) w₀ θ₀ :=
  ⟨1, one_pos, ‖c‖, fun _ _ => aestronglyMeasurable_const, fun _ _ => differentiableOn_const c,
    fun _ _ _ _ => le_rfl⟩

/-- Differences of tame families are tame. -/
theorem Tame.sub (hS : Tame S w₀ θ₀) (hT : Tame T w₀ θ₀) :
    Tame (fun w θ => S w θ - T w θ) w₀ θ₀ := by
  have h := hS.add ((tame_const (-1)).mul hT)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

/-- Finite sums of tame families are tame. -/
theorem tame_sum {ι : Type*} (s : Finset ι) {T : ι → ℂ → ℝ → ℂ}
    (h : ∀ i ∈ s, Tame (T i) w₀ θ₀) : Tame (fun w θ => ∑ i ∈ s, T i w θ) w₀ θ₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tame_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- An analytic function of a continuous family which is holomorphic in `w` is tame. -/
theorem tame_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → ℂ}
    {Φ : ℂ → ℝ → E} (hg : AnalyticAt ℂ g (Φ w₀ θ₀))
    (hc : Continuous fun p : ℂ × ℝ => Φ p.1 p.2) (hd : ∀ θ, Differentiable ℂ fun w => Φ w θ) :
    Tame (fun w θ => g (Φ w θ)) w₀ θ₀ := by
  have hb : ∀ᶠ y in 𝓝 (Φ w₀ θ₀), ‖g y‖ < ‖g (Φ w₀ θ₀)‖ + 1 :=
    hg.continuousAt.norm.eventually_lt_const (lt_add_one _)
  have hn : ∀ᶠ p : ℂ × ℝ in 𝓝 (w₀, θ₀),
      AnalyticAt ℂ g (Φ p.1 p.2) ∧ ‖g (Φ p.1 p.2)‖ < ‖g (Φ w₀ θ₀)‖ + 1 :=
    (hc.tendsto (w₀, θ₀)).eventually (hg.eventually_analyticAt.and hb)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp hn
  have h' {w : ℂ} {θ : ℝ} (hw : w ∈ ball w₀ r) (hθ : θ ∈ ball θ₀ r) :
      AnalyticAt ℂ g (Φ w θ) ∧ ‖g (Φ w θ)‖ < ‖g (Φ w₀ θ₀)‖ + 1 := by
    apply h (w, θ)
    rw [← ball_prod_same]
    exact ⟨hw, hθ⟩
  refine ⟨r, hr, ‖g (Φ w₀ θ₀)‖ + 1, fun w hw => ?_, fun θ hθ w hw => ?_, fun θ hθ w hw => ?_⟩
  · refine ContinuousOn.aestronglyMeasurable (fun θ hθ => ?_) measurableSet_ball
    exact (ContinuousAt.comp (g := g) (h' hw hθ).1.continuousAt
      (hc.comp (Continuous.prodMk_right w)).continuousAt).continuousWithinAt
  · exact ((h' hw hθ).1.differentiableAt.comp w (hd θ w)).differentiableWithinAt
  · exact (h' hw hθ).2.le

/-- The divided difference of `f`, as an integral of its derivative. -/
def divided (f : ℂ → ℂ) (x y : ℂ) : ℂ := ∫ σ in Ioc (0 : ℝ) 1, deriv f (y + σ * (x - y))

/-- The divided difference along two families meeting at one point is tame. -/
theorem tame_divided {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) {X Y : ℂ → ℝ → ℂ}
    (hX : Continuous fun p : ℂ × ℝ => X p.1 p.2) (hY : Continuous fun p : ℂ × ℝ => Y p.1 p.2)
    (dX : ∀ θ, Differentiable ℂ fun w => X w θ) (dY : ∀ θ, Differentiable ℂ fun w => Y w θ)
    (eX : X w₀ θ₀ = a) (eY : Y w₀ θ₀ = a) :
    Tame (fun w θ => divided f (X w θ) (Y w θ)) w₀ θ₀ ∧
      ∀ᶠ p : ℂ × ℝ in 𝓝 (w₀, θ₀),
        f (X p.1 p.2) - f (Y p.1 p.2) =
          (X p.1 p.2 - Y p.1 p.2) * divided f (X p.1 p.2) (Y p.1 p.2) := by
  have hb : ∀ᶠ y in 𝓝 a, ‖deriv f y‖ < ‖deriv f a‖ + 1 :=
    hf.deriv.continuousAt.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨ρ, hρ, hall⟩ := Metric.eventually_nhds_iff_ball.mp (hf.eventually_analyticAt.and hb)
  have hn : ∀ᶠ p : ℂ × ℝ in 𝓝 (w₀, θ₀), X p.1 p.2 ∈ ball a ρ ∧ Y p.1 p.2 ∈ ball a ρ := by
    refine ((hX.tendsto (w₀, θ₀)).eventually ?_).and ((hY.tendsto (w₀, θ₀)).eventually ?_)
    · rw [show X (w₀, θ₀).1 (w₀, θ₀).2 = a from eX]
      exact ball_mem_nhds a hρ
    · rw [show Y (w₀, θ₀).1 (w₀, θ₀).2 = a from eY]
      exact ball_mem_nhds a hρ
  have hseg {x y : ℂ} (hx : x ∈ ball a ρ) (hy : y ∈ ball a ρ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
      y + σ * (x - y) ∈ ball a ρ := by
    have := (convex_ball a ρ) hy hx (sub_nonneg.mpr hσ.2) hσ.1 (by ring)
    convert this using 1
    simp only [Complex.real_smul]
    push_cast
    ring
  constructor
  · obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp hn
    have h' {w : ℂ} {θ : ℝ} (hw : w ∈ ball w₀ r) (hθ : θ ∈ ball θ₀ r) :
        X w θ ∈ ball a ρ ∧ Y w θ ∈ ball a ρ := by
      apply h (w, θ)
      rw [← ball_prod_same]
      exact ⟨hw, hθ⟩
    refine ⟨r, hr, ‖deriv f a‖ + 1, fun w hw => ?_, fun θ hθ => ?_, fun θ hθ w hw => ?_⟩
    · have hcont : ContinuousOn
          (fun p : ℝ × ℝ => deriv f (Y w p.1 + p.2 * (X w p.1 - Y w p.1)))
          (ball θ₀ r ×ˢ Ioc (0 : ℝ) 1) := by
        rintro ⟨θ, σ⟩ ⟨hθ, hσ⟩
        have h1 := (hall _ (hseg (h' hw hθ).1 (h' hw hθ).2 (Ioc_subset_Icc_self hσ))).1
        have cX : Continuous fun p : ℝ × ℝ => X w p.1 :=
          hX.comp (continuous_const.prodMk continuous_fst)
        have cY : Continuous fun p : ℝ × ℝ => Y w p.1 :=
          hY.comp (continuous_const.prodMk continuous_fst)
        have h2 : Continuous fun p : ℝ × ℝ => Y w p.1 + p.2 * (X w p.1 - Y w p.1) :=
          cY.add ((Complex.continuous_ofReal.comp continuous_snd).mul (cX.sub cY))
        exact (ContinuousAt.comp (g := deriv f) (x := (θ, σ)) h1.deriv.continuousAt
          h2.continuousAt).continuousWithinAt
      have hm := hcont.aestronglyMeasurable (μ := volume)
        (measurableSet_ball.prod measurableSet_Ioc)
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm
      exact hm.integral_prod_right'
    · refine differentiableOn_integral (C := ‖deriv f a‖ + 1) (fun w hw => ?_) ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable (fun σ hσ => ?_) measurableSet_Ioc
        have h1 := (hall _ (hseg (h' hw hθ).1 (h' hw hθ).2 (Ioc_subset_Icc_self hσ))).1
        have h2 : Continuous fun σ : ℝ => Y w θ + σ * (X w θ - Y w θ) := by fun_prop
        exact (ContinuousAt.comp (g := deriv f) (x := σ) h1.deriv.continuousAt
          h2.continuousAt).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ w hw
        have h1 := (hall _ (hseg (h' hw hθ).1 (h' hw hθ).2 (Ioc_subset_Icc_self hσ))).1
        have h2 : Differentiable ℂ fun w => Y w θ + σ * (X w θ - Y w θ) :=
          (dY θ).add (((dX θ).sub (dY θ)).const_mul _)
        exact (h1.deriv.differentiableAt.comp w (h2 w)).differentiableWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ w hw
        exact (hall _ (hseg (h' hw hθ).1 (h' hw hθ).2 (Ioc_subset_Icc_self hσ))).2.le
    · have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1)
        (f := fun σ : ℝ => deriv f (Y w θ + σ * (X w θ - Y w θ))) (C := ‖deriv f a‖ + 1)
        (by simp) fun σ hσ =>
          (hall _ (hseg (h' hw hθ).1 (h' hw hθ).2 (Ioc_subset_Icc_self hσ))).2.le
      simpa only [divided, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, mul_one] using this
  · filter_upwards [hn] with p hp
    generalize X p.1 p.2 = x at hp
    generalize Y p.1 p.2 = y at hp
    have hder (σ : ℝ) (hσ : σ ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun σ : ℝ => f (y + σ * (x - y))) (deriv f (y + σ * (x - y)) * (x - y)) σ := by
      rw [uIcc_of_le zero_le_one] at hσ
      have h1 := (hall _ (hseg hp.1 hp.2 hσ)).1.differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun σ : ℝ => y + (σ : ℂ) * (x - y)) (x - y) σ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := σ)).mul_const (x - y)).const_add y
      exact h1.comp σ h2
    have hcont : ContinuousOn (fun σ : ℝ => deriv f (y + σ * (x - y)) * (x - y))
        (uIcc (0 : ℝ) 1) := by
      intro σ hσ
      rw [uIcc_of_le zero_le_one] at hσ
      have h1 := (hall _ (hseg hp.1 hp.2 hσ)).1
      have h2 : Continuous fun σ : ℝ => y + σ * (x - y) := by fun_prop
      exact ((ContinuousAt.comp (g := deriv f) (x := σ) h1.deriv.continuousAt
        h2.continuousAt).mul continuousAt_const).continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le zero_le_one] at h
    rw [mul_comm]
    simpa [divided] using h.symm

/-- The integral of `F w` over an interval is analytic in `w` at `w₀`, for `w` along `l`. -/
def Good (F : ℝ → ℝ → ℂ) (w₀ : ℝ) (l : Filter ℝ) (a b : ℝ) : Prop :=
  ∃ A : ℂ → ℂ, AnalyticAt ℂ A w₀ ∧
    ∀ᶠ w in l, IntervalIntegrable (F w) volume a b ∧ ∫ θ in a..b, F w θ = A w

/-- Local agreement with tame families along a compact interval gives an analytic integral. -/
theorem good_of_tame {F : ℝ → ℝ → ℂ} {w₀ : ℝ} {l : Filter ℝ} (hl : l ≤ 𝓝 w₀) {a b : ℝ}
    (hab : a ≤ b)
    (h : ∀ θ ∈ Icc a b, ∃ T, Tame T w₀ θ ∧ ∀ᶠ p in l ×ˢ 𝓝 θ, F p.1 p.2 = T p.1 p.2) :
    Good F w₀ l a b := by
  have hloc (θ : Icc a b) : ∃ δ > 0, ∀ x ∈ ball θ.1 δ, ∀ y ∈ ball θ.1 δ, x ≤ y →
      Good F w₀ l x y := by
    obtain ⟨T, ⟨r, hr, C, h1, h2, h3⟩, he⟩ := h θ.1 θ.2
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.mp he
    obtain ⟨ε, hε, hεq⟩ := Metric.eventually_nhds_iff_ball.mp hq
    refine ⟨min r ε, lt_min hr hε, fun x hx y hy hxy => ?_⟩
    have hsub : Ioc x y ⊆ ball θ.1 (min r ε) := by
      rw [Real.ball_eq_Ioo] at hx hy ⊢
      exact fun z hz => ⟨hx.1.trans hz.1, hz.2.trans_lt hy.2⟩
    have hsr := hsub.trans (ball_subset_ball (min_le_left r ε))
    have hsε := hsub.trans (ball_subset_ball (min_le_right r ε))
    have hm (w : ℂ) (hw : w ∈ ball (w₀ : ℂ) r) :
        AEStronglyMeasurable (T w) (volume.restrict (Ioc x y)) :=
      (h1 w hw).mono_measure (Measure.restrict_mono hsr le_rfl)
    have hC : ∀ᵐ θ ∂volume.restrict (Ioc x y), ∀ w ∈ ball (w₀ : ℂ) r, ‖T w θ‖ ≤ C := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ using h3 θ (hsr hθ)
    have hD : DifferentiableOn ℂ (fun w => ∫ θ in Ioc x y, T w θ) (ball (w₀ : ℂ) r) := by
      refine differentiableOn_integral (C := C) hm ?_ hC
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ using h2 θ (hsr hθ)
    refine ⟨_, hD.analyticAt (ball_mem_nhds _ hr), ?_⟩
    have hw : ∀ᶠ w : ℝ in l, (w : ℂ) ∈ ball (w₀ : ℂ) r :=
      hl ((Complex.continuous_ofReal.tendsto w₀).eventually (ball_mem_nhds _ hr))
    filter_upwards [hp, hw] with w hpw hw
    have heq : EqOn (F w) (T w) (Ioc x y) := fun θ hθ => hpq hpw (hεq θ (hsε hθ))
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
      refine (IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioc)
      exact Integrable.of_bound (hm w hw) C (hC.mono fun θ hθ => hθ w hw)
    · rw [intervalIntegral.integral_of_le hxy]
      exact setIntegral_congr_fun measurableSet_Ioc heq
  choose δ hδ hgood using hloc
  obtain ⟨t, ht0, hmono, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun θ : Icc a b => {z : Icc a b | z.1 ∈ ball θ.1 (δ θ)})
    (fun θ => isOpen_ball.preimage continuous_subtype_val)
    (fun θ _ => mem_iUnion.mpr ⟨θ, mem_ball_self (hδ θ)⟩)
  have hstep (n : ℕ) : Good F w₀ l (t 0) (t n) := by
    induction n with
    | zero =>
      exact ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun w =>
        ⟨IntervalIntegrable.refl, intervalIntegral.integral_same⟩⟩
    | succ n ih =>
      obtain ⟨A, hA, eA⟩ := ih
      obtain ⟨i, hi⟩ := hsub n
      have hle : t n ≤ t (n + 1) := hmono n.le_succ
      obtain ⟨B, hB, eB⟩ := hgood i _ (hi ⟨le_rfl, hle⟩) _ (hi ⟨hle, le_rfl⟩) hle
      refine ⟨fun w => A w + B w, hA.add hB, ?_⟩
      filter_upwards [eA, eB] with w h1 h2
      exact ⟨h1.1.trans h2.1, by
        rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2]⟩
  have := hstep m
  rwa [hm m le_rfl, ht0] at this

end HearingTetrahedra.LowContactGerm
