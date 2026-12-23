import HearingTetrahedra.LowContactGerm.EvenAnalytic
import HearingTetrahedra.LowContactGerm.HolomorphicIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Circle means of functions with poles on tangent lines

Let `F w θ` be a function on the circles of radius `w < d` which has, at the
circle of radius `d`, simple poles along finitely many tangent lines with
numerators `e i`. The integral of `F w` over the circle is the sum of the even
parts of the numerators at `±√(w² - d²)`, times `2π / √(d² - w²)`, and of a
function which is analytic at `w = d`.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open Filter MeasureTheory Metric Set
open scoped Topology Real

/-- The integral of the elementary pole over the circle. -/
private theorem integral_pole_zero {d w : ℝ} (hw : 0 < w) (hwd : w < d) :
    ∫ θ in (0 : ℝ)..2 * π, (d - w * Real.cos θ)⁻¹ = 2 * π / √(d ^ 2 - w ^ 2) := by
  obtain ⟨q, hq⟩ : ∃ q, q = √(d ^ 2 - w ^ 2) := ⟨_, rfl⟩
  have hpos : 0 < d ^ 2 - w ^ 2 := by nlinarith
  have hq0 : 0 < q := hq ▸ Real.sqrt_pos.mpr hpos
  have hq2 : q ^ 2 = d ^ 2 - w ^ 2 := by rw [hq, Real.sq_sqrt hpos.le]
  have hqd : q < d := by nlinarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (d - q) / w := ⟨_, rfl⟩
  have hρw : ρ * w = d - q := by rw [hρ, div_mul_cancel₀ _ hw.ne']
  have hρ0 : 0 < ρ := hρ ▸ div_pos (by linarith) hw
  have hρ1 : ρ < 1 := by
    rw [hρ, div_lt_one hw]
    nlinarith
  have hball : (ρ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    exact hρ1
  have h := circleIntegral.integral_sub_inv_of_mem_ball hball
  unfold circleIntegral at h
  simp only [deriv_circleMap, smul_eq_mul] at h
  have hne (θ : ℝ) : circleMap 0 1 θ - ρ ≠ 0 := by
    intro h0
    have h1 := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_circleMap_zero, abs_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at h1
    linarith
  have hcont : Continuous fun θ : ℝ => circleMap 0 1 θ * (circleMap 0 1 θ - ρ)⁻¹ :=
    (continuous_circleMap 0 1).mul (((continuous_circleMap 0 1).sub continuous_const).inv₀ hne)
  have h2 : ∫ θ in (0 : ℝ)..2 * π, circleMap 0 1 θ * (circleMap 0 1 θ - ρ)⁻¹ = 2 * π := by
    have h3 : (∫ θ in (0 : ℝ)..2 * π, circleMap 0 1 θ * (circleMap 0 1 θ - ρ)⁻¹) * Complex.I =
        2 * π * Complex.I := by
      rw [← intervalIntegral.integral_mul_const, ← h]
      apply intervalIntegral.integral_congr
      intro θ _
      ring
    exact mul_right_cancel₀ Complex.I_ne_zero h3
  have h4 := Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (2 * π))
  rw [h2] at h4
  have h5 (θ : ℝ) : q * (d - w * Real.cos θ)⁻¹ =
      2 * Complex.reCLM (circleMap 0 1 θ * (circleMap 0 1 θ - ρ)⁻¹) - 1 := by
    have hc := Real.cos_le_one θ
    have hd : 0 < d - w * Real.cos θ := by nlinarith
    have hs := Real.sin_sq_add_cos_sq θ
    have hre : (circleMap 0 1 θ).re = Real.cos θ := by
      simp [circleMap, Complex.exp_re]
    have him : (circleMap 0 1 θ).im = Real.sin θ := by
      simp [circleMap, Complex.exp_im]
    have hn : Complex.normSq (circleMap 0 1 θ - ρ) = 2 * ρ / w * (d - w * Real.cos θ) := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him, Complex.ofReal_re,
        Complex.ofReal_im]
      field_simp
      have : w * ρ ^ 2 - 2 * d * ρ + w = 0 := by
        apply mul_left_cancel₀ hw.ne'
        have : w * (w * ρ ^ 2 - 2 * d * ρ + w) = (ρ * w) ^ 2 - 2 * d * (ρ * w) + w ^ 2 := by ring
        rw [this, hρw]
        nlinarith
      nlinarith
    rw [Complex.reCLM_apply, Complex.mul_re, Complex.inv_re, Complex.inv_im, hn, Complex.sub_re,
      Complex.sub_im, hre, him, Complex.ofReal_re, Complex.ofReal_im]
    have hq3 : q = d - ρ * w := by linarith
    rw [hq3]
    field_simp
    nlinarith
  have h6 : q * ∫ θ in (0 : ℝ)..2 * π, (d - w * Real.cos θ)⁻¹ = 2 * π := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [h5]
    have hi : IntervalIntegrable
        (fun θ : ℝ => Complex.reCLM (circleMap 0 1 θ * (circleMap 0 1 θ - ρ)⁻¹)) volume 0 (2 * π) :=
      (Complex.reCLM.continuous.comp hcont).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hi.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, h4, intervalIntegral.integral_const]
    simp
    ring
  rw [← hq, eq_div_iff hq0.ne', mul_comm]
  exact h6

/-- Integrals over a full turn are invariant under rotation. -/
theorem integral_rotate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : Function.Periodic f (2 * π)) (α : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, f (θ - α) = ∫ θ in (0 : ℝ)..2 * π, f θ := by
  rw [intervalIntegral.integral_comp_sub_right (fun θ => f θ)]
  have := hf.intervalIntegral_add_eq (0 - α) 0
  rwa [zero_add, show 0 - α + 2 * π = 2 * π - α by ring] at this

/-- The integral of the elementary odd pole over the circle vanishes. -/
private theorem integral_odd_zero (d w : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, w * Real.sin θ * (d - w * Real.cos θ)⁻¹ = 0 := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun θ => w * Real.sin θ * (d - w * Real.cos θ)⁻¹) (a := 0) (b := 2 * π) (2 * π)
  simp only [Real.sin_two_pi_sub, Real.cos_two_pi_sub, sub_self, sub_zero, mul_neg, neg_mul,
    intervalIntegral.integral_neg] at h
  linarith

/-- The local model of a pole along a tangent line, as a function on the whole circle. -/
private def model (h k : ℂ → ℂ) (d α : ℝ) (w : ℂ) (θ : ℝ) : ℂ :=
  (h (w ^ 2 - d ^ 2) + w * Real.sin (θ - α) * k (w ^ 2 - d ^ 2)) *
    (d - w * Real.cos (θ - α))⁻¹

/-- The denominator of the model does not vanish on circles inside the tangent line. -/
private theorem denominator_pos {d w : ℝ} (hw : 0 < w) (hwd : w < d) (θ : ℝ) :
    0 < d - w * Real.cos θ := by
  have := Real.cos_le_one θ
  nlinarith

private theorem model_continuous (h k : ℂ → ℂ) {d w : ℝ} (hw : 0 < w) (hwd : w < d) (α : ℝ) :
    Continuous fun θ : ℝ => model h k d α w θ := by
  have hne (θ : ℝ) : ((d : ℂ) - w * (Real.cos (θ - α) : ℝ)) ≠ 0 := by
    have := (denominator_pos hw hwd (θ - α)).ne'
    exact_mod_cast this
  unfold model
  refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) hne)

/-- The integral of the model over the circle. -/
private theorem model_integral (h k : ℂ → ℂ) {d w : ℝ} (hw : 0 < w) (hwd : w < d) (α : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, model h k d α w θ =
      h ((w : ℂ) ^ 2 - d ^ 2) * ((2 * π / √(d ^ 2 - w ^ 2) : ℝ) : ℂ) := by
  have hne (θ : ℝ) : d - w * Real.cos (θ - α) ≠ 0 := (denominator_pos hw hwd (θ - α)).ne'
  have hc1 : Continuous fun θ : ℝ => (((d - w * Real.cos (θ - α))⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) hne)
  have hc2 : Continuous fun θ : ℝ =>
      ((w * Real.sin (θ - α) * (d - w * Real.cos (θ - α))⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) hne))
  have he (θ : ℝ) : model h k d α w θ =
      h ((w : ℂ) ^ 2 - d ^ 2) * (((d - w * Real.cos (θ - α))⁻¹ : ℝ) : ℂ) +
        k ((w : ℂ) ^ 2 - d ^ 2) *
          ((w * Real.sin (θ - α) * (d - w * Real.cos (θ - α))⁻¹ : ℝ) : ℂ) := by
    unfold model
    push_cast
    ring
  have i1 : IntervalIntegrable (fun θ : ℝ => h ((w : ℂ) ^ 2 - d ^ 2) *
      (((d - w * Real.cos (θ - α))⁻¹ : ℝ) : ℂ)) volume 0 (2 * π) :=
    (continuous_const.mul hc1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => k ((w : ℂ) ^ 2 - d ^ 2) *
      ((w * Real.sin (θ - α) * (d - w * Real.cos (θ - α))⁻¹ : ℝ) : ℂ)) volume 0 (2 * π) :=
    (continuous_const.mul hc2).intervalIntegrable _ _
  simp only [he]
  rw [intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_rotate (f := fun θ => (d - w * Real.cos θ)⁻¹)
      (fun θ => by simp only [Real.cos_add_two_pi]) α,
    integral_rotate (f := fun θ => w * Real.sin θ * (d - w * Real.cos θ)⁻¹)
      (fun θ => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]) α,
    integral_pole_zero hw hwd, integral_odd_zero]
  simp

/-- Coordinates on the circles are tame. -/
theorem tame_sin (α : ℝ) (w₀ : ℂ) (θ₀ : ℝ) :
    Tame (fun w θ => w * Real.sin (θ - α)) w₀ θ₀ :=
  tame_comp (g := fun z => z) (Φ := fun w θ => w * Real.sin (θ - α)) analyticAt_id
    (by fun_prop) fun θ => by fun_prop

/-- Coordinates on the circles are tame. -/
theorem tame_cos (α : ℝ) (w₀ : ℂ) (θ₀ : ℝ) :
    Tame (fun w θ => w * Real.cos (θ - α)) w₀ θ₀ :=
  tame_comp (g := fun z => z) (Φ := fun w θ => w * Real.cos (θ - α)) analyticAt_id
    (by fun_prop) fun θ => by fun_prop

/-- Away from the point of tangency the model is tame. -/
private theorem model_tame {h k : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hk : AnalyticAt ℂ k 0)
    {d : ℝ} (hd : 0 < d) {α θ₀ : ℝ} (hθ : Real.cos (θ₀ - α) ≠ 1) :
    Tame (model h k d α) d θ₀ := by
  have hsq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
      Tame (fun w _ => f (w ^ 2 - d ^ 2)) (d : ℂ) θ₀ :=
    tame_comp (g := f) (Φ := fun w _ => w ^ 2 - (d : ℂ) ^ 2) (by simpa using hf)
      (by fun_prop) fun θ => by fun_prop
  have hne : (d : ℂ) - d * (Real.cos (θ₀ - α) : ℝ) ≠ 0 := by
    have : d - d * Real.cos (θ₀ - α) ≠ 0 := by
      intro h0
      apply hθ
      apply mul_left_cancel₀ hd.ne'
      linarith
    exact_mod_cast this
  have hinv : Tame (fun w θ => ((d : ℂ) - w * Real.cos (θ - α))⁻¹) (d : ℂ) θ₀ :=
    tame_comp (g := fun z => z⁻¹) (Φ := fun w θ => (d : ℂ) - w * Real.cos (θ - α))
      (analyticAt_inv hne) (by fun_prop) fun θ => by fun_prop
  exact ((hsq hh).add ((tame_sin α _ _).mul (hsq hk))).mul hinv

private theorem cos_eq_one_sub {x y : ℝ} (hx : Real.cos x = 1) (hy : Real.cos y = 1) :
    Real.cos (x - y) = 1 := by
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 : Real.sin x = 0 := by
    rw [hx] at h1
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  rw [Real.cos_sub, hx, hy, h2]
  ring

/-- Near the point of tangency the pole differs from the model by a tame family. -/
private theorem pole_sub_model {e h k : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hk : AnalyticAt ℂ k 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), e z = h (z ^ 2) + z * k (z ^ 2))
    {d α θ₀ : ℝ} (hd : 0 < d) (hθ : Real.cos (θ₀ - α) = 1) :
    ∃ T, Tame T d θ₀ ∧ ∀ᶠ p in 𝓝[<] d ×ˢ 𝓝 θ₀,
      e (p.1 * Real.sin (p.2 - α)) / (d - p.1 * Real.cos (p.2 - α)) -
        model h k d α p.1 p.2 = T p.1 p.2 := by
  have hs : Real.sin (θ₀ - α) = 0 := by
    have := Real.sin_sq_add_cos_sq (θ₀ - α)
    rw [hθ] at this
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have hdiv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) := tame_divided (w₀ := (d : ℂ)) (θ₀ := θ₀) hf
    (X := fun w θ => (w * Real.sin (θ - α)) ^ 2) (Y := fun w _ => w ^ 2 - (d : ℂ) ^ 2)
    (by fun_prop) (by fun_prop) (fun θ => by fun_prop) (fun θ => by fun_prop)
    (by simp [hs]) (by simp)
  obtain ⟨th, eh⟩ := hdiv hh
  obtain ⟨tk, ek⟩ := hdiv hk
  refine ⟨_, ((tame_const (d : ℂ)).add (tame_cos α _ _)).mul
    (th.add ((tame_sin α _ _).mul tk)), ?_⟩
  have hlim : Tendsto (fun p : ℝ × ℝ => ((p.1 : ℂ), p.2)) (𝓝[<] d ×ˢ 𝓝 θ₀) (𝓝 ((d : ℂ), θ₀)) := by
    rw [nhds_prod_eq]
    exact ((Complex.continuous_ofReal.tendsto d).mono_left nhdsWithin_le_nhds).prodMap tendsto_id
  have ht : Tendsto (fun p : ℂ × ℝ => p.1 * Real.sin (p.2 - α)) (𝓝 ((d : ℂ), θ₀)) (𝓝 0) := by
    have : Continuous fun p : ℂ × ℝ => p.1 * (Real.sin (p.2 - α) : ℂ) := by fun_prop
    simpa [hs] using this.tendsto ((d : ℂ), θ₀)
  have hlt : ∀ᶠ p : ℝ × ℝ in 𝓝[<] d ×ˢ 𝓝 θ₀, 0 < p.1 ∧ p.1 < d := by
    have h1 : ∀ᶠ w in 𝓝[<] d, 0 < w ∧ w < d := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hd)] with w h1 h2
      exact ⟨h2, h1⟩
    exact (tendsto_fst (f := 𝓝[<] d) (g := 𝓝 θ₀)).eventually h1
  filter_upwards [hlim.eventually eh, hlim.eventually ek, hlim.eventually (ht.eventually he),
    hlt] with p h1 h2 h3 h4
  have hne : (d : ℂ) - p.1 * (Real.cos (p.2 - α) : ℝ) ≠ 0 := by
    have := (denominator_pos h4.1 h4.2 (p.2 - α)).ne'
    exact_mod_cast this
  have hcirc : ((p.1 : ℂ) * (Real.sin (p.2 - α) : ℝ)) ^ 2 - ((p.1 : ℂ) ^ 2 - d ^ 2) =
      (d - p.1 * (Real.cos (p.2 - α) : ℝ)) * (d + p.1 * (Real.cos (p.2 - α) : ℝ)) := by
    have := Real.sin_sq_add_cos_sq (p.2 - α)
    have h5 : ((Real.sin (p.2 - α) : ℝ) : ℂ) ^ 2 = 1 - ((Real.cos (p.2 - α) : ℝ) : ℂ) ^ 2 := by
      have : Real.sin (p.2 - α) ^ 2 = 1 - Real.cos (p.2 - α) ^ 2 := by linarith
      exact_mod_cast this
    rw [mul_pow, h5]
    ring
  rw [hcirc] at h1 h2
  unfold model
  rw [h3, div_eq_mul_inv, ← sub_mul]
  apply mul_right_cancel₀ hne
  rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
  linear_combination h1 + ((p.1 : ℂ) * (Real.sin (p.2 - α) : ℝ)) * h2

/-- **Circle means with poles on tangent lines.** -/
theorem circle_extraction {ι : Type*} [Fintype ι] {d : ℝ} (hd : 0 < d) {F : ℝ → ℝ → ℂ}
    (α : ι → ℝ) (e : ι → ℂ → ℂ) (he : ∀ i, AnalyticAt ℂ (e i) 0)
    (hsep : ∀ i j, i ≠ j → Real.cos (α i - α j) ≠ 1)
    (hpole : ∀ i θ₀, Real.cos (θ₀ - α i) = 1 → ∃ T, Tame T d θ₀ ∧
      ∀ᶠ p in 𝓝[<] d ×ˢ 𝓝 θ₀, F p.1 p.2 =
        e i (p.1 * Real.sin (p.2 - α i)) / (d - p.1 * Real.cos (p.2 - α i)) + T p.1 p.2)
    (hreg : ∀ θ₀, (∀ i, Real.cos (θ₀ - α i) ≠ 1) → ∃ T, Tame T d θ₀ ∧
      ∀ᶠ p in 𝓝[<] d ×ˢ 𝓝 θ₀, F p.1 p.2 = T p.1 p.2) :
    ∃ (h : ι → ℂ → ℂ) (A : ℂ → ℂ),
      (∀ i, AnalyticAt ℂ (h i) 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), h i (z ^ 2) = (e i z + e i (-z)) / 2) ∧
      AnalyticAt ℂ A d ∧
      ∀ᶠ w : ℝ in 𝓝[<] d, ∫ θ in (0 : ℝ)..2 * π, F w θ =
        ∑ i, h i ((w : ℂ) ^ 2 - d ^ 2) * ((2 * π / √(d ^ 2 - w ^ 2) : ℝ) : ℂ) + A w := by
  classical
  choose h k hh hk _ hhk hev using fun i => exists_even_odd (he i)
  have hgood : Good (fun w θ => F w θ - ∑ i, model (h i) (k i) d (α i) w θ) d (𝓝[<] d)
      0 (2 * π) := by
    refine good_of_tame nhdsWithin_le_nhds (by positivity) fun θ₀ _ => ?_
    by_cases hθ : ∀ i, Real.cos (θ₀ - α i) ≠ 1
    · obtain ⟨T, hT, eT⟩ := hreg θ₀ hθ
      refine ⟨_, hT.sub (tame_sum Finset.univ fun i _ => model_tame (hh i) (hk i) hd (hθ i)), ?_⟩
      filter_upwards [eT] with p hp
      rw [hp]
    · push Not at hθ
      obtain ⟨i, hi⟩ := hθ
      obtain ⟨T, hT, eT⟩ := hpole i θ₀ hi
      obtain ⟨S, hS, eS⟩ := pole_sub_model (hh i) (hk i) (hhk i) hd hi
      refine ⟨_, (hS.add hT).sub (tame_sum (Finset.univ.erase i) fun j hj =>
        model_tame (hh j) (hk j) hd (α := α j) (θ₀ := θ₀) fun h1 => ?_), ?_⟩
      · apply hsep j i (Finset.ne_of_mem_erase hj)
        have := cos_eq_one_sub hi h1
        rwa [show θ₀ - α i - (θ₀ - α j) = α j - α i by ring] at this
      · filter_upwards [eT, eS] with p h1 h2
        rw [h1, ← h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        ring
  obtain ⟨A, hA, eA⟩ := hgood
  refine ⟨h, A, fun i => ⟨hh i, hev i⟩, hA, ?_⟩
  filter_upwards [eA, self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hd)] with w h1 h2 h3
  have hm (i : ι) : IntervalIntegrable (fun θ => model (h i) (k i) d (α i) w θ) volume 0 (2 * π) :=
    (model_continuous _ _ h3 h2 _).intervalIntegrable _ _
  have hsum : IntervalIntegrable (fun θ => ∑ i, model (h i) (k i) d (α i) w θ)
      volume 0 (2 * π) :=
    (continuous_finsetSum _ fun i _ => model_continuous _ _ h3 h2 _).intervalIntegrable _ _
  have hF : F w = fun θ => (∑ i, model (h i) (k i) d (α i) w θ) +
      (F w θ - ∑ i, model (h i) (k i) d (α i) w θ) := by
    funext θ
    ring
  rw [hF, intervalIntegral.integral_add hsum h1.1, h1.2,
    intervalIntegral.integral_finsetSum fun i _ => hm i]
  simp only [model_integral _ _ h3 h2]

end HearingTetrahedra.LowContactGerm
