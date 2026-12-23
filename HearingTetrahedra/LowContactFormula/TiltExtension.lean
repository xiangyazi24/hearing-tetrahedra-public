import HearingTetrahedra.LowContactFormula.SeparateAnalytic
import HearingTetrahedra.LowContactGerm.HolomorphicIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Complex arguments of exponential tilts

An exponential tilt of a nonnegative weight by two observables extends to complex parameters.  Its
modulus is at most the value at the real parts, up to an exponential of the squares of the
imaginary parts.  A series of such functions which converges fast enough at real parameters is
analytic.
-/

noncomputable section

open Metric Set MeasureTheory Filter
open scoped Topology

namespace HearingTetrahedra.LowContactFormula

/-- `F` extends the function `f` of two real variables to complex arguments, with growth `P` in
the imaginary directions. -/
structure TwoExtension (P : ℝ) (f : ℝ × ℝ → ℝ) (F : ℂ × ℂ → ℂ) : Prop where
  continuous : Continuous F
  first : ∀ z₂, Differentiable ℂ fun z₁ => F (z₁, z₂)
  second : ∀ z₁, Differentiable ℂ fun z₂ => F (z₁, z₂)
  real : ∀ x y : ℝ, F (x, y) = f (x, y)
  bound : ∀ z : ℂ × ℂ, ‖F z‖ ≤ Real.exp (P * (z.1.im ^ 2 + z.2.im ^ 2)) * f (z.1.re, z.2.re)

/-- A function with an extension of controlled growth is nonnegative. -/
theorem TwoExtension.nonneg {P : ℝ} {f : ℝ × ℝ → ℝ} {F : ℂ × ℂ → ℂ} (h : TwoExtension P f F)
    (x : ℝ × ℝ) : 0 ≤ f x := by
  have h1 := (norm_nonneg _).trans (h.bound (x.1, x.2))
  exact nonneg_of_mul_nonneg_right h1 (Real.exp_pos _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The two-sided weight which dominates all tilts with parameters at most `N`. -/
private def wideWeight (Y₁ Y₂ r : Ω → ℝ) (N : ℝ) (ω : Ω) : ℝ :=
  Real.exp (N * |Y₁ ω| + N * |Y₂ ω|) * r ω

/-- The dominating weight is integrable. -/
private theorem integrable_wideWeight {Y₁ Y₂ r : Ω → ℝ} (h₁ : Measurable Y₁) (h₂ : Measurable Y₂)
    (hr : Measurable r) (hr0 : ∀ ω, 0 ≤ r ω)
    (hint : ∀ x y : ℝ, Integrable (fun ω => Real.exp (x * Y₁ ω + y * Y₂ ω) * r ω) μ) (N : ℝ) :
    Integrable (wideWeight Y₁ Y₂ r N) μ := by
  refine (((hint N N).add (hint N (-N))).add ((hint (-N) N).add (hint (-N) (-N)))).mono'
    (by unfold wideWeight; fun_prop) (Eventually.of_forall fun ω => ?_)
  have e (x y : ℝ) : 0 ≤ Real.exp (x * Y₁ ω + y * Y₂ ω) * r ω :=
    mul_nonneg (Real.exp_pos _).le (hr0 ω)
  rw [wideWeight, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hr0 ω))]
  simp only [Pi.add_apply]
  have e₁ := e N N
  have e₂ := e N (-N)
  have e₃ := e (-N) N
  have e₄ := e (-N) (-N)
  rcases abs_cases (Y₁ ω) with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases abs_cases (Y₂ ω) with ⟨h', -⟩ | ⟨h', -⟩
      <;>
    rw [h, h'] <;> simp only [mul_neg, neg_mul] at e₁ e₂ e₃ e₄ ⊢ <;> linarith

/-- The tilted integral at complex parameters. -/
private def tiltIntegral (μ : Measure Ω) (Y₁ Y₂ r : Ω → ℝ) (z : ℂ × ℂ) : ℂ :=
  ∫ ω, Complex.exp (z.1 * Y₁ ω + z.2 * Y₂ ω) * r ω ∂μ

/-- The bounded integrand after the change of the measure. -/
private def tiltKernel (Y₁ Y₂ : Ω → ℝ) (N : ℝ) (z : ℂ × ℂ) (ω : Ω) : ℂ :=
  Complex.exp (z.1 * Y₁ ω + z.2 * Y₂ ω - (N * |Y₁ ω| + N * |Y₂ ω| : ℝ))

omit [MeasurableSpace Ω] in
/-- The integrand after the change of the measure is bounded by one. -/
private theorem tiltKernel_le (Y₁ Y₂ : Ω → ℝ) {N : ℝ} {z : ℂ × ℂ} (h₁ : ‖z.1‖ ≤ N)
    (h₂ : ‖z.2‖ ≤ N) (ω : Ω) : ‖tiltKernel Y₁ Y₂ N z ω‖ ≤ 1 := by
  have h (z : ℂ) (hz : ‖z‖ ≤ N) (y : ℝ) : z.re * y ≤ N * |y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans hz) (abs_nonneg _)
  rw [tiltKernel, Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  linarith [h z.1 h₁ (Y₁ ω), h z.2 h₂ (Y₂ ω)]

/-- The tilted integral is the integral of the bounded integrand against a finite measure. -/
private theorem exists_tilt_measure {Y₁ Y₂ r : Ω → ℝ} (h₁ : Measurable Y₁) (h₂ : Measurable Y₂)
    (hr : Measurable r) (hr0 : ∀ ω, 0 ≤ r ω)
    (hint : ∀ x y : ℝ, Integrable (fun ω => Real.exp (x * Y₁ ω + y * Y₂ ω) * r ω) μ) (N : ℝ) :
    ∃ ν : Measure Ω, IsFiniteMeasure ν ∧
      ∀ z, tiltIntegral μ Y₁ Y₂ r z = ∫ ω, tiltKernel Y₁ Y₂ N z ω ∂ν := by
  have hG : Measurable (wideWeight Y₁ Y₂ r N) := by
    unfold wideWeight
    fun_prop
  have hG0 (ω) : 0 ≤ wideWeight Y₁ Y₂ r N ω := mul_nonneg (Real.exp_pos _).le (hr0 ω)
  refine ⟨μ.withDensity fun ω => ENNReal.ofReal (wideWeight Y₁ Y₂ r N ω),
    isFiniteMeasure_withDensity_ofReal (integrable_wideWeight h₁ h₂ hr hr0 hint N).2, fun z => ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hG.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), tiltIntegral]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (hG0 ω), Complex.real_smul, wideWeight, tiltKernel, Complex.exp_sub,
    Complex.ofReal_mul, Complex.ofReal_exp]
  have := Complex.exp_ne_zero ((N * |Y₁ ω| + N * |Y₂ ω| : ℝ) : ℂ)
  field_simp

/-- The integrand after the change of the measure is measurable. -/
private theorem measurable_tiltKernel {Y₁ Y₂ : Ω → ℝ} (h₁ : Measurable Y₁) (h₂ : Measurable Y₂)
    (N : ℝ) (z : ℂ × ℂ) : Measurable (tiltKernel Y₁ Y₂ N z) := by
  unfold tiltKernel
  fun_prop

/-- **Extension of an exponential tilt.** -/
theorem exists_tilt_extension {Y₁ Y₂ r : Ω → ℝ} (h₁ : Measurable Y₁) (h₂ : Measurable Y₂)
    (hr : Measurable r) (hr0 : ∀ ω, 0 ≤ r ω)
    (hint : ∀ x y : ℝ, Integrable (fun ω => Real.exp (x * Y₁ ω + y * Y₂ ω) * r ω) μ) (P : ℝ) :
    ∃ F, TwoExtension P (fun x => Real.exp (-(P * (x.1 ^ 2 + x.2 ^ 2))) *
      ∫ ω, Real.exp (x.1 * Y₁ ω + x.2 * Y₂ ω) * r ω ∂μ) F := by
  have hI1 (z₂ : ℂ) : Differentiable ℂ fun z₁ => tiltIntegral μ Y₁ Y₂ r (z₁, z₂) := fun z₁ => by
    set N := ‖z₁‖ + ‖z₂‖ + 1
    obtain ⟨ν, hν, h⟩ := exists_tilt_measure h₁ h₂ hr hr0 hint N
    simp only [h]
    have hd := LowContactGerm.differentiableOn_integral (μ := ν) (w₀ := 0) (r := N) (C := 1)
      (F := fun z₁ ω => tiltKernel Y₁ Y₂ N (z₁, z₂) ω)
      (fun z _ => (measurable_tiltKernel h₁ h₂ N _).aestronglyMeasurable)
      (Eventually.of_forall fun ω => by unfold tiltKernel; fun_prop)
      (Eventually.of_forall fun ω z hz => tiltKernel_le Y₁ Y₂ (mem_ball_zero_iff.mp hz).le
        (by simp only [N]; linarith [norm_nonneg z₁]) ω)
    exact (hd z₁ (by rw [mem_ball_zero_iff]; simp only [N]; linarith [norm_nonneg z₂]))
      |>.differentiableAt (isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff]; simp only [N]; linarith [norm_nonneg z₂]))
  have hI2 (z₁ : ℂ) : Differentiable ℂ fun z₂ => tiltIntegral μ Y₁ Y₂ r (z₁, z₂) := fun z₂ => by
    set N := ‖z₁‖ + ‖z₂‖ + 1
    obtain ⟨ν, hν, h⟩ := exists_tilt_measure h₁ h₂ hr hr0 hint N
    simp only [h]
    have hd := LowContactGerm.differentiableOn_integral (μ := ν) (w₀ := 0) (r := N) (C := 1)
      (F := fun z₂ ω => tiltKernel Y₁ Y₂ N (z₁, z₂) ω)
      (fun z _ => (measurable_tiltKernel h₁ h₂ N _).aestronglyMeasurable)
      (Eventually.of_forall fun ω => by unfold tiltKernel; fun_prop)
      (Eventually.of_forall fun ω z hz => tiltKernel_le Y₁ Y₂
        (by simp only [N]; linarith [norm_nonneg z₂]) (mem_ball_zero_iff.mp hz).le ω)
    exact (hd z₂ (by rw [mem_ball_zero_iff]; simp only [N]; linarith [norm_nonneg z₁]))
      |>.differentiableAt (isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff]; simp only [N]; linarith [norm_nonneg z₁]))
  have hIc : Continuous (tiltIntegral μ Y₁ Y₂ r) := continuous_iff_continuousAt.mpr fun z => by
    set N := ‖z‖ + 1
    obtain ⟨ν, hν, h⟩ := exists_tilt_measure h₁ h₂ hr hr0 hint N
    rw [funext h]
    refine continuousAt_of_dominated (bound := fun _ => 1)
      (Eventually.of_forall fun z => (measurable_tiltKernel h₁ h₂ N z).aestronglyMeasurable) ?_
      (integrable_const _) (Eventually.of_forall fun ω => by unfold tiltKernel; fun_prop)
    filter_upwards [ball_mem_nhds z one_pos] with y hy
    have h3 : ‖y‖ ≤ N := by
      have h4 := norm_le_norm_add_norm_sub' y z
      rw [mem_ball, dist_eq_norm] at hy
      simp only [N]
      linarith
    exact Eventually.of_forall fun ω =>
      tiltKernel_le Y₁ Y₂ ((norm_fst_le y).trans h3) ((norm_snd_le y).trans h3) ω
  refine ⟨fun z => Complex.exp (-(P * (z.1 ^ 2 + z.2 ^ 2))) * tiltIntegral μ Y₁ Y₂ r z,
    ⟨by fun_prop, fun z₂ => ?_, fun z₁ => ?_, fun x y => ?_, fun z => ?_⟩⟩
  · exact Differentiable.mul (by fun_prop) (hI1 z₂)
  · exact Differentiable.mul (by fun_prop) (hI2 z₁)
  · rw [tiltIntegral, Complex.ofReal_mul, ← integral_complex_ofReal]
    push_cast
    rfl
  · rw [norm_mul, Complex.norm_exp]
    have e : (-(P * (z.1 ^ 2 + z.2 ^ 2)) : ℂ).re =
        P * (z.1.im ^ 2 + z.2.im ^ 2) + -(P * (z.1.re ^ 2 + z.2.re ^ 2)) := by
      simp only [pow_two, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [e, Real.exp_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      (Real.exp_pos _).le
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (hr0 ω)]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]

/-- **A fast series of extensions is analytic.** -/
theorem analyticAt_extension_series {ι : Type*} {f : ι → ℝ × ℝ → ℝ} {F : ι → ℂ × ℂ → ℂ}
    {P : ι → ℝ} (hF : ∀ i, TwoExtension (P i) (f i) (F i)) (hP : ∀ i, 0 ≤ P i) {c : ι → ℝ}
    (hc : ∀ i, |c i| ≤ 1) {p : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) {u : ι → ℝ}
    (hu : ∀ i x y, c i ≠ 0 → |x - p.1| ≤ δ → |y - p.2| ≤ δ → f i (x, y) ≤ u i)
    (hu0 : ∀ i, 0 ≤ u i) (hs : Summable fun i => Real.exp (P i * (2 * δ ^ 2)) * u i) :
    AnalyticAt ℂ (fun z => ∑' i, (c i : ℂ) * F i z) (p.1, p.2) ∧
      ∀ x y : ℝ, |x - p.1| ≤ δ → |y - p.2| ≤ δ → Summable (fun i => c i * f i (x, y)) ∧
        ∑' i, (c i : ℂ) * F i (x, y) = ((∑' i, c i * f i (x, y) : ℝ) : ℂ) := by
  have hre {z : ℂ} {a : ℝ} (hz : z ∈ closedBall (a : ℂ) δ) : |z.re - a| ≤ δ ∧ z.im ^ 2 ≤ δ ^ 2 := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := (Complex.abs_re_le_norm (z - a)).trans hz
    have h2 := (Complex.abs_im_le_norm (z - a)).trans hz
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
    exact ⟨h1, sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2⟩
  have hb (i : ι) (z : ℂ × ℂ) (h1 : z.1 ∈ closedBall (p.1 : ℂ) δ)
      (h2 : z.2 ∈ closedBall (p.2 : ℂ) δ) :
      ‖(c i : ℂ) * F i z‖ ≤ Real.exp (P i * (2 * δ ^ 2)) * u i := by
    rcases eq_or_ne (c i) 0 with h0 | h0
    · rw [h0, Complex.ofReal_zero, zero_mul, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (hu0 i)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (((hF i).bound z).trans ?_)
    obtain ⟨r1, i1⟩ := hre h1
    obtain ⟨r2, i2⟩ := hre h2
    refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (hP i)))
      (hu i _ _ h0 r1 r2) ((hF i).nonneg _) (Real.exp_pos _).le
    linarith
  constructor
  · refine (analyticAt_of_separate hδ (c := ((p.1 : ℂ), (p.2 : ℂ))) ?_ (fun z₂ hz₂ => ?_)
      fun z₁ hz₁ => ?_).1
    · exact continuousOn_tsum (fun i => (continuous_const.mul (hF i).continuous).continuousOn) hs
        fun i z hz => hb i z hz.1 hz.2
    · exact Complex.differentiableOn_tsum_of_summable_norm hs
        (fun i => (((hF i).first z₂).const_mul _).differentiableOn) isOpen_ball
        fun i z hz => hb i (z, z₂) (ball_subset_closedBall hz) hz₂
    · exact Complex.differentiableOn_tsum_of_summable_norm hs
        (fun i => (((hF i).second z₁).const_mul _).differentiableOn) isOpen_ball
        fun i z hz => hb i (z₁, z) hz₁ (ball_subset_closedBall hz)
  · intro x y hx hy
    have hm {a b : ℝ} (h : |a - b| ≤ δ) : (a : ℂ) ∈ closedBall (b : ℂ) δ := by
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact h
    have he (i : ι) : (c i : ℂ) * F i (x, y) = ((c i * f i (x, y) : ℝ) : ℂ) := by
      rw [(hF i).real, Complex.ofReal_mul]
    refine ⟨Summable.of_norm_bounded hs fun i => ?_, ?_⟩
    · have h := hb i (x, y) (hm hx) (hm hy)
      rwa [he, Complex.norm_real] at h
    · rw [tsum_congr he, Complex.ofReal_tsum]

end HearingTetrahedra.LowContactFormula
