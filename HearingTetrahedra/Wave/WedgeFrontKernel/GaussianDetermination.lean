import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Gaussians determine a spectral integral

Two spectral integrals that agree on all Gaussians in the frequency agree on all continuous even
functions that vanish at infinity and are integrable for both. In the variable `exp (-λ²)` this
is the approximation theorem of Weierstrass.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- A function of the frequency, read in the variable `exp (-λ²)`. -/
def gaussianPullback (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else h (Real.sqrt (-Real.log y))

/-- The pullback at a Gaussian returns the function. -/
theorem gaussianPullback_exp {h : ℝ → ℝ} (hev : ∀ x, h (-x) = h x) (x : ℝ) :
    gaussianPullback h (Real.exp (-x ^ 2)) = h x := by
  rw [gaussianPullback, if_neg (not_le.mpr (Real.exp_pos _)), Real.log_exp, neg_neg,
    Real.sqrt_sq_eq_abs]
  rcases abs_choice x with h1 | h1 <;> rw [h1]
  exact hev x

/-- The pullback is continuous on the unit interval. -/
theorem continuousOn_gaussianPullback {h : ℝ → ℝ} (hc : Continuous h)
    (h0 : Tendsto h atTop (𝓝 0)) : ContinuousOn (gaussianPullback h) (Icc 0 1) := by
  intro y hy
  rcases hy.1.eq_or_lt with rfl | hy0
  · have hv : gaussianPullback h 0 = 0 := by simp [gaussianPullback]
    rw [ContinuousWithinAt, hv]
    have h1 : Tendsto (fun y => h (Real.sqrt (-Real.log y))) (𝓝[>] 0) (𝓝 0) := by
      refine h0.comp (Real.tendsto_sqrt_atTop.comp ?_)
      exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have h2 : Tendsto (gaussianPullback h) (𝓝[>] 0) (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy'
      rw [gaussianPullback, if_neg (not_le.mpr hy')]
    have h3 : Tendsto (gaussianPullback h) (𝓝[≥] 0) (𝓝 0) := by
      rw [← Ioi_insert, nhdsWithin_insert, tendsto_sup]
      exact ⟨by rw [tendsto_pure_left]; intro s hs; rw [hv]; exact mem_of_mem_nhds hs, h2⟩
    exact h3.mono_left (nhdsWithin_mono _ Icc_subset_Ici_self)
  · have h1 : ContinuousAt (fun y => h (Real.sqrt (-Real.log y))) y :=
      hc.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp
        (Real.continuousAt_log hy0.ne').neg)
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hy0] with y hy'
    rw [gaussianPullback, if_neg (not_le.mpr hy')]

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {l : α → ℝ} {m : β → ℝ} {A : α → ℂ} {B : β → ℂ}

/-- A polynomial in a Gaussian, times a Gaussian. -/
theorem integral_polynomial_gaussian (hA : ∀ t : ℝ, 0 < t →
      Integrable (fun a => (Real.exp (-t * l a ^ 2) : ℂ) * A a) μ) {δ : ℝ} (hδ : 0 < δ)
    (p : Polynomial ℝ) :
    Integrable (fun a => ((p.eval (Real.exp (-l a ^ 2)) * Real.exp (-δ * l a ^ 2) : ℝ) : ℂ) *
        A a) μ ∧
      ∫ a, ((p.eval (Real.exp (-l a ^ 2)) * Real.exp (-δ * l a ^ 2) : ℝ) : ℂ) * A a ∂μ =
        ∑ n ∈ Finset.range (p.natDegree + 1), (p.coeff n : ℂ) *
          ∫ a, (Real.exp (-(δ + n) * l a ^ 2) : ℂ) * A a ∂μ := by
  have h1 (a : α) : ((p.eval (Real.exp (-l a ^ 2)) * Real.exp (-δ * l a ^ 2) : ℝ) : ℂ) * A a =
      ∑ n ∈ Finset.range (p.natDegree + 1), (p.coeff n : ℂ) *
        ((Real.exp (-(δ + n) * l a ^ 2) : ℂ) * A a) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Real.exp_nat_mul, mul_assoc (p.coeff n), ← Real.exp_add, Complex.ofReal_mul, mul_assoc]
    congr 4
    ring
  have h2 (n : ℕ) : Integrable (fun a => (p.coeff n : ℂ) *
      ((Real.exp (-(δ + n) * l a ^ 2) : ℂ) * A a)) μ :=
    (hA _ (by positivity)).const_mul _
  simp only [h1]
  refine ⟨integrable_finsetSum _ fun n _ => h2 n, ?_⟩
  rw [integral_finsetSum _ fun n _ => h2 n]
  simp only [integral_const_mul]

/-- Integrability of a bounded function of the frequency under a Gaussian. -/
theorem integrable_bounded_gaussian (hl : Measurable l) (hA : ∀ t : ℝ, 0 < t →
      Integrable (fun a => (Real.exp (-t * l a ^ 2) : ℂ) * A a) μ) {δ : ℝ} (hδ : 0 < δ)
    {h : ℝ → ℝ} (hc : Continuous h) {M : ℝ} (hM : ∀ x, |h x| ≤ M) :
    Integrable (fun a => ((h (l a) * Real.exp (-δ * l a ^ 2) : ℝ) : ℂ) * A a) μ := by
  have h1 := (hA δ hδ).bdd_mul (c := M)
    (Complex.continuous_ofReal.measurable.comp (hc.measurable.comp hl)).aestronglyMeasurable
    (ae_of_all _ fun a => by simpa using hM (l a))
  refine h1.congr (ae_of_all _ fun a => ?_)
  simp only [Function.comp_apply, Complex.ofReal_mul, mul_assoc]

/-- The difference to a polynomial approximation. -/
theorem norm_sub_polynomial_le (hl : Measurable l) (hA : ∀ t : ℝ, 0 < t →
      Integrable (fun a => (Real.exp (-t * l a ^ 2) : ℂ) * A a) μ) {δ : ℝ} (hδ : 0 < δ)
    {h : ℝ → ℝ} (hc : Continuous h) (hev : ∀ x, h (-x) = h x) {M : ℝ} (hM : ∀ x, |h x| ≤ M)
    {e : ℝ} {p : Polynomial ℝ}
    (hp : ∀ y ∈ Icc (0 : ℝ) 1, |p.eval y - gaussianPullback h y| < e) :
    ‖(∫ a, ((h (l a) * Real.exp (-δ * l a ^ 2) : ℝ) : ℂ) * A a ∂μ) -
        ∫ a, ((p.eval (Real.exp (-l a ^ 2)) * Real.exp (-δ * l a ^ 2) : ℝ) : ℂ) * A a ∂μ‖ ≤
      e * ∫ a, ‖(Real.exp (-δ * l a ^ 2) : ℂ) * A a‖ ∂μ := by
  rw [← integral_sub (integrable_bounded_gaussian hl hA hδ hc hM)
    (integral_polynomial_gaussian hA hδ p).1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hA δ hδ).norm.const_mul e) (ae_of_all _ fun a => ?_)
  have h1 := hp (Real.exp (-l a ^ 2)) ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (l a)])⟩
  rw [gaussianPullback_exp hev, abs_sub_comm] at h1
  have h2 : ((h (l a) * Real.exp (-δ * l a ^ 2) : ℝ) : ℂ) * A a -
      ((p.eval (Real.exp (-l a ^ 2)) * Real.exp (-δ * l a ^ 2) : ℝ) : ℂ) * A a =
      ((h (l a) - p.eval (Real.exp (-l a ^ 2)) : ℝ) : ℂ) *
        ((Real.exp (-δ * l a ^ 2) : ℂ) * A a) := by
    push_cast
    ring
  rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)

/-- Agreement on Gaussians gives agreement on damped functions. -/
theorem integral_damped_eq (hl : Measurable l) (hm : Measurable m)
    (hA : ∀ t : ℝ, 0 < t → Integrable (fun a => (Real.exp (-t * l a ^ 2) : ℂ) * A a) μ)
    (hB : ∀ t : ℝ, 0 < t → Integrable (fun b => (Real.exp (-t * m b ^ 2) : ℂ) * B b) ν)
    (heq : ∀ t : ℝ, 0 < t → ∫ a, (Real.exp (-t * l a ^ 2) : ℂ) * A a ∂μ =
      ∫ b, (Real.exp (-t * m b ^ 2) : ℂ) * B b ∂ν)
    {h : ℝ → ℝ} (hc : Continuous h) (hev : ∀ x, h (-x) = h x) (h0 : Tendsto h atTop (𝓝 0))
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∫ a, ((h (l a) * Real.exp (-δ * l a ^ 2) : ℝ) : ℂ) * A a ∂μ =
      ∫ b, ((h (m b) * Real.exp (-δ * m b ^ 2) : ℝ) : ℂ) * B b ∂ν := by
  let S := (∫ a, ‖(Real.exp (-δ * l a ^ 2) : ℂ) * A a‖ ∂μ) +
    ∫ b, ‖(Real.exp (-δ * m b ^ 2) : ℂ) * B b‖ ∂ν
  have hS : 0 ≤ S := add_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (gaussianPullback h)
    (continuousOn_gaussianPullback hc h0) (e / (S + 1)) (by positivity)
  have h1 := norm_sub_polynomial_le hl hA hδ hc hev hM hp
  have h2 := norm_sub_polynomial_le hm hB hδ hc hev hM hp
  have h3 : ∫ a, ((p.eval (Real.exp (-l a ^ 2)) * Real.exp (-δ * l a ^ 2) : ℝ) : ℂ) * A a ∂μ =
      ∫ b, ((p.eval (Real.exp (-m b ^ 2)) * Real.exp (-δ * m b ^ 2) : ℝ) : ℂ) * B b ∂ν := by
    rw [(integral_polynomial_gaussian hA hδ p).2, (integral_polynomial_gaussian hB hδ p).2]
    exact Finset.sum_congr rfl fun n _ => by rw [heq _ (by positivity)]
  rw [h3] at h1
  have h4 := norm_sub_le_norm_sub_add_norm_sub
    (∫ a, ((h (l a) * Real.exp (-δ * l a ^ 2) : ℝ) : ℂ) * A a ∂μ)
    (∫ b, ((p.eval (Real.exp (-m b ^ 2)) * Real.exp (-δ * m b ^ 2) : ℝ) : ℂ) * B b ∂ν)
    (∫ b, ((h (m b) * Real.exp (-δ * m b ^ 2) : ℝ) : ℂ) * B b ∂ν)
  rw [norm_sub_rev (∫ b, ((h (m b) * Real.exp (-δ * m b ^ 2) : ℝ) : ℂ) * B b ∂ν)] at h2
  have h5 : e / (S + 1) * S ≤ e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h6 : e / (S + 1) * S = e / (S + 1) * (∫ a, ‖(Real.exp (-δ * l a ^ 2) : ℂ) * A a‖ ∂μ) +
      e / (S + 1) * ∫ b, ‖(Real.exp (-δ * m b ^ 2) : ℂ) * B b‖ ∂ν := mul_add _ _ _
  linarith

/-- Removal of the damping. -/
theorem tendsto_damped (hl : Measurable l) {h : ℝ → ℝ}
    (hA : Integrable (fun a => (h (l a) : ℂ) * A a) μ) :
    Tendsto (fun n : ℕ => ∫ a, ((h (l a) * Real.exp (-(1 / ((n : ℝ) + 1)) * l a ^ 2) : ℝ) : ℂ) *
      A a ∂μ) atTop (𝓝 (∫ a, (h (l a) : ℂ) * A a ∂μ)) := by
  have he (n : ℕ) (a : α) :
      ((h (l a) * Real.exp (-(1 / ((n : ℝ) + 1)) * l a ^ 2) : ℝ) : ℂ) * A a =
        (Real.exp (-(1 / ((n : ℝ) + 1)) * l a ^ 2) : ℂ) * ((h (l a) : ℂ) * A a) := by
    push_cast
    ring
  simp only [he]
  refine tendsto_integral_of_dominated_convergence (fun a => ‖(h (l a) : ℂ) * A a‖)
    (fun n => ?_) hA.norm (fun n => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
  · refine AEStronglyMeasurable.mul ?_ hA.aestronglyMeasurable
    exact (Complex.continuous_ofReal.measurable.comp (Real.measurable_exp.comp
      ((hl.pow_const 2).const_mul _))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    rw [neg_mul]
    exact neg_nonpos.mpr (by positivity)
  · have h1 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1)) * l a ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.mul_const (l a ^ 2)
    have h2 := (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto 0).comp h1)
    simpa using h2.mul_const ((h (l a) : ℂ) * A a)

/-- Agreement on Gaussians gives agreement on continuous even functions that vanish at
infinity and are integrable for both spectral integrals. -/
theorem integral_eq_of_gaussian (hl : Measurable l) (hm : Measurable m)
    (hA : ∀ t : ℝ, 0 < t → Integrable (fun a => (Real.exp (-t * l a ^ 2) : ℂ) * A a) μ)
    (hB : ∀ t : ℝ, 0 < t → Integrable (fun b => (Real.exp (-t * m b ^ 2) : ℂ) * B b) ν)
    (heq : ∀ t : ℝ, 0 < t → ∫ a, (Real.exp (-t * l a ^ 2) : ℂ) * A a ∂μ =
      ∫ b, (Real.exp (-t * m b ^ 2) : ℂ) * B b ∂ν)
    {h : ℝ → ℝ} (hc : Continuous h) (hev : ∀ x, h (-x) = h x) (h0 : Tendsto h atTop (𝓝 0))
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) (hhA : Integrable (fun a => (h (l a) : ℂ) * A a) μ)
    (hhB : Integrable (fun b => (h (m b) : ℂ) * B b) ν) :
    ∫ a, (h (l a) : ℂ) * A a ∂μ = ∫ b, (h (m b) : ℂ) * B b ∂ν := by
  refine tendsto_nhds_unique (tendsto_damped hl hhA) ?_
  refine (tendsto_damped hm hhB).congr fun n => ?_
  exact (integral_damped_eq hl hm hA hB heq hc hev h0 hM (by positivity)).symm

/-- A real component of a complex function of the frequency keeps integrability. -/
theorem integrable_component {h : ℝ → ℂ} (hc : Continuous h) {γ : Type*} [MeasurableSpace γ]
    {κ : Measure γ}
    {f : γ → ℝ} {C : γ → ℂ}
    (hf : Measurable f) (hC : AEStronglyMeasurable C κ)
    (hi : Integrable (fun c => h (f c) * C c) κ) {q : ℂ → ℝ} (hq : Continuous q)
    (hle : ∀ z, |q z| ≤ ‖z‖) : Integrable (fun c => ((q (h (f c)) : ℝ) : ℂ) * C c) κ := by
  refine hi.mono ?_ (ae_of_all _ fun c => ?_)
  · exact (Complex.continuous_ofReal.measurable.comp ((hq.comp hc).measurable.comp
      hf)).aestronglyMeasurable.mul hC
  · rw [norm_mul, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hle _) (norm_nonneg _)

/-- A factor under a Gaussian is measurable. -/
theorem aestronglyMeasurable_factor {γ : Type*} [MeasurableSpace γ] {κ : Measure γ}
    {f : γ → ℝ} {C : γ → ℂ}
    (hf : Measurable f)
    (hi : Integrable (fun c => (Real.exp (-1 * f c ^ 2) : ℂ) * C c) κ) :
    AEStronglyMeasurable C κ := by
  have h1 : Measurable fun c => (Real.exp (1 * f c ^ 2) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (Real.measurable_exp.comp
      ((hf.pow_const 2).const_mul _))
  refine (h1.aestronglyMeasurable.mul hi.aestronglyMeasurable).congr (ae_of_all _ fun c => ?_)
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, one_mul, neg_one_mul, add_neg_cancel,
    Real.exp_zero, Complex.ofReal_one, one_mul]

/-- A spectral integral in real and imaginary parts of the function. -/
theorem integral_components {h : ℝ → ℂ} {γ : Type*} [MeasurableSpace γ] {κ : Measure γ}
    {f : γ → ℝ} {C : γ → ℂ}
    (h1 : Integrable (fun c => (((h (f c)).re : ℝ) : ℂ) * C c) κ)
    (h2 : Integrable (fun c => (((h (f c)).im : ℝ) : ℂ) * C c) κ) :
    ∫ c, h (f c) * C c ∂κ = (∫ c, (((h (f c)).re : ℝ) : ℂ) * C c ∂κ) +
      Complex.I * ∫ c, (((h (f c)).im : ℝ) : ℂ) * C c ∂κ := by
  rw [← integral_const_mul, ← integral_add h1 (h2.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  beta_reduce
  rw [← mul_assoc, ← add_mul, mul_comm Complex.I, Complex.re_add_im]

/-- The same for complex functions of the frequency. -/
theorem integral_eq_of_gaussian_complex (hl : Measurable l) (hm : Measurable m)
    (hA : ∀ t : ℝ, 0 < t → Integrable (fun a => (Real.exp (-t * l a ^ 2) : ℂ) * A a) μ)
    (hB : ∀ t : ℝ, 0 < t → Integrable (fun b => (Real.exp (-t * m b ^ 2) : ℂ) * B b) ν)
    (heq : ∀ t : ℝ, 0 < t → ∫ a, (Real.exp (-t * l a ^ 2) : ℂ) * A a ∂μ =
      ∫ b, (Real.exp (-t * m b ^ 2) : ℂ) * B b ∂ν)
    {h : ℝ → ℂ} (hc : Continuous h) (hev : ∀ x, h (-x) = h x) (h0 : Tendsto h atTop (𝓝 0))
    {M : ℝ} (hM : ∀ x, ‖h x‖ ≤ M) (hhA : Integrable (fun a => h (l a) * A a) μ)
    (hhB : Integrable (fun b => h (m b) * B b) ν) :
    ∫ a, h (l a) * A a ∂μ = ∫ b, h (m b) * B b ∂ν := by
  have hAm := aestronglyMeasurable_factor hl (hA 1 one_pos)
  have hBm := aestronglyMeasurable_factor hm (hB 1 one_pos)
  have hr1 := integrable_component hc hl hAm hhA Complex.continuous_re Complex.abs_re_le_norm
  have hr2 := integrable_component hc hm hBm hhB Complex.continuous_re Complex.abs_re_le_norm
  have hi1 := integrable_component hc hl hAm hhA Complex.continuous_im Complex.abs_im_le_norm
  have hi2 := integrable_component hc hm hBm hhB Complex.continuous_im Complex.abs_im_le_norm
  rw [integral_components hr1 hi1, integral_components hr2 hi2]
  congr 1
  · exact integral_eq_of_gaussian (h := fun x => (h x).re) hl hm hA hB heq
      (Complex.continuous_re.comp hc) (fun x => by rw [hev])
      (by simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp h0)
      (fun x => (Complex.abs_re_le_norm _).trans (hM x)) hr1 hr2
  · congr 1
    exact integral_eq_of_gaussian (h := fun x => (h x).im) hl hm hA hB heq
      (Complex.continuous_im.comp hc) (fun x => by rw [hev])
      (by simpa [Function.comp_def] using (Complex.continuous_im.tendsto 0).comp h0)
      (fun x => (Complex.abs_im_le_norm _).trans (hM x)) hi1 hi2

end HearingTetrahedra.Wave.WedgeFrontKernel
