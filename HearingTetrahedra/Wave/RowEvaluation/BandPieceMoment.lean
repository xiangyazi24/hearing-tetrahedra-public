import HearingTetrahedra.Wave.RowEvaluation.DelaySplit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integration over the frequency normal to a band

The transform of a cutoff that is one near zero has total mass and vanishing higher moments. The
integral of such a kernel against a radial oscillation, in the frequency normal to the band, is the
value of the oscillation at normal frequency zero, up to every power of the frequency in the plane
of the band.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The product of two weights centered at zero and at `k` is small for large `k`. -/
theorem centered_weights_le (k r : ℝ) (N : ℕ) :
    ((1 + r ^ 2) ^ N)⁻¹ * ((1 + (k - r) ^ 2) ^ N)⁻¹ ≤ 2 ^ N * ((1 + k ^ 2) ^ N)⁻¹ := by
  have h1 : 1 + k ^ 2 ≤ 2 * ((1 + r ^ 2) * (1 + (k - r) ^ 2)) := by
    nlinarith [sq_nonneg (k - 2 * r), sq_nonneg (r * (k - r))]
  have h2 := pow_le_pow_left₀ (by positivity) h1 N
  rw [mul_pow, mul_pow] at h2
  rw [← mul_inv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- A kernel on the line with all even moments. The mass is `π` and the higher even moments
vanish. -/
structure FlatKernel (K : ℝ → ℂ) : Prop where
  /-- Continuity. -/
  continuous : Continuous K
  /-- All moments are finite. -/
  integrable : ∀ i : ℕ, Integrable fun x => K x * (x : ℂ) ^ (2 * i)
  /-- The values of the moments. -/
  moment : ∀ i : ℕ, ∫ x, K x * (x : ℂ) ^ (2 * i) = if i = 0 then (Real.pi : ℂ) else 0

/-- The transform of the derivative. -/
theorem timeTransform_deriv {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (hc : HasCompactSupport γ) (τ : ℝ) :
    timeTransform (deriv γ) τ = Complex.I * τ * timeTransform γ τ := by
  have hγ' : ContDiff ℝ ∞ (deriv γ) := hγ.iterate_deriv 1
  have hw : Continuous fun S : ℝ => wave 1 (-(τ * S)) :=
    (contDiff_wave 1).continuous.comp (by fun_prop)
  have hd (S : ℝ) : HasDerivAt (fun S => wave 1 (-(τ * S)) * γ S)
      (wave 1 (-(τ * S)) * deriv γ S - Complex.I * τ * (wave 1 (-(τ * S)) * γ S)) S := by
    have h1 : HasDerivAt (fun S : ℝ => -(τ * S)) (-τ) S := by
      have h0 : HasDerivAt (fun S : ℝ => -τ * S) (-τ * 1) S := (hasDerivAt_id S).const_mul (-τ)
      rw [mul_one] at h0
      exact h0.congr_of_eventuallyEq (.of_forall fun S => (neg_mul τ S).symm)
    have h2 := (hasDerivAt_wave 1 (-(τ * S))).scomp S h1
    refine (h2.mul (hγ.differentiable (by simp) S).hasDerivAt).congr_deriv ?_
    simp only [Function.comp_apply, Complex.real_smul]
    push_cast
    ring
  have i1 : Integrable fun S => wave 1 (-(τ * S)) * deriv γ S :=
    (hw.mul hγ'.continuous).integrable_of_hasCompactSupport hc.deriv.mul_left
  have i2 : Integrable fun S => wave 1 (-(τ * S)) * γ S :=
    (hw.mul hγ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (i1.sub (i2.const_mul _)) i2
  rw [integral_sub i1 (i2.const_mul _), integral_const_mul] at h
  exact sub_eq_zero.mp h

/-- The transform of a cutoff that is one near zero is a flat kernel. -/
theorem flatKernel_transform {ζ : ℝ → ℂ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (h1 : ζ =ᶠ[𝓝 0] 1) : FlatKernel fun x => timeTransform ζ (2 * x) := by
  have hit (n : ℕ) : ContDiff ℝ ∞ (deriv^[n] ζ) ∧ HasCompactSupport (deriv^[n] ζ) ∧
      ∀ τ, timeTransform (deriv^[n] ζ) τ = (Complex.I * τ) ^ n * timeTransform ζ τ := by
    induction n with
    | zero => exact ⟨hζ, hc, fun τ => by simp⟩
    | succ n ih =>
      obtain ⟨a, b, c⟩ := ih
      rw [Function.iterate_succ', Function.comp_apply]
      refine ⟨a.iterate_deriv 1, b.deriv, fun τ => ?_⟩
      rw [timeTransform_deriv a b, c, pow_succ]
      ring
  have hnear (n : ℕ) : deriv^[n + 1] ζ =ᶠ[𝓝 0] 0 := by
    induction n with
    | zero => simpa using h1.deriv
    | succ n ih =>
      rw [Function.iterate_succ', Function.comp_apply]
      simpa using ih.deriv
  have hint {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (hγc : HasCompactSupport γ) :
      Integrable (timeTransform γ) := by
    obtain ⟨A, hA, h⟩ := exists_timeTest_bound hγ hγc
    have h2 : Integrable fun x : ℝ => ((1 + x ^ 2) ^ 3)⁻¹ := by
      refine integrable_inv_one_add_sq.mono' (Continuous.aestronglyMeasurable
        (Continuous.inv₀ (by fun_prop) fun x => by positivity)) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      refine inv_anti₀ (by positivity) (le_self_pow₀ ?_ (by norm_num))
      nlinarith [sq_nonneg x]
    refine (h2.const_mul A).mono' (continuous_timeTransform hγ.continuous hγc).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h3 := h 0 x
    rwa [timeTest_eq, sub_zero, zero_sub, neg_sq] at h3
  have hpow (n : ℕ) (x : ℝ) : timeTransform ζ (2 * x) * (x : ℂ) ^ n =
      (2 * Complex.I)⁻¹ ^ n * timeTransform (deriv^[n] ζ) (2 * x) := by
    rw [(hit n).2.2]
    have h2 : (2 * Complex.I)⁻¹ * (Complex.I * ((2 * x : ℝ) : ℂ)) = x := by
      push_cast
      field_simp
    calc _ = ((2 * Complex.I)⁻¹ * (Complex.I * ((2 * x : ℝ) : ℂ))) ^ n *
            timeTransform ζ (2 * x) := by
          rw [h2, mul_comm]
      _ = _ := by rw [mul_pow, mul_assoc]
  refine ⟨(continuous_timeTransform hζ.continuous hc).comp (by fun_prop), fun i => ?_, fun i => ?_⟩
  · simp only [hpow]
    exact ((hint (hit _).1 (hit _).2.1).comp_mul_left' two_ne_zero).const_mul _
  · simp only [hpow]
    rw [integral_const_mul, Measure.integral_comp_mul_left]
    have h3 := integral_timeTransform (hit (2 * i)).1 (hit (2 * i)).2.1 0
    simp only [wave, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at h3
    rw [h3]
    cases i with
    | zero =>
      rw [if_pos rfl]
      simp only [mul_zero, Function.iterate_zero, id_eq, h1.self_of_nhds, Pi.one_apply, pow_zero,
        mul_one, one_mul, Complex.real_smul]
      rw [abs_of_pos (by norm_num)]
      push_cast
      ring
    | succ i =>
      have h4 : deriv^[2 * (i + 1)] ζ 0 = 0 := (hnear (2 * i + 1)).self_of_nhds
      rw [h4, if_neg (Nat.succ_ne_zero i)]
      simp

/-- An oscillation in the frequency `s` with a negative power of `s`. -/
def radialWave (a : ℕ) (T s : ℝ) : ℂ := wave T (-s) * ((s : ℂ) ^ a)⁻¹

/-- The size of the oscillation. -/
theorem norm_radialWave (a : ℕ) (T : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖radialWave a T s‖ = (s ^ a)⁻¹ := by
  rw [radialWave, norm_mul, norm_wave, one_mul, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hs.le]

/-- The derivative of the oscillation. -/
theorem hasDerivAt_radialWave (a : ℕ) (T : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (radialWave a T)
      (-(Complex.I * T) * radialWave a T s - a * radialWave (a + 1) T s) s := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have h1 := (hasDerivAt_wave T (-s)).scomp s (hasDerivAt_id s).neg
  have h0 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ a) ((a : ℂ) * (s : ℂ) ^ (a - 1)) s := by
    have h3 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    exact HasDerivAt.congr_deriv (f := fun s : ℝ => (s : ℂ) ^ a) (h3.pow a) (mul_one _)
  have h2 : HasDerivAt (fun s : ℝ => ((s : ℂ) ^ a)⁻¹)
      (-((a : ℂ) * (s : ℂ) ^ (a - 1)) / ((s : ℂ) ^ a) ^ 2) s := h0.inv (pow_ne_zero a hs')
  refine (h1.mul h2).congr_deriv ?_
  simp only [Function.comp_apply, radialWave, Complex.real_smul]
  push_cast
  cases a with
  | zero => simp
  | succ a =>
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- The radius for the normal frequency `μ x` and the plane frequency `r`. -/
def bandRadius (r μ x : ℝ) : ℝ := Real.sqrt (r ^ 2 + (μ * x) ^ 2)

/-- The radius is at least the plane frequency. -/
theorem le_bandRadius {r : ℝ} (μ x : ℝ) : r ≤ bandRadius r μ x :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (μ * x)])

/-- The radius depends continuously on the normal frequency. -/
theorem continuous_bandRadius (r μ : ℝ) : Continuous (bandRadius r μ) := by
  unfold bandRadius
  fun_prop

/-- The derivative of the radius in the scale of the normal frequency. -/
theorem hasDerivAt_bandRadius {r : ℝ} (hr : 0 < r) (μ x : ℝ) :
    HasDerivAt (fun μ => bandRadius r μ x) (μ * x ^ 2 / bandRadius r μ x) μ := by
  have h1 : HasDerivAt (fun μ : ℝ => r ^ 2 + (μ * x) ^ 2) (2 * (μ * x) * x) μ := by
    have h2 := (((hasDerivAt_id μ).mul_const x).pow 2).const_add (r ^ 2)
    simpa using h2
  have h3 : r ^ 2 + (μ * x) ^ 2 ≠ 0 := by positivity
  refine (h1.sqrt h3).congr_deriv ?_
  unfold bandRadius
  have h4 : Real.sqrt (r ^ 2 + (μ * x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-- The integral over the normal frequency, with a scale `μ`. -/
def normalIntegral (K : ℝ → ℂ) (i a : ℕ) (T r μ : ℝ) : ℂ :=
  ∫ x, K x * (x : ℂ) ^ (2 * i) * radialWave a T (bandRadius r μ x)

private theorem continuousOn_radialWave (a : ℕ) (T : ℝ) :
    ContinuousOn (radialWave a T) (Ioi 0) := fun _ hs =>
  (hasDerivAt_radialWave a T (ne_of_gt hs)).continuousAt.continuousWithinAt

private theorem continuous_normal {r : ℝ} (hr : 0 < r) (a : ℕ) (T μ : ℝ) :
    Continuous fun x => radialWave a T (bandRadius r μ x) :=
  (continuousOn_radialWave a T).comp_continuous (continuous_bandRadius r μ)
    fun x => hr.trans_le (le_bandRadius μ x)

private theorem norm_normal_le {r : ℝ} (hr : 1 ≤ r) (a : ℕ) (T μ x : ℝ) :
    ‖radialWave a T (bandRadius r μ x)‖ ≤ (r ^ a)⁻¹ := by
  have h1 := le_bandRadius (r := r) μ x
  have hr0 : 0 < r := one_pos.trans_le hr
  rw [norm_radialWave a T (hr0.trans_le h1)]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0.le h1 a)

private theorem norm_normal_le_one {r : ℝ} (hr : 1 ≤ r) (a : ℕ) (T μ x : ℝ) :
    ‖radialWave a T (bandRadius r μ x)‖ ≤ 1 :=
  (norm_normal_le hr a T μ x).trans (inv_le_one_of_one_le₀ (one_le_pow₀ hr))

/-- The integrand over the normal frequency is integrable. -/
theorem FlatKernel.integrable_normal {K : ℝ → ℂ} (hK : FlatKernel K) (i a : ℕ) (T : ℝ) {r : ℝ}
    (hr : 1 ≤ r) (μ : ℝ) :
    Integrable fun x => K x * (x : ℂ) ^ (2 * i) * radialWave a T (bandRadius r μ x) :=
  (hK.integrable i).mul_bdd (c := 1)
    (continuous_normal (one_pos.trans_le hr) a T μ).aestronglyMeasurable
    (ae_of_all _ fun x => norm_normal_le_one hr a T μ x)

/-- The derivative in the scale of the normal frequency. -/
theorem FlatKernel.hasDerivAt_normal {K : ℝ → ℂ} (hK : FlatKernel K) (i a : ℕ) (T : ℝ) {r : ℝ}
    (hr : 1 ≤ r) (μ : ℝ) :
    HasDerivAt (normalIntegral K i a T r)
      (μ * (-(Complex.I * T) * normalIntegral K (i + 1) (a + 1) T r μ -
        a * normalIntegral K (i + 1) (a + 2) T r μ)) μ := by
  have hr0 : 0 < r := one_pos.trans_le hr
  let F' : ℝ → ℝ → ℂ := fun μ x => μ * (-(Complex.I * T) *
    (K x * (x : ℂ) ^ (2 * (i + 1)) * radialWave (a + 1) T (bandRadius r μ x)) -
      a * (K x * (x : ℂ) ^ (2 * (i + 1)) * radialWave (a + 2) T (bandRadius r μ x)))
  have hF' (μ : ℝ) : Integrable (F' μ) :=
    (((hK.integrable_normal (i + 1) (a + 1) T hr μ).const_mul _).sub
      ((hK.integrable_normal (i + 1) (a + 2) T hr μ).const_mul _)).const_mul _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun μ x => K x * (x : ℂ) ^ (2 * i) * radialWave a T (bandRadius r μ x)) (F' := F')
    (s := Metric.ball μ 1)
    (bound := fun x => (|μ| + 1) * ((|T| + a) * ‖K x * (x : ℂ) ^ (2 * (i + 1))‖))
    (μ := volume) (x₀ := μ) (Metric.ball_mem_nhds μ one_pos)
    (.of_forall fun μ => (hK.integrable_normal i a T hr μ).aestronglyMeasurable)
    (hK.integrable_normal i a T hr μ) (hF' μ).aestronglyMeasurable
    (ae_of_all _ fun x ν hν => ?_) (((hK.integrable (i + 1)).norm.const_mul _).const_mul _)
    (ae_of_all _ fun x ν _ => ?_)).2
  · refine h.congr_deriv ?_
    simp only [F', normalIntegral]
    rw [integral_const_mul, integral_sub
      ((hK.integrable_normal (i + 1) (a + 1) T hr μ).const_mul _)
      ((hK.integrable_normal (i + 1) (a + 2) T hr μ).const_mul _), integral_const_mul,
      integral_const_mul]
  · have h1 : |ν| ≤ |μ| + 1 := by
      have h2 : |ν - μ| < 1 := by simpa [Real.dist_eq] using hν
      have h3 := abs_add_le (ν - μ) μ
      rw [sub_add_cancel] at h3
      linarith
    simp only [F']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul h1 ?_ (norm_nonneg _) (by positivity)
    refine (norm_sub_le _ _).trans ?_
    have b0 : ‖-(Complex.I * T)‖ = |T| := by
      rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul (-(Complex.I * T)), norm_mul (a : ℂ), b0, Complex.norm_natCast,
      norm_mul (K x * (x : ℂ) ^ (2 * (i + 1))), norm_mul (K x * (x : ℂ) ^ (2 * (i + 1))), add_mul]
    have b1 := norm_normal_le_one hr (a + 1) T ν x
    have b2 := norm_normal_le_one hr (a + 2) T ν x
    gcongr
    · exact mul_le_of_le_one_right (norm_nonneg _) b1
    · exact mul_le_of_le_one_right (norm_nonneg _) b2
  · have hs : 0 < bandRadius r ν x := hr0.trans_le (le_bandRadius ν x)
    have h1 := (hasDerivAt_radialWave a T hs.ne').scomp ν (hasDerivAt_bandRadius hr0 ν x)
    refine (h1.const_mul (K x * (x : ℂ) ^ (2 * i))).congr_deriv ?_
    simp only [F', radialWave, Complex.real_smul]
    have hs' : (bandRadius r ν x : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast
    field_simp
    ring

/-- **The normal frequency integrates out.** The integral over the normal frequency is the value at
normal frequency zero, up to every power of the plane frequency. -/
theorem FlatKernel.exists_normal_bound {K : ℝ → ℂ} (hK : FlatKernel K) (S : ℝ) (n d : ℕ) :
    ∀ i a : ℕ, n ≤ a + d → ∃ C : ℝ, 0 ≤ C ∧ ∀ T r μ : ℝ, |T| ≤ S → 1 ≤ r → μ ∈ Icc (0 : ℝ) 1 →
      ‖normalIntegral K i a T r μ - (if i = 0 then (Real.pi : ℂ) else 0) * radialWave a T r‖ ≤
        C / r ^ n := by
  induction d with
  | zero =>
    intro i a hn
    refine ⟨(∫ x, ‖K x * (x : ℂ) ^ (2 * i)‖) + Real.pi, add_nonneg
      (integral_nonneg fun _ => norm_nonneg _) Real.pi_pos.le, fun T r μ _ hr _ => ?_⟩
    have hr0 : 0 < r := one_pos.trans_le hr
    have h1 : (r ^ a)⁻¹ ≤ (r ^ n)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hr hn)
    refine (norm_sub_le _ _).trans ?_
    rw [add_div]
    refine add_le_add ?_ ?_
    · refine (norm_integral_le_of_norm_le ((hK.integrable i).norm.mul_const (r ^ n)⁻¹)
        (ae_of_all _ fun x => ?_)).trans_eq (by rw [integral_mul_const, div_eq_mul_inv])
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_normal_le hr a T μ x).trans h1) (norm_nonneg _)
    · rw [norm_mul, norm_radialWave a T hr0, div_eq_mul_inv]
      refine mul_le_mul ?_ h1 (by positivity) Real.pi_pos.le
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      · rw [norm_zero]
        exact Real.pi_pos.le
  | succ d ih =>
    intro i a hn
    obtain ⟨C₁, hC₁, h₁⟩ := ih (i + 1) (a + 1) (by omega)
    obtain ⟨C₂, hC₂, h₂⟩ := ih (i + 1) (a + 2) (by omega)
    refine ⟨|S| * C₁ + a * C₂, by positivity, fun T r μ hT hr hμ => ?_⟩
    have hr0 : 0 < r := one_pos.trans_le hr
    have h0 : normalIntegral K i a T r 0 =
        (if i = 0 then (Real.pi : ℂ) else 0) * radialWave a T r := by
      have h3 (x : ℝ) : bandRadius r 0 x = r := by
        rw [bandRadius, zero_mul, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr0.le]
      simp only [normalIntegral, h3]
      rw [integral_mul_const, hK.moment i]
    rw [← h0]
    have h4 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := (|S| * C₁ + a * C₂) / r ^ n)
      (fun ν _ => (hK.hasDerivAt_normal i a T hr ν).hasDerivWithinAt) (fun ν hν => ?_)
      (left_mem_Icc.mpr zero_le_one) hμ
    · refine h4.trans ?_
      rw [sub_zero, Real.norm_of_nonneg hμ.1]
      exact mul_le_of_le_one_right (by positivity) hμ.2
    · have e1 := h₁ T r ν hT hr hν
      have e2 := h₂ T r ν hT hr hν
      rw [if_neg (Nat.succ_ne_zero i), zero_mul, sub_zero] at e1 e2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hν.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) hν.2).trans ((norm_sub_le _ _).trans ?_)
      rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast, add_div, mul_div_assoc, mul_div_assoc]
      exact add_le_add (mul_le_mul (hT.trans (le_abs_self S)) e1 (norm_nonneg _) (abs_nonneg S))
        (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg a))

end HearingTetrahedra.Wave.RowEvaluation
