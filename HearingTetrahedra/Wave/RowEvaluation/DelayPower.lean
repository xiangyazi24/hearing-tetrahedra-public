import HearingTetrahedra.Wave.RowEvaluation.TraceValue

/-!
# The reading of a power of the frequency

The closed rays of a band have one length `t`, and the value at the base point is a power of the
frequency times an oscillation with this length. The law of the total delay reads from it a
derivative of the law times the oscillation.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {γ : ℝ → ℂ}

/-- The transform of a law times a power of the shifted frequency is integrable. -/
theorem integrable_transform_power (hγ : ContDiff ℝ ∞ γ) (hγc : HasCompactSupport γ) (k : ℝ)
    (n : ℕ) : Integrable fun τ : ℝ => timeTransform γ τ * ((k + τ : ℝ) : ℂ) ^ n := by
  obtain ⟨B, hB, h⟩ := exists_timeTransform_decay hγ hγc (n + 2)
  have hT := continuous_timeTransform hγ.continuous hγc
  have hdom : Integrable fun τ : ℝ => B * (1 + |k|) ^ n * (1 + ‖τ‖) ^ (-(2 : ℝ)) :=
    (integrable_one_add_norm (by simp)).const_mul _
  refine hdom.mono' (hT.mul ((Complex.continuous_ofReal.comp
    (continuous_const.add continuous_id)).pow n)).aestronglyMeasurable (ae_of_all _ fun τ => ?_)
  have h1 : (1 + ‖τ‖) ^ (-(2 : ℝ)) = 1 / (1 + |τ|) ^ 2 := by
    rw [Real.rpow_neg (by positivity), Real.norm_eq_abs, one_div]
    norm_cast
  have h2 : |k + τ| ≤ (1 + |k|) * (1 + |τ|) := by
    have := abs_add_le k τ
    nlinarith [abs_nonneg k, abs_nonneg τ]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, h1]
  calc _ ≤ B / (1 + |τ|) ^ (n + 2) * ((1 + |k|) * (1 + |τ|)) ^ n :=
        mul_le_mul (h τ) (pow_le_pow_left₀ (abs_nonneg _) h2 n) (by positivity) (by positivity)
    _ = _ := by
        rw [mul_pow, pow_add]
        field_simp

/-- **The reading of a power of the frequency.** -/
theorem delayReading_power (hγ : ContDiff ℝ ∞ γ) (hγc : HasCompactSupport γ) (n : ℕ) (t k : ℝ) :
    delayReading γ (fun l => (l : ℂ) ^ n * wave l t) k =
      1 / (2 * Real.pi) * ((-Complex.I) ^ n * iteratedDeriv n (fun u => γ u * wave k u) t) := by
  let G : ℕ → ℝ → ℂ := fun n u =>
    ∫ τ : ℝ, timeTransform γ τ * ((k + τ : ℝ) : ℂ) ^ n * wave (k + τ) u
  have hT := continuous_timeTransform hγ.continuous hγc
  have hwc (u : ℝ) : Continuous fun τ : ℝ => wave (k + τ) u := by
    unfold wave
    fun_prop
  have hmeas (n : ℕ) (u : ℝ) : Continuous fun τ : ℝ =>
      timeTransform γ τ * ((k + τ : ℝ) : ℂ) ^ n * wave (k + τ) u :=
    (hT.mul ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).pow n)).mul
      (hwc u)
  have hint (n : ℕ) (u : ℝ) : Integrable fun τ : ℝ =>
      timeTransform γ τ * ((k + τ : ℝ) : ℂ) ^ n * wave (k + τ) u := by
    refine (integrable_transform_power hγ hγc k n).norm.mono' (hmeas n u).aestronglyMeasurable
      (ae_of_all _ fun τ => ?_)
    rw [norm_mul _ (wave _ _), norm_wave, mul_one]
  have hder (n : ℕ) (u : ℝ) : HasDerivAt (G n) (Complex.I * G (n + 1) u) u := by
    have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (u τ : ℝ) => timeTransform γ τ * ((k + τ : ℝ) : ℂ) ^ n * wave (k + τ) u)
      (F' := fun (u τ : ℝ) => Complex.I *
        (timeTransform γ τ * ((k + τ : ℝ) : ℂ) ^ (n + 1) * wave (k + τ) u))
      (bound := fun τ => ‖timeTransform γ τ * ((k + τ : ℝ) : ℂ) ^ (n + 1)‖) (x₀ := u) (s := univ)
      Filter.univ_mem (Eventually.of_forall fun u => (hmeas n u).aestronglyMeasurable) (hint n u)
      (continuous_const.mul (hmeas (n + 1) u)).aestronglyMeasurable
      (ae_of_all _ fun τ u _ => by
        rw [norm_mul, Complex.norm_I, one_mul, norm_mul _ (wave _ _), norm_wave, mul_one])
      (integrable_transform_power hγ hγc k (n + 1)).norm
      (ae_of_all _ fun τ u _ => by
        have h2 := (hasDerivAt_wave (k + τ) u).const_mul
          (timeTransform γ τ * ((k + τ : ℝ) : ℂ) ^ n)
        refine h2.congr_deriv ?_
        rw [pow_succ]
        ring)).2
    rwa [integral_const_mul] at h1
  have hiter (n : ℕ) : iteratedDeriv n (G 0) = fun u => Complex.I ^ n * G n u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext u
      rw [((hder n u).const_mul (Complex.I ^ n)).deriv, pow_succ]
      ring
  have hzero : G 0 = fun u => 2 * Real.pi * (γ u * wave k u) := by
    funext u
    have h2 (τ : ℝ) : timeTransform γ τ * ((k + τ : ℝ) : ℂ) ^ 0 * wave (k + τ) u =
        wave k u * (timeTransform γ τ * wave τ u) := by
      have h3 : wave (k + τ) u = wave k u * wave τ u := by
        simp only [wave, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
        ring_nf
      rw [h3, pow_zero]
      ring
    simp only [G, h2]
    rw [integral_const_mul, integral_timeTransform hγ hγc]
    ring
  have hsm : ContDiff ℝ ∞ fun u => γ u * wave k u := hγ.mul (contDiff_wave k)
  have h1 : 2 * Real.pi * iteratedDeriv n (fun u => γ u * wave k u) t = Complex.I ^ n * G n t := by
    rw [← congrFun (hiter n) t, hzero]
    have h2 := iteratedDeriv_const_mul_field (n := n) (x := t) (2 * (Real.pi : ℂ))
      (f := fun u => γ u * wave k u)
    exact h2.symm
  have h2 : (-Complex.I) ^ n * Complex.I ^ n = 1 := by
    rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  have h3 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4 : ∫ τ, timeTransform γ τ * (((k + τ : ℝ) : ℂ) ^ n * wave (k + τ) t) = G n t :=
    integral_congr_ae (ae_of_all _ fun τ => (mul_assoc _ _ _).symm)
  have h5 : G n t = (-Complex.I) ^ n *
      (2 * Real.pi * iteratedDeriv n (fun u => γ u * wave k u) t) := by
    rw [h1, ← mul_assoc, h2, one_mul]
  rw [delayReading, h4, h5]
  field_simp

end HearingTetrahedra.Wave.RowEvaluation
