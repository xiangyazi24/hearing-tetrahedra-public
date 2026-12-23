import HearingTetrahedra.Wave.RowEvaluation.FreeWave

/-!
# Pairing with the law of the total delay

The kernel of the edge gap is known only after a time test at a fixed frequency. A smooth law
`γ` of the total delay is therefore written as a superposition of oscillations, and the kernel
is read at the shifted frequencies. If the kernel at frequency `λ` is a superposition of the
oscillations `exp (i λ ℓ (u))` up to rapid decay, the pairing multiplies each of them by
`γ (ℓ (u))`. For the law `S ρ(S)` this is the length factor of a trace.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The transform of a law of the total delay. -/
def timeTransform (γ : ℝ → ℂ) (τ : ℝ) : ℂ := ∫ S, wave 1 (-(τ * S)) * γ S

private theorem timeTransform_eq (γ : ℝ → ℂ) (τ : ℝ) :
    timeTransform γ τ = apertureTransform γ 1 (-τ) := by
  refine integral_congr_ae (ae_of_all _ fun S => ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  congr 2
  ring

/-- The transform is continuous. -/
theorem continuous_timeTransform {γ : ℝ → ℂ} (hγ : Continuous γ) (hc : HasCompactSupport γ) :
    Continuous (timeTransform γ) := by
  have h : timeTransform γ = fun τ => apertureTransform γ 1 (-τ) :=
    funext (timeTransform_eq γ)
  rw [h]
  exact (continuous_apertureTransform hγ hc 1).comp continuous_neg

/-- The transform decays faster than every power. -/
theorem exists_timeTransform_decay {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (hc : HasCompactSupport γ)
    (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, ‖timeTransform γ τ‖ ≤ C / (1 + |τ|) ^ N := by
  obtain ⟨C, hC, h⟩ := exists_aperture_decay hγ hc one_pos N
  let I := ∫ S, ‖γ S‖
  have hI : 0 ≤ I := integral_nonneg fun S => norm_nonneg _
  have hb (τ : ℝ) : ‖timeTransform γ τ‖ ≤ I := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, norm_wave, one_mul, I]
  refine ⟨(I + C) * 2 ^ N, by positivity, fun τ => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  by_cases hτ : 1 ≤ |τ|
  · have h1 := h (-τ) (by simpa using hτ) 1 one_pos
    rw [← timeTransform_eq, one_mul, norm_neg, Real.norm_eq_abs,
      le_div_iff₀ (by positivity)] at h1
    calc ‖timeTransform γ τ‖ * (1 + |τ|) ^ N ≤ ‖timeTransform γ τ‖ * (2 * |τ|) ^ N := by
          gcongr
          linarith
      _ = ‖timeTransform γ τ‖ * |τ| ^ N * 2 ^ N := by rw [mul_pow]; ring
      _ ≤ (I + C) * 2 ^ N := by gcongr; linarith
  · calc ‖timeTransform γ τ‖ * (1 + |τ|) ^ N ≤ (I + C) * 2 ^ N := by
          gcongr
          · linarith [hb τ]
          · linarith [not_le.mp hτ]

/-- Fourier inversion for the law of the total delay. -/
theorem integral_timeTransform {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (hc : HasCompactSupport γ)
    (t : ℝ) : ∫ τ, timeTransform γ τ * wave τ t = 2 * Real.pi * γ t := by
  let H : ℝ → ℂ := fun w => γ (t - w)
  have hH : ContDiff ℝ ∞ H := hγ.comp (by fun_prop)
  have hHc : HasCompactSupport H := hc.comp_homeomorph (Homeomorph.subLeft t)
  have h1 := (integral_planeWave hH hHc one_pos).2
  have h2 (τ : ℝ) : timeTransform γ τ * wave τ t = ∫ w, wave 1 ⟪τ, w⟫ * H w := by
    rw [timeTransform, ← integral_mul_const,
      ← integral_sub_left_eq_self (fun S => wave 1 (-(τ * S)) * γ S * wave τ t) volume t]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have h3 : wave 1 ⟪τ, w⟫ = wave 1 (-(τ * (t - w))) * wave τ t := by
      simp only [wave, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, RCLike.inner_apply,
        conj_trivial]
      ring_nf
    simp only [h3, H]
    ring
  simp only [h2, h1]
  simp [H]

/-- A function that decays rapidly and has polynomial growth, at a shifted frequency. -/
private theorem exists_shift_bound {e : ℝ → ℂ} (h : RapidDecay e) {C₂ : ℝ} {M : ℕ}
    (hC₂ : 0 ≤ C₂) (hpoly : ∀ l, ‖e l‖ ≤ C₂ * (1 + |l|) ^ M) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k τ : ℝ, 1 ≤ k → ‖e (k + τ)‖ ≤ C * (1 + |τ|) ^ (N + M) / k ^ N := by
  obtain ⟨C₁, hC₁⟩ := h N
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.mp hC₁
  let l₁ := max l₀ 1
  have hl₁ : 1 ≤ l₁ := le_max_right _ _
  refine ⟨|C₁| + C₂ * (2 + l₁) ^ M * l₁ ^ N, by positivity, fun k τ hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hτ := abs_nonneg τ
  have hτ1 := neg_abs_le τ
  have hτ2 := le_abs_self τ
  rw [le_div_iff₀ (by positivity)]
  by_cases hl : l₁ ≤ k + τ
  · have h1 := hl₀ (k + τ) ((le_max_left _ _).trans hl)
    have hp : 0 < k + τ := by linarith
    have h2 : k ≤ (k + τ) * (1 + |τ|) := by nlinarith
    have h3 : ‖e (k + τ)‖ * (k + τ) ^ N ≤ |C₁| :=
      ((le_div_iff₀ (by positivity)).mp h1).trans (le_abs_self _)
    calc ‖e (k + τ)‖ * k ^ N ≤ ‖e (k + τ)‖ * ((k + τ) * (1 + |τ|)) ^ N := by gcongr
      _ = ‖e (k + τ)‖ * (k + τ) ^ N * (1 + |τ|) ^ N := by rw [mul_pow]; ring
      _ ≤ |C₁| * (1 + |τ|) ^ N := by gcongr
      _ ≤ (|C₁| + C₂ * (2 + l₁) ^ M * l₁ ^ N) * (1 + |τ|) ^ (N + M) := by
          have h4 : (1 + |τ|) ^ N ≤ (1 + |τ|) ^ (N + M) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have h5 : 0 ≤ C₂ * (2 + l₁) ^ M * l₁ ^ N := by positivity
          exact mul_le_mul (by linarith) h4 (by positivity) (by positivity)
  · have h1 : k ≤ l₁ * (1 + |τ|) := by nlinarith [not_le.mp hl]
    have h2 : 1 + |k + τ| ≤ (2 + l₁) * (1 + |τ|) := by
      have := abs_add_le k τ
      rw [abs_of_pos hk0] at this
      nlinarith [not_le.mp hl]
    calc ‖e (k + τ)‖ * k ^ N
        ≤ (C₂ * ((2 + l₁) * (1 + |τ|)) ^ M) * (l₁ * (1 + |τ|)) ^ N := by
          gcongr
          exact (hpoly _).trans (by gcongr)
      _ = C₂ * (2 + l₁) ^ M * l₁ ^ N * (1 + |τ|) ^ (N + M) := by
          rw [mul_pow, mul_pow, pow_add]
          ring
      _ ≤ _ := by
          gcongr
          linarith [abs_nonneg C₁]

variable {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]
  [SecondCountableTopology U] (μ : Measure U) [IsFiniteMeasureOnCompacts μ]
  [SFinite μ]

/-- Pairing with the total delay. The function `q` is a superposition of oscillations with
lengths `ℓ`, up to rapid decay, and has polynomial growth. -/
theorem rapidDecay_totalDelay {ℓ : U → ℝ} {A : U → ℂ} (hℓ : Continuous ℓ) (hA : Continuous A)
    (hAc : HasCompactSupport A) {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (hc : HasCompactSupport γ)
    {q : ℝ → ℂ} (hq : AEStronglyMeasurable q) {C : ℝ} {M : ℕ}
    (hpoly : ∀ l, ‖q l‖ ≤ C * (1 + |l|) ^ M)
    (hrapid : RapidDecay fun l => q l - ∫ u, wave l (ℓ u) * A u ∂μ) :
    RapidDecay fun k => 1 / (2 * Real.pi) * (∫ τ, timeTransform γ τ * q (k + τ)) -
      ∫ u, wave k (ℓ u) * (γ (ℓ u) * A u) ∂μ := by
  have hAi : Integrable A μ := hA.integrable_of_hasCompactSupport hAc
  let F : ℝ → ℂ := fun l => ∫ u, wave l (ℓ u) * A u ∂μ
  let a := ∫ u, ‖A u‖ ∂μ
  have ha : 0 ≤ a := integral_nonneg fun u => norm_nonneg _
  have hF (l : ℝ) : ‖F l‖ ≤ a := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, norm_wave, one_mul, a]
  have hwc : Continuous fun z : ℝ × U => wave z.1 (ℓ z.2) := by
    unfold wave
    fun_prop
  have hFc : Continuous F := by
    refine continuous_of_dominated (fun l => ?_) (fun l => ae_of_all _ fun u => ?_) hAi.norm
      (ae_of_all _ fun u => ?_)
    · exact ((hwc.comp (by fun_prop : Continuous fun u : U => (l, u))).mul hA).aestronglyMeasurable
    · rw [norm_mul, norm_wave, one_mul]
    · exact (hwc.comp (by fun_prop : Continuous fun l : ℝ => (l, u))).mul continuous_const
  let e : ℝ → ℂ := fun l => q l - F l
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hpoly 0)
  have he (l : ℝ) : ‖e l‖ ≤ (C + a) * (1 + |l|) ^ M := by
    have h1 : 1 ≤ (1 + |l|) ^ M := one_le_pow₀ (by linarith [abs_nonneg l])
    calc ‖e l‖ ≤ ‖q l‖ + ‖F l‖ := norm_sub_le _ _
      _ ≤ C * (1 + |l|) ^ M + a * 1 := by linarith [hpoly l, hF l]
      _ ≤ C * (1 + |l|) ^ M + a * (1 + |l|) ^ M := by gcongr
      _ = _ := by ring
  have hTc := continuous_timeTransform hγ.continuous hc
  have hT2 := exists_timeTransform_decay hγ hc 2
  have hdom : Integrable fun τ : ℝ => (1 + ‖τ‖) ^ (-(2 : ℝ)) :=
    integrable_one_add_norm (by simp)
  have hpw (τ : ℝ) : (1 + ‖τ‖) ^ (-(2 : ℝ)) = 1 / (1 + |τ|) ^ 2 := by
    rw [Real.rpow_neg (by positivity), Real.norm_eq_abs, one_div]
    norm_cast
  have hTi : Integrable (timeTransform γ) := by
    obtain ⟨D, _, hD⟩ := hT2
    refine (hdom.const_mul D).mono' hTc.aestronglyMeasurable (ae_of_all _ fun τ => ?_)
    rw [hpw, mul_one_div]
    exact hD τ
  have hmain (k : ℝ) : ∫ τ, timeTransform γ τ * F (k + τ) =
      2 * Real.pi * ∫ u, wave k (ℓ u) * (γ (ℓ u) * A u) ∂μ := by
    have h1 : Integrable (fun z : ℝ × U => timeTransform γ z.1 * (wave (k + z.1) (ℓ z.2) * A z.2))
        ((volume : Measure ℝ).prod μ) := by
      refine (hTi.mul_prod hAi).norm.mono' ?_ (ae_of_all _ fun z => ?_)
      · exact ((hTc.comp continuous_fst).mul ((hwc.comp (by fun_prop :
          Continuous fun z : ℝ × U => (k + z.1, z.2))).mul
            (hA.comp continuous_snd))).aestronglyMeasurable
      · simp only [norm_mul, norm_wave, one_mul, le_refl]
    simp only [F, ← integral_const_mul]
    rw [integral_integral_swap h1]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have h2 (τ : ℝ) : timeTransform γ τ * (wave (k + τ) (ℓ u) * A u) =
        wave k (ℓ u) * A u * (timeTransform γ τ * wave τ (ℓ u)) := by
      have h3 : wave (k + τ) (ℓ u) = wave k (ℓ u) * wave τ (ℓ u) := by
        simp only [wave, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
        ring_nf
      rw [h3]
      ring
    simp only [h2]
    rw [integral_const_mul, integral_timeTransform hγ hc]
    ring
  intro N
  obtain ⟨C₁, hC₁, hshift⟩ := exists_shift_bound hrapid (by positivity) he N
  obtain ⟨D, hD, hdecay⟩ := exists_timeTransform_decay hγ hc (N + M + 2)
  refine ⟨1 / (2 * Real.pi) * (D * C₁ * ∫ τ : ℝ, (1 + ‖τ‖) ^ (-(2 : ℝ))), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  have hk0 : 0 < k := one_pos.trans_le hk
  have hpt (τ : ℝ) : ‖timeTransform γ τ * e (k + τ)‖ ≤
      D * C₁ / k ^ N * (1 + ‖τ‖) ^ (-(2 : ℝ)) := by
    rw [norm_mul, hpw]
    refine (mul_le_mul (hdecay τ) (hshift k τ hk) (norm_nonneg _) (by positivity)).trans_eq ?_
    have h1 : (1 + |τ|) ≠ 0 := by positivity
    rw [pow_add (1 + |τ|) (N + M) 2]
    field_simp
  have hshiftm : AEStronglyMeasurable fun τ => q (k + τ) :=
    hq.comp_measurePreserving (measurePreserving_add_left volume k)
  have hi1 : Integrable fun τ => timeTransform γ τ * F (k + τ) := by
    refine (hTi.norm.mul_const a).mono' (hTc.mul (hFc.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun τ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hF _) (norm_nonneg _)
  have hi2 : Integrable fun τ => timeTransform γ τ * e (k + τ) :=
    (hdom.const_mul _).mono' (hTc.aestronglyMeasurable.mul (hshiftm.sub
      (hFc.comp (by fun_prop : Continuous fun τ : ℝ => k + τ)).aestronglyMeasurable))
      (ae_of_all _ hpt)
  have hsum : ∫ τ, timeTransform γ τ * q (k + τ) =
      (∫ τ, timeTransform γ τ * F (k + τ)) + ∫ τ, timeTransform γ τ * e (k + τ) := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [e]
    ring
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hred : 1 / (2 * Real.pi) * (∫ τ, timeTransform γ τ * q (k + τ)) -
      ∫ u, wave k (ℓ u) * (γ (ℓ u) * A u) ∂μ =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ τ, timeTransform γ τ * e (k + τ) := by
    rw [hsum, hmain]
    push_cast
    field_simp
    ring
  rw [hred, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_of_norm_le (hdom.const_mul _) (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_const_mul]
  ring

end HearingTetrahedra.Wave.RowEvaluation
