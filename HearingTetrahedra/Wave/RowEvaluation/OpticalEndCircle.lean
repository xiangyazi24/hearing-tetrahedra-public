import HearingTetrahedra.Wave.RowEvaluation.OpticalEndGlide

/-!
# The reading of the value of an optical end section

The part of the value without a factor of the frequency has near the centre the running wedge
term of the row minus its frozen value. The delay reads it as half of the circle of the row.
Together with the glide part this is the reading of an end section at an optical row.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {γ : ℝ → ℂ} {L : ℝ}

/-- The amplitude of the first part of the value: the running wedge term of the row minus its
frozen value, over the longitudinal component. The sign `η` is the sense of the parameter. -/
def runningAmplitude (r : Row) (η u : ℝ) : ℂ :=
  Complex.I / (2 * (r.key.Q * r.key.skew) * Real.sqrt (1 - u ^ 2) : ℝ) *
    ((mirrorRunning r.key r.fixed.value (η * u) : ℝ) : ℂ)

/-- **The reading of the part without a factor of the frequency.** Let the integral of `F` over the
closed directions with every small cutoff be the function `C` of the frequency, up to rapid decay.
Then the delay reads `C` from every amplitude that is near the centre `F` over the longitudinal
component, with the constant `m`. -/
theorem circle_part_of_read (hL : 0 < L) {η : ℝ} (hη : η = 1 ∨ η = -1) {F : ℝ → ℝ}
    (hF : ContDiffAt ℝ ω F 0) {m : ℝ} (hm : m ≠ 0) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ1 : δ₀ ≤ 1)
    {C : ℝ → ℂ}
    (read : ∀ β : ℝ → ℂ, ContDiff ℝ ∞ β → tsupport β ⊆ Metric.ball 0 δ₀ → β =ᶠ[𝓝 0] 1 →
      RapidDecay fun k => Complex.I * L / (4 * Real.pi * m) *
        (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * (β u * ((F u : ℝ) : ℂ))) - C k)
    (hγ : ContDiff ℝ ∞ γ) (hγc : HasCompactSupport γ) (hγ1 : γ =ᶠ[𝓝 L] fun t => (t : ℂ))
    {A : ℝ → ℂ} (hA : ContDiff ℝ ∞ A) (hAs : tsupport A ⊆ Metric.ball 0 1)
    (hA0 : A =ᶠ[𝓝 0] fun u =>
      Complex.I / (2 * m * Real.sqrt (1 - u ^ 2) : ℝ) * ((F (η * u) : ℝ) : ℂ)) :
    RapidDecay fun k => delayReading γ (fun l => (l : ℂ) ^ 0 *
      ∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) * A u) k - C k := by
  obtain ⟨ε, hε, hF⟩ := exists_contDiffOn_ball hF
  let δ := min δ₀ ε
  have hδ : 0 < δ := lt_min hδ₀ hε
  -- an even cutoff with small support
  let f : ContDiffBump (0 : ℝ) := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
  let β : ℝ → ℂ := fun u => ((f u : ℝ) : ℂ)
  have hβ : ContDiff ℝ ∞ β := Complex.ofRealCLM.contDiff.comp f.contDiff
  have hβs : tsupport β ⊆ Metric.ball 0 δ := by
    have h1 : tsupport β ⊆ tsupport f := closure_mono fun u hu h => hu (by
      change ((f u : ℝ) : ℂ) = 0
      rw [h, Complex.ofReal_zero])
    rw [f.tsupport_eq] at h1
    exact h1.trans (Metric.closedBall_subset_ball (by change δ / 2 < δ; linarith))
  have hβ1 : β =ᶠ[𝓝 0] 1 := by
    filter_upwards [f.eventuallyEq_one] with u hu
    change ((f u : ℝ) : ℂ) = 1
    rw [hu]
    exact Complex.ofReal_one
  have hβη (u : ℝ) : β (η * u) = β u := by
    rcases hη with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul]
      exact congrArg (fun x : ℝ => (x : ℂ)) (f.neg u)
  have hβ' : tsupport β ⊆ Metric.ball 0 δ₀ :=
    hβs.trans (Metric.ball_subset_ball (min_le_left _ _))
  let D : ℝ → ℂ := fun u => ((F u : ℝ) : ℂ)
  have hD : ContDiffOn ℝ ∞ (fun u => D (η * u)) (Metric.ball 0 δ) := by
    have h1 : ContDiffOn ℝ ∞ D (Metric.ball 0 ε) := Complex.ofRealCLM.contDiff.comp_contDiffOn hF
    refine h1.comp (contDiff_const.mul contDiff_id).contDiffOn fun u hu => ?_
    have h2 : |η * u| = |u| := by rcases hη with rfl | rfl <;> simp
    have h3 : |u| < δ := by simpa using hu
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact h2.trans_lt (h3.trans_le (min_le_right _ _))
  let κ : ℂ := Complex.I * L / (2 * m : ℝ)
  let T : ℝ → ℝ := fun u => L * Real.sqrt (1 - u ^ 2)
  have hT : Continuous T := by fun_prop
  have hT0 : Tendsto T (𝓝 0) (𝓝 L) := by simpa [T] using hT.tendsto 0
  have h1u : ∀ᶠ u in 𝓝 (0 : ℝ), u ^ 2 < 1 := by
    have h4 : Continuous fun u : ℝ => u ^ 2 := by fun_prop
    exact h4.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have s1 : tsupport (fun u => A u * (γ ∘ T) u) ⊆ Metric.ball 0 1 :=
    tsupport_mul_subset_left.trans hAs
  have s2 : tsupport (fun u => β u * (κ * D (η * u))) ⊆ Metric.ball 0 1 :=
    tsupport_mul_subset_left.trans (hβ'.trans (Metric.ball_subset_ball hδ1))
  have p1 := rapidDecay_closed_sub hL
    (contDiff_mul_of_support Metric.isOpen_ball hA hAs
      (hγ.comp_contDiffOn (contDiffOn_closedLength L)))
    (contDiff_mul_of_support Metric.isOpen_ball hβ hβs (contDiffOn_const.mul hD)) s1 s2 (by
      filter_upwards [hA0, hT0.eventually hγ1, hβ1, h1u] with u e1 e2 e3 e4
      have h5 : (Real.sqrt (1 - u ^ 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
      have h6 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
      change A u * γ (T u) = β u * (κ * D (η * u))
      rw [e1, e2, e3]
      simp only [κ, D, T, Pi.one_apply]
      push_cast
      field_simp)
  refine rapidDecay_of_eq ((rapidDecay_const_mul (1 / (2 * Real.pi)) p1).add
    (read β hβ hβ' hβ1)) fun k => ?_
  have e1 := delayReading_integral hγ hγc hT hA.continuous (hasCompactSupport_of_unit hAs) 0 k
  have e2 : ∫ u, (-Complex.I) ^ 0 * iteratedDeriv 0 (fun t => γ t * wave k t) (T u) * A u =
      ∫ u, wave k (T u) * (A u * (γ ∘ T) u) := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [iteratedDeriv_zero, pow_zero, Function.comp_apply]
    ring
  have e3 : ∫ u, wave k (T u) * (β u * (κ * D (η * u))) = κ * ∫ u, wave k (T u) * (β u * D u) := by
    rw [← integral_const_mul]
    have h2 : (fun u => wave k (T u) * (β u * (κ * D (η * u)))) =
        fun u => (fun w => κ * (wave k (T w) * (β w * D w))) (η * u) := by
      funext u
      have h3 : T (η * u) = T u := by
        rcases hη with rfl | rfl <;> simp [T]
      simp only [h3, hβη]
      ring
    rw [h2]
    rcases hη with rfl | rfl
    · simp only [one_mul]
    · simp only [neg_one_mul]
      exact integral_neg_eq_self (fun w => κ * (wave k (T w) * (β w * D w))) volume
  have h3 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h6 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  simp only [T] at e1 e2 e3
  rw [e1, e2, e3]
  simp only [κ, D]
  push_cast
  field_simp
  ring

/-- **The reading of a value with two parts.** The value is the integral of `A` plus the frequency
times the integral of `B` over the closed directions. If the part of `A` is read as `C` for every
law, and `B` is the constant `c` near the centre, then the delay reads `c` times the glide profile
plus `C`. -/
theorem end_value_of_read (hL : 0 < L) {A B : ℝ → ℂ} {c : ℂ} {C : ℝ → ℂ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hAs : tsupport A ⊆ Metric.ball 0 1)
    (hBs : tsupport B ⊆ Metric.ball 0 1) (hB0 : B =ᶠ[𝓝 0] fun _ => c)
    (read : ∀ γ : ℝ → ℂ, ContDiff ℝ ∞ γ → HasCompactSupport γ → γ =ᶠ[𝓝 L] (fun t => (t : ℂ)) →
      RapidDecay fun k => delayReading γ (fun l => (l : ℂ) ^ 0 *
        ∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) * A u) k - C k)
    {ρ : ℝ → ℝ} {ε : ℝ} (hρ : WindowCutoff ρ L ε) :
    RapidDecay fun k => delayReading (fun T => ((T * ρ T : ℝ) : ℂ))
      (fun l => (∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) * A u) +
        l * ∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) * B u) k -
      (c * glideProfile L k + C k) := by
  let γ : ℝ → ℂ := fun T => ((T * ρ T : ℝ) : ℂ)
  have hγ : ContDiff ℝ ∞ γ :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.mul (contDiff_infty.mpr hρ.smooth))
  have hγc : HasCompactSupport γ := by
    refine hρ.compact.mono fun t ht h => ht ?_
    change ((t * ρ t : ℝ) : ℂ) = 0
    rw [h, mul_zero, Complex.ofReal_zero]
  have hγ1 : γ =ᶠ[𝓝 L] fun t => (t : ℂ) := by
    filter_upwards [hρ.near_one] with t ht
    change ((t * ρ t : ℝ) : ℂ) = t
    rw [ht, Pi.one_apply, mul_one]
  have hT : Continuous fun u : ℝ => L * Real.sqrt (1 - u ^ 2) := by fun_prop
  refine rapidDecay_of_eq ((read γ hγ hγc hγ1).add
    (rapidDecay_glide_part hL hγ hγc hγ1 hB hBs hB0)) fun k => ?_
  have h1 := integrable_reading hγ hγc hT hA.continuous (hasCompactSupport_of_unit hAs) 0 k
  have h2 := integrable_reading hγ hγc hT hB.continuous (hasCompactSupport_of_unit hBs) 1 k
  have h3 : delayReading γ (fun l => (∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) * A u) +
      l * ∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) * B u) k =
      delayReading γ (fun l => (l : ℂ) ^ 0 * ∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) * A u) k +
        delayReading γ
          (fun l => (l : ℂ) ^ 1 * ∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) * B u) k := by
    simp only [delayReading]
    rw [← mul_add, ← integral_add h1 h2]
    refine congrArg _ (integral_congr_ae (ae_of_all _ fun τ => ?_))
    simp only [pow_zero, pow_one]
    ring
  change _ = delayReading γ _ k - _
  rw [h3]
  ring

/-- **The reading of the value of an end section at an optical row.** Let the value be the integral
of `A` plus the frequency times the integral of `B` over the closed directions. Near the centre let
`A` be the running amplitude of the row and `B` the constant `c`. Then the delay reads `c` times
the glide profile and half of the circle of the row. -/
theorem exists_end_value_reading {r : Row} (ho : r.owner = .c3) (hc : r.key.den r.key.c₀ ≠ 0)
    (hL : 0 < L) {η : ℝ} (hη : η = 1 ∨ η = -1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ A B : ℝ → ℂ, ∀ c : ℂ, ContDiff ℝ ∞ A →
      ContDiff ℝ ∞ B → tsupport A ⊆ Metric.ball 0 1 → tsupport B ⊆ Metric.ball 0 1 →
      A =ᶠ[𝓝 0] runningAmplitude r η → B =ᶠ[𝓝 0] (fun _ => c) →
        ∀ (ρ : ℝ → ℝ) (ε : ℝ), WindowCutoff ρ L ε →
          RapidDecay fun k => delayReading (fun T => ((T * ρ T : ℝ) : ℂ))
            (fun l => (∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) * A u) +
              l * ∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) * B u) k -
            (c * glideProfile L k + rowCircle χ L r k / 2) := by
  obtain ⟨δ, hδ, hδ1, read⟩ := exists_mirrorRunning_read ho hc hL
  refine ⟨δ, hδ, fun χ hχ A B c hA hB hAs hBs hA0 hB0 ρ ε hρ => ?_⟩
  refine end_value_of_read (C := fun k => rowCircle χ L r k / 2) hL hA hB hAs hBs hB0
    (fun γ hγ hγc hγ1 => ?_) hρ
  refine circle_part_of_read (F := mirrorRunning r.key r.fixed.value)
    (m := r.key.Q * r.key.skew) hL hη (contDiffAt_mirrorRunning r.key r.fixed.value hc)
    (mul_pos r.key.Qpos r.key.skewPos).ne' hδ hδ1 (fun β hβ hβs hβ1 => ?_) hγ hγc hγ1 hA hAs hA0
  simpa only [Complex.ofReal_mul] using read χ hχ β hβ hβs hβ1

end HearingTetrahedra.Wave.RowEvaluation
