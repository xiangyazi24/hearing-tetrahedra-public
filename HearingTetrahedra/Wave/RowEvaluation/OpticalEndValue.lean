import HearingTetrahedra.Wave.GlideCoordinates
import HearingTetrahedra.Wave.RowEvaluation.DelayPower
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkLimit

/-!
# The reading of an integral over the closed directions

The value of an end section is an integral over the closed directions with the length
`L √(1 - u²)`. It has one part without and one part with a factor of the frequency. The delay
turns the second part into the glide profile, up to rapid decay: the law is the total delay
itself, and its derivative gives the first term of the profile.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {γ : ℝ → ℂ} {L : ℝ}

/-- **The reading of an integral.** The delay reads an integral of oscillations with a power of the
frequency pointwise in the parameter. -/
theorem delayReading_integral (hγ : ContDiff ℝ ∞ γ) (hγc : HasCompactSupport γ) {T : ℝ → ℝ}
    (hT : Continuous T) {A : ℝ → ℂ} (hA : Continuous A) (hAc : HasCompactSupport A) (n : ℕ)
    (k : ℝ) :
    delayReading γ (fun l => (l : ℂ) ^ n * ∫ u, wave l (T u) * A u) k =
      1 / (2 * Real.pi) *
        ∫ u, (-Complex.I) ^ n * iteratedDeriv n (fun t => γ t * wave k t) (T u) * A u := by
  let g : ℝ → ℂ := fun τ => timeTransform γ τ * ((k + τ : ℝ) : ℂ) ^ n
  have hg : Integrable g := integrable_transform_power hγ hγc k n
  have hgc : Continuous g := (continuous_timeTransform hγ.continuous hγc).mul
    ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).pow n)
  have hi : Integrable (fun z : ℝ × ℝ => g z.1 * A z.2 * wave (k + z.1) (T z.2))
      ((volume : Measure ℝ).prod volume) := by
    refine (hg.mul_prod (hA.integrable_of_hasCompactSupport hAc)).norm.mono' ?_
      (ae_of_all _ fun z => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      unfold wave
      fun_prop
    · rw [norm_mul _ (wave _ _), norm_wave, mul_one]
  have hswap := integral_integral_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := fun τ u => g τ * A u * wave (k + τ) (T u)) hi
  have hleft (τ : ℝ) : timeTransform γ τ * (((k + τ : ℝ) : ℂ) ^ n *
      ∫ u, wave (k + τ) (T u) * A u) = ∫ u, g τ * A u * wave (k + τ) (T u) := by
    rw [← mul_assoc, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u => by simp only [g]; ring)
  have hright (u : ℝ) : (1 / (2 * Real.pi)) ^ 2 * ∫ τ, g τ * A u * wave (k + τ) (T u) =
      1 / (2 * Real.pi) *
        ((-Complex.I) ^ n * iteratedDeriv n (fun t => γ t * wave k t) (T u) * A u) := by
    have h1 := delayReading_power hγ hγc n (T u) k
    rw [delayReading] at h1
    have h2 : ∫ τ, g τ * A u * wave (k + τ) (T u) =
        (∫ τ, timeTransform γ τ * (((k + τ : ℝ) : ℂ) ^ n * wave (k + τ) (T u))) * A u := by
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun τ => by simp only [g]; ring)
    rw [h2, ← mul_assoc, h1]
    ring
  rw [delayReading]
  simp only [hleft]
  rw [hswap, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hright)

/-- The first derivative of the law times the oscillation. -/
theorem iteratedDeriv_law (hγ : ContDiff ℝ ∞ γ) (k t : ℝ) :
    iteratedDeriv 1 (fun t => γ t * wave k t) t =
      (deriv γ t + Complex.I * k * γ t) * wave k t := by
  rw [iteratedDeriv_one]
  have h1 := ((hγ.differentiable (by simp) t).hasDerivAt.mul (hasDerivAt_wave k t)).deriv
  refine h1.trans ?_
  ring

/-- The length is smooth in the open unit interval. -/
theorem contDiffOn_closedLength (L : ℝ) :
    ContDiffOn ℝ ∞ (fun u : ℝ => L * Real.sqrt (1 - u ^ 2)) (Metric.ball 0 1) := by
  refine contDiffOn_const.mul (ContDiffOn.sqrt (by fun_prop) fun u hu => ?_)
  have h1 : |u| < 1 := by simpa using hu
  have := (sq_lt_one_iff_abs_lt_one u).mpr h1
  linarith

/-- A function with support in the open unit interval has compact support. -/
theorem hasCompactSupport_of_unit {A : ℝ → ℂ} (h : tsupport A ⊆ Metric.ball 0 1) :
    HasCompactSupport A :=
  (isCompact_closedBall (0 : ℝ) 1).of_isClosed_subset (isClosed_tsupport _)
    (h.trans Metric.ball_subset_closedBall)

/-- **Only the amplitude near the centre matters.** Two smooth amplitudes that agree near the
centre have the same integral over the closed directions, up to rapid decay. -/
theorem rapidDecay_closed_sub (hL : 0 < L) {A A' : ℝ → ℂ} (hA : ContDiff ℝ ∞ A)
    (hA' : ContDiff ℝ ∞ A') (hs : tsupport A ⊆ Metric.ball 0 1)
    (hs' : tsupport A' ⊆ Metric.ball 0 1) (h : A =ᶠ[𝓝 0] A') :
    RapidDecay fun k => (∫ u, wave k (L * Real.sqrt (1 - u ^ 2)) * A u) -
      ∫ u, wave k (L * Real.sqrt (1 - u ^ 2)) * A' u := by
  have hsub : tsupport (fun u => A u - A' u) ⊆ Metric.ball 0 1 := by
    refine (closure_minimal (fun u hu => ?_)
      ((isClosed_tsupport A).union (isClosed_tsupport A'))).trans (union_subset hs hs')
    by_contra h1
    rw [mem_union, not_or] at h1
    exact hu (by simp only [image_eq_zero_of_notMem_tsupport h1.1,
      image_eq_zero_of_notMem_tsupport h1.2, sub_zero])
  have h0 : ∀ u ∈ tsupport (fun u => A u - A' u), u ≠ 0 := by
    rintro _ hu rfl
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hu
    filter_upwards [h] with u hu
    simp [hu]
  have key := rapidDecay_nonstationary (volume : Measure ℝ) Metric.isOpen_ball
    (contDiffOn_closedLength L) (hA.sub hA') (hasCompactSupport_of_unit hsub) hsub 1
    (fun u hu => by
      have h1 : |u| < 1 := by simpa using hsub hu
      have h3 : 0 < 1 - u ^ 2 := by
        have := (sq_lt_one_iff_abs_lt_one u).mpr h1
        linarith
      have h4 := (Real.sqrt_pos.mpr h3).ne'
      have h5 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * u)) u := by
        simpa using ((hasDerivAt_id u).pow 2).const_sub 1
      have h2 := ((h5.sqrt h3.ne').const_mul L).hasFDerivAt.fderiv
      rw [h2]
      simpa using ⟨hL.ne', h0 u hu, h4⟩)
  refine rapidDecay_of_eq key fun k => ?_
  have hw : Continuous fun u : ℝ => wave k (L * Real.sqrt (1 - u ^ 2)) :=
    (contDiff_wave k).continuous.comp (by fun_prop)
  rw [← integral_sub]
  · exact integral_congr_ae (ae_of_all _ fun u => mul_sub _ _ _)
  · exact (hw.mul hA.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_unit hs).mul_left
  · exact (hw.mul hA'.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_unit hs').mul_left

/-- The glide profile as two integrals over the closed directions. -/
theorem glideProfile_eq (L k : ℝ) :
    glideProfile L k = -(Complex.I / (2 * Real.pi)) *
      ((∫ u, wave k (L * Real.sqrt (1 - u ^ 2)) * (glideWeight u : ℂ)) +
        k * ∫ u, wave k (L * Real.sqrt (1 - u ^ 2)) *
          (((L * Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) * Complex.I * (glideWeight u : ℂ))) := by
  have h1 := ((hasDerivAt_id k).ofReal_comp.mul
    (GlideCoordinates.waveIntegral_hasDerivAt L k)).deriv
  have h2 : (fun k : ℝ => (k : ℂ) * ∫ τ : ℝ,
      Complex.exp (Complex.I * (((k * L * Real.sqrt (1 - τ ^ 2)) : ℝ) : ℂ)) *
        (glideWeight τ : ℂ)) =
      fun k : ℝ => ((id k : ℝ) : ℂ) * ∫ x : ℝ, GlideCoordinates.wave L k x := rfl
  rw [glideProfile, h2]
  refine congrArg _ (h1.trans ?_)
  have h3 (u : ℝ) : GlideCoordinates.wave L k u =
      wave k (L * Real.sqrt (1 - u ^ 2)) * (glideWeight u : ℂ) := by
    simp only [GlideCoordinates.wave, GlideCoordinates.height, wave, mul_assoc]
  congr 1
  · simp only [Complex.ofReal_one, one_mul, h3]
  · refine congrArg _ (integral_congr_ae (ae_of_all _ fun u => ?_))
    simp only [GlideCoordinates.slope, h3, GlideCoordinates.height]
    push_cast
    ring

end HearingTetrahedra.Wave.RowEvaluation
