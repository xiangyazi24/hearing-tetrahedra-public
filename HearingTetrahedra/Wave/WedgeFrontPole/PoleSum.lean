import HearingTetrahedra.Wave.WedgeFrontPole.PoleLimit

/-!
# The sum over the angular orders at an optical azimuth

For a function of the angle whose support meets only one optical azimuth, the sum over the
angular orders is one half of the value at the optical azimuth plus `i` times the principal
value of the integral against the angular kernel. If the function vanishes near the optical
azimuth, only the integral remains.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- An azimuth `s₀` is an isolated optical azimuth with radius `ℓ`. -/
structure IsolatedOptical (ν s₀ ℓ : ℝ) : Prop where
  /-- The azimuth is optical. -/
  optical : Real.cos (ν * s₀) = Real.cos (Real.pi * ν)
  /-- The radius is not negative. -/
  nonneg : 0 ≤ ℓ
  /-- The radius is less than half a period. -/
  lt : ν * ℓ < Real.pi
  /-- The other azimuths within the radius are regular. -/
  regular : ∀ q, q ≠ 0 → |q| ≤ ℓ → RegularAzimuth ν (s₀ + q)

/-- The angular kernel is even. -/
theorem angularKernel_neg (ν y : ℝ) : angularKernel ν (-y) = angularKernel ν y := by
  rw [angularKernel, angularKernel, mul_neg, Real.cos_neg]

/-- Regularity of an azimuth does not depend on its sign. -/
theorem regularAzimuth_neg {ν y : ℝ} : RegularAzimuth ν (-y) ↔ RegularAzimuth ν y := by
  rw [RegularAzimuth, RegularAzimuth, mul_neg, Real.cos_neg]

/-- The density of an Abel mean is even. -/
theorem abelDensity_neg (ν a y : ℝ) : abelDensity ν a (-y) = abelDensity ν a y := by
  have e1 : ν * (-y - Real.pi) = -(ν * (y + Real.pi)) := by ring
  have e2 : ν * (-y + Real.pi) = -(ν * (y - Real.pi)) := by ring
  rw [abelDensity, abelDensity, e1, e2, (sums_neg a _).1, (sums_neg a _).1, (sums_neg a _).2,
    (sums_neg a _).2]
  push_cast
  ring

/-- The reflected azimuth is an isolated optical azimuth. -/
theorem IsolatedOptical.neg {ν s₀ ℓ : ℝ} (h : IsolatedOptical ν s₀ ℓ) :
    IsolatedOptical ν (-s₀) ℓ := by
  refine ⟨?_, h.nonneg, h.lt, fun q hq hqℓ => ?_⟩
  · rw [mul_neg, Real.cos_neg]
    exact h.optical
  · have h1 := h.regular (-q) (neg_ne_zero.mpr hq) (by rwa [abs_neg])
    have e : -s₀ + q = -(s₀ + -q) := by ring
    rw [e]
    exact regularAzimuth_neg.mpr h1

/-- Near an optical azimuth the second pole of the density stays away. -/
theorem IsolatedOptical.exists_gap {ν s₀ ℓ : ℝ} (h : IsolatedOptical ν s₀ ℓ)
    (hsin : Real.sin (Real.pi * ν) ≠ 0) {n : ℤ} (hn : ν * (s₀ - Real.pi) = n * (2 * Real.pi)) :
    ∃ c : ℝ, 0 < c ∧ ∀ q, |q| ≤ ℓ → c ≤ 1 - Real.cos (ν * (s₀ + q + Real.pi)) := by
  have hcont : Continuous fun q : ℝ => 1 - Real.cos (ν * (s₀ + q + Real.pi)) := by fun_prop
  have hne : (Icc (-ℓ) ℓ).Nonempty := ⟨0, by linarith [h.nonneg], h.nonneg⟩
  obtain ⟨q₀, hq₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  refine ⟨_, ?_, fun q hq => hmin (abs_le.mp hq)⟩
  beta_reduce
  by_cases h0 : q₀ = 0
  · have e : ν * (s₀ + q₀ + Real.pi) = 2 * (Real.pi * ν) + n * (2 * Real.pi) := by
      rw [h0]
      linear_combination hn
    rw [e, Real.cos_add_int_mul_two_pi, Real.cos_two_mul]
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * ν)
    have h2 : 0 < Real.sin (Real.pi * ν) ^ 2 := by positivity
    linarith
  · have h1 := (h.regular q₀ h0 (abs_le.mpr hq₀)).one_sub_cos_pos.1
    rwa [add_comm Real.pi] at h1

/-- The limit of the Abel means of a smooth function near an isolated optical azimuth. -/
theorem IsolatedOptical.tendsto {ν s₀ ℓ : ℝ} (hν : 0 < ν) (h : IsolatedOptical ν s₀ ℓ)
    (hsin : Real.sin (Real.pi * ν) ≠ 0) {H : ℝ → ℂ} (hH : ContDiff ℝ ∞ H)
    (hc : HasCompactSupport H) (hs : ∀ q, ℓ < |q| → H q = 0) :
    Tendsto (fun a => ∫ q, abelDensity ν a (s₀ + q) * H q) (𝓝[<] 1)
      (𝓝 (1 / 2 * H 0 + ∫ q, evenMean (fun q => Complex.I *
        ((angularKernel ν (s₀ + q) : ℂ) * H q)) q)) := by
  have key {s₀ : ℝ} (h : IsolatedOptical ν s₀ ℓ) {n : ℤ}
      (hn : ν * (s₀ - Real.pi) = n * (2 * Real.pi)) {H : ℝ → ℂ} (hH : ContDiff ℝ ∞ H)
      (hc : HasCompactSupport H) (hs : ∀ q, ℓ < |q| → H q = 0) :
      Tendsto (fun a => ∫ q, abelDensity ν a (s₀ + q) * H q) (𝓝[<] 1)
        (𝓝 (1 / 2 * H 0 + ∫ q, evenMean (fun q => Complex.I *
          ((angularKernel ν (s₀ + q) : ℂ) * H q)) q)) := by
    obtain ⟨c, hc0, hgap⟩ := h.exists_gap hsin hn
    obtain ⟨B, hB⟩ := hH.continuous.bounded_above_of_compact_support hc
    obtain ⟨M, hM⟩ := hH.lipschitzWith_of_hasCompactSupport hc (by simp)
    refine tendsto_pole hν hn hH.continuous hc0 h.lt hB (M := M) (fun q q' => ?_) hs h.regular hgap
    have h1 := hM.dist_le_mul q q'
    rwa [dist_eq_norm, Real.dist_eq] at h1
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp h.optical
  · exact key h (n := -k) (by push_cast; linear_combination -hk) hH hc hs
  · have h1 := key h.neg (n := -k) (by push_cast; linear_combination -hk) (H := fun q => H (-q))
      (hH.comp contDiff_neg) (hc.comp_homeomorph (Homeomorph.neg ℝ))
        fun q hq => hs (-q) (by rwa [abs_neg])
    have e1 (a : ℝ) : ∫ q, abelDensity ν a (-s₀ + q) * H (-q) =
        ∫ q, abelDensity ν a (s₀ + q) * H q := by
      rw [← integral_neg_eq_self (fun q => abelDensity ν a (s₀ + q) * H q) volume]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      have e : -s₀ + q = -(s₀ + -q) := by ring
      beta_reduce
      rw [e, abelDensity_neg]
    have e2 (q : ℝ) : evenMean (fun q => Complex.I *
        ((angularKernel ν (-s₀ + q) : ℂ) * H (-q))) q =
          evenMean (fun q => Complex.I * ((angularKernel ν (s₀ + q) : ℂ) * H q)) q := by
      have e (q : ℝ) : -s₀ + q = -(s₀ + -q) := by ring
      rw [evenMean, evenMean, e q, e (-q), angularKernel_neg, angularKernel_neg, neg_neg, add_comm]
    simp only [e1, e2, neg_zero] at h1
    exact h1

/-- The sum over the angular orders of a function near an isolated optical azimuth. -/
theorem IsolatedOptical.orderSum_eq {ν s₀ ℓ : ℝ} (hν : 0 < ν) (h : IsolatedOptical ν s₀ ℓ)
    (hsin : Real.sin (Real.pi * ν) ≠ 0) (s : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : ∀ q, ℓ < |q| → f (s₀ - s + q) = 0) :
    orderSum ν s f = 1 / 2 * f (s₀ - s) + ∫ q, evenMean (fun q => Complex.I *
      ((angularKernel ν (s₀ + q) : ℂ) * f (s₀ - s + q))) q := by
  have hg : ContDiff ℝ ∞ fun q : ℝ => s₀ - s + q := by fun_prop
  have h1 := h.tendsto hν hsin (H := fun q => f (s₀ - s + q)) (hf.comp hg)
    (hc.comp_homeomorph (Homeomorph.addLeft (s₀ - s))) hs
  have h2 := tendsto_abel_mean hν s hf hc
  have e (a : ℝ) : ∫ q, abelDensity ν a (s₀ + q) * f (s₀ - s + q) =
      ∫ v, abelDensity ν a (s + v) * f v := by
    rw [← integral_add_left_eq_self (fun v => abelDensity ν a (s + v) * f v) (s₀ - s)]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    beta_reduce
    have e1 : s + (s₀ - s + q) = s₀ + q := by ring
    rw [e1]
  simp only [e, add_zero] at h1
  exact tendsto_nhds_unique h2 h1

/-- The mean of a function and its reflection has the same integral. -/
theorem integral_evenMean_eq {f : ℝ → ℂ} (hf : Integrable f) : ∫ q, evenMean f q = ∫ q, f q := by
  simp only [evenMean, div_eq_mul_inv]
  rw [integral_mul_const, integral_add hf hf.comp_neg, integral_neg_eq_self]
  ring

/-- The sum over the angular orders of a function that vanishes near the optical azimuth. -/
theorem IsolatedOptical.orderSum_regular {ν s₀ ℓ : ℝ} (hν : 0 < ν) (h : IsolatedOptical ν s₀ ℓ)
    (hsin : Real.sin (Real.pi * ν) ≠ 0) (s : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : ∀ q, ℓ < |q| → f (s₀ - s + q) = 0)
    (h0 : f =ᶠ[𝓝 (s₀ - s)] 0) :
    orderSum ν s f = ∫ v, Complex.I * ((angularKernel ν (s + v) : ℂ) * f v) := by
  have hc' : HasCompactSupport fun v => Complex.I * ((angularKernel ν (s + v) : ℂ) * f v) :=
    hc.mul_left.mul_left
  have hcont : Continuous fun v => Complex.I * ((angularKernel ν (s + v) : ℂ) * f v) := by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    by_cases hv : v ∈ tsupport f
    · have h1 : RegularAzimuth ν (s + v) := by
        have h2 : v ≠ s₀ - s := fun h3 => by
          rw [h3] at hv
          exact notMem_tsupport_iff_eventuallyEq.mpr h0 hv
        have h4 : |v - (s₀ - s)| ≤ ℓ := by
          have h5 : IsClosed {v : ℝ | |v - (s₀ - s)| ≤ ℓ} :=
            isClosed_le (by fun_prop) continuous_const
          refine closure_minimal (fun t ht => ?_) h5 hv
          by_contra h6
          refine ht ?_
          have h7 := hs (t - (s₀ - s)) (not_le.mp h6)
          rwa [add_sub_cancel] at h7
        have h5 := h.regular (v - (s₀ - s)) (sub_ne_zero.mpr h2) h4
        have e : s₀ + (v - (s₀ - s)) = s + v := by ring
        rwa [e] at h5
      have h2 := (contDiffOn_angularKernel ν).continuousOn.continuousAt
        ((isOpen_regularAzimuth ν).mem_nhds h1)
      have h3 : ContinuousAt (fun v : ℝ => s + v) v := by fun_prop
      exact continuousAt_const.mul ((Complex.continuous_ofReal.continuousAt.comp
        (ContinuousAt.comp (f := fun v : ℝ => s + v) h2 h3)).mul hf.continuous.continuousAt)
    · have h1 : (fun v => Complex.I * ((angularKernel ν (s + v) : ℂ) * f v)) =ᶠ[𝓝 v]
          fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hv] with y hy
        rw [hy, Pi.zero_apply, mul_zero, mul_zero]
      exact continuousAt_const.congr h1.symm
  have hi := hcont.integrable_of_hasCompactSupport (μ := volume) hc'
  have e (q : ℝ) : Complex.I * ((angularKernel ν (s₀ + q) : ℂ) * f (s₀ - s + q)) =
      Complex.I * ((angularKernel ν (s + (s₀ - s + q)) : ℂ) * f (s₀ - s + q)) := by
    have e1 : s + (s₀ - s + q) = s₀ + q := by ring
    rw [e1]
  rw [h.orderSum_eq hν hsin s hf hc hs, h0.self_of_nhds, Pi.zero_apply, mul_zero, zero_add]
  simp only [e]
  rw [integral_evenMean_eq (hi.comp_add_left (s₀ - s)),
    integral_add_left_eq_self (fun v => Complex.I * ((angularKernel ν (s + v) : ℂ) * f v))]

end HearingTetrahedra.Wave.WedgeFrontPole
