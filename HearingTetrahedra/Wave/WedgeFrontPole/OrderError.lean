import HearingTetrahedra.Wave.WedgeFrontPole.OrderFar
import HearingTetrahedra.Wave.WedgeFrontPole.QuadrantError

/-!
# The hyperbolic paths of one angular order

For one angular order the integral over the hyperbolic paths equals `i` times an integral over
the circular paths near the straight one, up to every power of the sum of the frequency and the
order. The statement does not involve the azimuths, so it also holds at the optical ones.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The free kernel at the length of a circular path. -/
def circleWave (ρ : ℝ → ℝ) (p : FrontParam) (K v : ℝ) : ℂ :=
  rayKernel (WedgeFrontKernel.timeTest ρ K) (Real.sqrt (lengthSquare p (Real.cos v)))

/-- The free kernel at the length of a hyperbolic path. -/
def hyperWave (ρ : ℝ → ℝ) (p : FrontParam) (K v : ℝ) : ℂ :=
  rayKernel (WedgeFrontKernel.timeTest ρ K) (Real.sqrt (lengthSquare p (Real.cosh v)))

/-- The difference of the circular and the hyperbolic paths for one angular order. -/
def orderError (ρ χ : ℝ → ℝ) (p : FrontParam) (μ K : ℝ) : ℂ :=
  Complex.I * (∫ v in Ioi (0 : ℝ), phaseExp μ (-1 * v) * ((χ v : ℂ) * circleWave ρ p K v)) -
    ∫ u in Ioi (0 : ℝ), phaseExp μ (Complex.I * u) * hyperWave ρ p K u

section Regular

variable {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : tsupport ρ ⊆ Ioi 0)

include hρ h0

/-- The free kernel is continuous along the circular paths. -/
theorem continuous_circleWave (p : FrontParam) (K : ℝ) : Continuous (circleWave ρ p K) := by
  have h1 : Continuous fun v : ℝ => Real.sqrt (lengthSquare p (Real.cos v)) := by
    unfold lengthSquare
    fun_prop
  exact (contDiff_rayKernel (contDiff_timeTest hρ K)
    ((tsupport_timeTest_subset ρ K).trans h0)).continuous.comp h1

/-- The free kernel is continuous along the hyperbolic paths. -/
theorem continuous_hyperWave (p : FrontParam) (K : ℝ) : Continuous (hyperWave ρ p K) := by
  have h1 : Continuous fun v : ℝ => Real.sqrt (lengthSquare p (Real.cosh v)) := by
    have := Real.continuous_cosh
    unfold lengthSquare
    fun_prop
  exact (contDiff_rayKernel (contDiff_timeTest hρ K)
    ((tsupport_timeTest_subset ρ K).trans h0)).continuous.comp h1

end Regular

/-- Long hyperbolic paths lie beyond the support of the time cutoff. -/
theorem exists_hyperbolic_bound {ρ : ℝ → ℝ} (hc : HasCompactSupport ρ) {p₀ : FrontParam}
    (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1) :
    ∃ M : ℝ, ∀ᶠ p in 𝓝 p₀, ∀ u : ℝ, M < u →
      Real.sqrt (lengthSquare p (Real.cosh u)) ∉ tsupport ρ := by
  classical
  obtain ⟨M, hM⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hz (t : ℝ) (ht : max M 0 + 1 ≤ t) : t ∉ tsupport ρ := by
    intro h2
    have h3 := hM h2
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h3
    linarith [le_abs_self t, le_max_left M 0]
  obtain ⟨U, -, hU⟩ := eventually_cutoff_zero (σ := fun t => if t ∈ tsupport ρ then 1 else 0)
    hr hr' (T := max M 0 + 1) fun t ht => if_neg (hz t ht)
  refine ⟨U, hU.mono fun p hp u hu h => ?_⟩
  have h1 := hp u (hu.trans_le (le_abs_self u))
  rw [if_pos h] at h1
  exact one_ne_zero h1

/-- A continuous function on an interval that vanishes outside is integrable. -/
theorem integrable_of_interval {f : ℝ → ℂ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ t, t ∉ Icc a b → f t = 0) : Integrable f := by
  have h1 : support f ⊆ Icc a b := fun t ht => by
    by_contra h
    exact ht (h0 t h)
  exact (integrableOn_iff_integrable_of_support_subset h1).mp
    (hf.integrableOn_compact isCompact_Icc)

/-- A half line integral split by the smooth step. -/
theorem integral_split {f : ℝ → ℂ} (hf : Continuous f) {M : ℝ} (hM : ∀ t, M < t → f t = 0)
    {c : ℝ} (hc : 0 < c) : ∫ t in Ioi (0 : ℝ), f t =
      (∫ t in (0 : ℝ)..(2 * c), ((1 - rise c t : ℝ) : ℂ) * f t) +
        ∫ t, ((rise c t : ℝ) : ℂ) * f t := by
  have hR : Continuous fun t : ℝ => ((rise c t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (contDiff_rise c).continuous
  have h2 : Integrable fun t => ((rise c t : ℝ) : ℂ) * f t := by
    refine integrable_of_interval (a := 0) (b := M) (hR.mul hf).continuousOn fun t ht => ?_
    by_cases h1 : t ≤ 0
    · rw [rise_eq_zero hc (h1.trans hc.le), Complex.ofReal_zero, zero_mul]
    · rw [hM t (by
        by_contra h3
        exact ht ⟨(not_le.mp h1).le, not_lt.mp h3⟩), mul_zero]
  have h3 : ∫ t, ((rise c t : ℝ) : ℂ) * f t = ∫ t in Ioi (0 : ℝ), ((rise c t : ℝ) : ℂ) * f t := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    rw [rise_eq_zero hc ((not_lt.mp ht).trans hc.le), Complex.ofReal_zero, zero_mul]
  have hD : Continuous fun t : ℝ => ((1 - rise c t : ℝ) : ℂ) * f t :=
    (Complex.continuous_ofReal.comp (continuous_const.sub (contDiff_rise c).continuous)).mul hf
  have h4 : IntegrableOn (fun t => ((1 - rise c t : ℝ) : ℂ) * f t) (Ioi 0) := by
    have h5 : IntegrableOn (fun t => ((1 - rise c t : ℝ) : ℂ) * f t) (Icc 0 (2 * c)) :=
      hD.continuousOn.integrableOn_compact isCompact_Icc
    refine IntegrableOn.of_forall_sdiff_eq_zero h5 measurableSet_Ioi fun t ht => ?_
    have h6 : 2 * c < t := by
      by_contra h7
      exact ht.2 ⟨le_of_lt ht.1, not_lt.mp h7⟩
    rw [rise_eq_one hc h6.le, sub_self, Complex.ofReal_zero, zero_mul]
  have h5 : ∫ t in Ioi (0 : ℝ), ((1 - rise c t : ℝ) : ℂ) * f t =
      ∫ t in (0 : ℝ)..(2 * c), ((1 - rise c t : ℝ) : ℂ) * f t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun t ht => ht.1) fun t ht => ?_
    have h6 : 2 * c < t := by
      by_contra h7
      exact ht.2 ⟨ht.1, not_lt.mp h7⟩
    rw [rise_eq_one hc h6.le, sub_self, Complex.ofReal_zero, zero_mul]
  rw [h3, ← h5, ← integral_add h4 h2.integrableOn]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  beta_reduce
  push_cast
  ring

/-- The free kernel along a family of paths as a combination of two oscillatory integrals. -/
theorem integral_rayKernel_combination {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (K : ℝ) {l w : ℝ → ℝ}
    {e : ℝ → ℂ} {a b : ℝ} (he : Continuous e) (hw : ContinuousOn w (Icc a b))
    (hw0 : ∀ t, t ∉ Icc a b → w t = 0 ∨ l t ∉ tsupport ρ) (hl : ContinuousOn l (Icc a b))
    (hl0 : ∀ t ∈ Icc a b, l t ≠ 0) :
    ∫ t, (w t : ℂ) * (e t * rayKernel (WedgeFrontKernel.timeTest ρ K) (l t)) =
      -(1 / (2 * Real.pi)) * (∫ t, wave K (l t) * e t * ((w t * (deriv ρ (l t) / l t) : ℝ) : ℂ)) +
        -(Complex.I * K / (2 * Real.pi)) *
          ∫ t, wave K (l t) * e t * ((w t * (ρ (l t) / l t) : ℝ) : ℂ) := by
  have key (σ : ℝ → ℝ) (hσ : Continuous σ) (hs : tsupport σ ⊆ tsupport ρ) :
      Integrable fun t => wave K (l t) * e t * ((w t * (σ (l t) / l t) : ℝ) : ℂ) := by
    refine integrable_of_interval (a := a) (b := b) ?_ fun t ht => ?_
    · have h1 : ContinuousOn (fun t => w t * (σ (l t) / l t)) (Icc a b) :=
        hw.mul ((hσ.comp_continuousOn hl).div hl hl0)
      exact (((contDiff_wave K).continuous.comp_continuousOn hl).mul he.continuousOn).mul
        (Complex.continuous_ofReal.comp_continuousOn h1)
    · rcases hw0 t ht with h | h
      · rw [h, zero_mul, Complex.ofReal_zero, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport fun h1 => h (hs h1), zero_div, mul_zero,
          Complex.ofReal_zero, mul_zero]
  have i1 := (key _ (hρ.continuous_deriv (by simp)) tsupport_deriv_subset).const_mul
    (-(1 / (2 * Real.pi)) : ℂ)
  have i2 := (key _ hρ.continuous subset_rfl).const_mul (-(Complex.I * K / (2 * Real.pi)))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  beta_reduce
  rw [rayKernel_timeTest hρ]
  push_cast
  ring

/-- Near the straight path both cutoffs equal one. -/
def NearRegular (ρ χ : ℝ → ℝ) (z : FrontParam × ℝ) : Prop :=
  0 < z.1.1 ∧ 0 < z.1.2.1 ∧ ρ =ᶠ[𝓝 (Real.sqrt (lengthSquare z.1 (Real.cosh z.2)))] 1 ∧
    ρ =ᶠ[𝓝 (Real.sqrt (lengthSquare z.1 (Real.cos z.2)))] 1 ∧ χ z.2 = 1

/-- The cutoffs equal one on a uniform interval. -/
theorem eventually_nearRegular {ρ χ : ℝ → ℝ} {p₀ : FrontParam} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) (hρ : ρ =ᶠ[𝓝 (straightLength p₀)] 1) (hχ : χ =ᶠ[𝓝 0] 1) :
    ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)), NearRegular ρ χ z := by
  have a2 : ContinuousAt (fun z : FrontParam × ℝ => z.1.1) (p₀, 0) := by fun_prop
  have a3 : ContinuousAt (fun z : FrontParam × ℝ => z.1.2.1) (p₀, 0) := by fun_prop
  have hρ' := hρ.eventuallyEq_nhds
  have e4 : ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)),
      ρ =ᶠ[𝓝 (Real.sqrt (lengthSquare z.1 (Real.cosh z.2)))] 1 := by
    have h2 := (Real.continuous_sqrt.comp contDiff_farSquare.continuous).tendsto (p₀, (0 : ℝ))
    have h3 : (Real.sqrt ∘ fun z : FrontParam × ℝ => lengthSquare z.1 (Real.cosh z.2)) (p₀, 0) =
        straightLength p₀ := by simp [straightLength]
    rw [h3] at h2
    exact h2.eventually hρ'
  have e5 : ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)),
      ρ =ᶠ[𝓝 (Real.sqrt (lengthSquare z.1 (Real.cos z.2)))] 1 := by
    have h2 := (Real.continuous_sqrt.comp contDiff_circleSquare.continuous).tendsto (p₀, (0 : ℝ))
    have h3 : (Real.sqrt ∘ fun z : FrontParam × ℝ => lengthSquare z.1 (Real.cos z.2)) (p₀, 0) =
        straightLength p₀ := by simp [straightLength]
    rw [h3] at h2
    exact h2.eventually hρ'
  have e6 : ∀ᶠ z : FrontParam × ℝ in 𝓝 (p₀, (0 : ℝ)), χ z.2 = 1 := by
    have h2 : Tendsto (fun z : FrontParam × ℝ => z.2) (𝓝 (p₀, 0)) (𝓝 0) := continuousAt_snd
    exact h2.eventually hχ
  filter_upwards [a2.eventually_const_lt hr, a3.eventually_const_lt hr', e4, e5, e6]
    with z h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The circular part near the straight path is the rotated integrand. -/
theorem near_circle {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {p : FrontParam} {v : ℝ}
    (hv : NearRegular ρ χ (p, v)) (hv1 : |v| < 1) (μ K : ℝ) :
    Complex.I * (phaseExp μ (-1 * v) * ((χ v : ℂ) * circleWave ρ p K v)) =
      -(Complex.I * K / (2 * Real.pi)) * (Complex.I * orderIntegrand p μ K (Complex.I * v)) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := hv
  have h6 := abs_lt.mp hv1
  have h7 : 0 < lengthSquare p (Real.cos v) := lengthSquare_pos h1 h2
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
  have h8 : Complex.I * (Complex.I * (v : ℂ)) = -1 * v := by
    rw [← mul_assoc, Complex.I_mul_I]
  simp only at h4 h5
  rw [circleWave, rayKernel_of_one hρ h4, orderIntegrand, frontRoot_imaginary h7, h8, h5,
    Complex.ofReal_one]
  ring

/-- The hyperbolic part near the straight path is the integrand on the real axis. -/
theorem near_hyperbolic {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {p : FrontParam} {v : ℝ}
    (hv : NearRegular ρ χ (p, v)) (μ K : ℝ) :
    phaseExp μ (Complex.I * v) * hyperWave ρ p K v =
      -(Complex.I * K / (2 * Real.pi)) * orderIntegrand p μ K v := by
  obtain ⟨h1, h2, h3, -, -⟩ := hv
  simp only at h3
  rw [hyperWave, rayKernel_of_one hρ h3, orderIntegrand, frontRoot_ofReal h1 h2]
  ring

/-- For one angular order the difference of the circular and the hyperbolic paths decays
faster than every power of the sum of the frequency and the order. -/
theorem orderRapid_orderError {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (h0 : tsupport ρ ⊆ Ioi 0) (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ v, 1 < v → χ v = 0)
    {p₀ : FrontParam} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1)
    (hρ1 : ρ =ᶠ[𝓝 (straightLength p₀)] 1) (hχ1 : χ =ᶠ[𝓝 0] 1) :
    OrderRapid p₀ (orderError ρ χ) := by
  have hπ := Real.pi_gt_three
  obtain ⟨η, hη, hnear⟩ := exists_uniform_ball (eventually_nearRegular hr hr' hρ1 hχ1)
  obtain ⟨c, hc0, hcη, hc1⟩ : ∃ c : ℝ, 0 < c ∧ 2 * c < η ∧ 2 * c < 1 :=
    ⟨min η 1 / 4, by have := lt_min hη one_pos; linarith,
      by linarith [min_le_left η 1, lt_min hη one_pos],
        by linarith [min_le_right η 1, lt_min hη one_pos]⟩
  have hdρ : ContDiff ℝ ∞ (deriv ρ) := by simpa using hρ.iterate_deriv 1
  obtain ⟨M₀, hM₀⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hz (t : ℝ) (ht : max M₀ 0 + 1 ≤ t) : t ∉ tsupport ρ := by
    intro h2
    have h3 := hM₀ h2
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h3
    linarith [le_abs_self t, le_max_left M₀ 0]
  obtain ⟨M, hM⟩ := exists_hyperbolic_bound hc hr hr'
  have g (a : ℂ) := fun (p : FrontParam) (μ K : ℝ) (_ : 0 ≤ μ) (hK : 0 < K) =>
    (show ‖a * (K : ℂ)‖ ≤ ‖a‖ * K ^ 1 by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK.le, pow_one])
  have r0 := (orderRapid_rotation hr hr' hc0 hc1).mul_growth
    (c := fun _ _ K => -(Complex.I / (2 * Real.pi)) * K) (m := 1)
      fun p μ hμ K hK => g _ p μ K hμ hK
  have r1 := (orderRapid_circle hr hr' hc0 hχ hχ0 hdρ).const_mul
    (-(Complex.I / (2 * Real.pi)))
  have r2 := (orderRapid_circle hr hr' hc0 hχ hχ0 hρ).mul_growth
    (c := fun _ _ K => (1 / (2 * Real.pi)) * K) (m := 1) fun p μ hμ K hK => g _ p μ K hμ hK
  have r3 := (orderRapid_hyperbolic hr hr' hc0 hdρ (T := max M₀ 0 + 1) fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => hz t ht (tsupport_deriv_subset h)).const_mul
      (1 / (2 * Real.pi))
  have r4 := (orderRapid_hyperbolic hr hr' hc0 hρ (T := max M₀ 0 + 1) fun t ht =>
    image_eq_zero_of_notMem_tsupport (hz t ht)).mul_growth
      (c := fun _ _ K => (Complex.I / (2 * Real.pi)) * K) (m := 1)
        fun p μ hμ K hK => g _ p μ K hμ hK
  refine ((r0.add (r1.add r2)).add (r3.add r4)).congr ?_
  filter_upwards [hnear, hM] with p hp hpM μ _ K _
  have hpos := hp 0 (by simpa using hη)
  have hpr : 0 < p.1 := hpos.1
  have hpr' : 0 < p.2.1 := hpos.2.1
  have he (s : ℂ) : Continuous fun v : ℝ => phaseExp μ (s * v) :=
    (contDiff_phaseExp μ).continuous.comp (continuous_const.mul Complex.continuous_ofReal)
  have hcw := continuous_circleWave hρ h0 p K
  have hhw := continuous_hyperWave hρ h0 p K
  have hχc : Continuous fun v : ℝ => (χ v : ℂ) := Complex.continuous_ofReal.comp hχ.continuous
  have s1 := integral_split (f := fun t : ℝ => phaseExp μ (-1 * t) * ((χ t : ℂ) *
    circleWave ρ p K t)) ((he (-1)).mul (hχc.mul hcw)) (M := 1)
    (fun t ht => by rw [hχ0 t ht, Complex.ofReal_zero, zero_mul, mul_zero]) hc0
  have s2 := integral_split (f := fun t : ℝ => phaseExp μ (Complex.I * t) * hyperWave ρ p K t)
    ((he Complex.I).mul hhw) (M := M)
    (fun t ht => by
      rw [hyperWave, rayKernel_eq_zero fun h => hpM t ht (tsupport_timeTest_subset ρ K h),
        mul_zero]) hc0
  rw [orderError, s1, s2]
  have hmem (t : ℝ) (ht : t ∈ uIcc 0 (2 * c)) : |t| < η ∧ |t| < 1 := by
    rw [uIcc_of_le (by linarith)] at ht
    rw [abs_of_nonneg ht.1]
    exact ⟨ht.2.trans_lt hcη, ht.2.trans_lt hc1⟩
  have n1 : Complex.I * (∫ t in (0 : ℝ)..(2 * c), ((1 - rise c t : ℝ) : ℂ) *
      (phaseExp μ (-1 * t) * ((χ t : ℂ) * circleWave ρ p K t))) =
        -(Complex.I * K / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * c), ((1 - rise c t : ℝ) : ℂ) *
          (Complex.I * orderIntegrand p μ K (Complex.I * t)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have h1 := near_circle hρ (hp t (hmem t ht).1) (hmem t ht).2 μ K
    linear_combination ((1 - rise c t : ℝ) : ℂ) * h1
  have n2 : ∫ t in (0 : ℝ)..(2 * c), ((1 - rise c t : ℝ) : ℂ) *
      (phaseExp μ (Complex.I * t) * hyperWave ρ p K t) =
        -(Complex.I * K / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * c), ((1 - rise c t : ℝ) : ℂ) *
          orderIntegrand p μ K t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have h1 := near_hyperbolic hρ (hp t (hmem t ht).1) μ K
    linear_combination ((1 - rise c t : ℝ) : ℂ) * h1
  have lc : Continuous fun v : ℝ => Real.sqrt (lengthSquare p (Real.cos v)) := by
    unfold lengthSquare
    fun_prop
  have lh : Continuous fun v : ℝ => Real.sqrt (lengthSquare p (Real.cosh v)) := by
    have := Real.continuous_cosh
    unfold lengthSquare
    fun_prop
  have z1 (t : ℝ) (ht : t ∉ Icc c 1) : rise c t * χ t = 0 := by
    by_cases h1 : t ≤ c
    · rw [rise_eq_zero hc0 h1, zero_mul]
    · have h2 : 1 < t := by
        by_contra h3
        exact ht ⟨(not_le.mp h1).le, not_lt.mp h3⟩
      rw [hχ0 t h2, mul_zero]
  have z2 (t : ℝ) (ht : t ∈ Icc c 1) : Real.sqrt (lengthSquare p (Real.cos t)) ≠ 0 :=
    (Real.sqrt_pos.mpr (lengthSquare_pos hpr hpr' (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ht.1], by linarith [ht.2]⟩))).ne'
  have z3 (t : ℝ) (ht : t ∉ Icc c M) :
      rise c t = 0 ∨ Real.sqrt (lengthSquare p (Real.cosh t)) ∉ tsupport ρ := by
    by_cases h1 : t ≤ c
    · exact Or.inl (rise_eq_zero hc0 h1)
    · right
      refine hpM t ?_
      by_contra h3
      exact ht ⟨(not_le.mp h1).le, not_lt.mp h3⟩
  have f1 := integral_rayKernel_combination hρ K (he (-1)) (w := fun v => rise c v * χ v)
    ((contDiff_rise c).continuous.mul hχ.continuous).continuousOn (fun t ht => Or.inl (z1 t ht))
      lc.continuousOn z2
  have f2 := integral_rayKernel_combination hρ K (he Complex.I) (w := rise c)
    (contDiff_rise c).continuous.continuousOn z3 lh.continuousOn fun t _ =>
      (Real.sqrt_pos.mpr (lengthSquare_pos hpr hpr' (Real.cosh_pos t))).ne'
  have f3 : ∫ t : ℝ, ((rise c t : ℝ) : ℂ) *
      (phaseExp μ (-1 * t) * ((χ t : ℂ) * circleWave ρ p K t)) =
        ∫ t : ℝ, ((rise c t * χ t : ℝ) : ℂ) * (phaseExp μ (-1 * t) *
          rayKernel (WedgeFrontKernel.timeTest ρ K) (Real.sqrt (lengthSquare p (Real.cos t)))) := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    beta_reduce
    rw [circleWave]
    push_cast
    ring
  simp only [hyperWave] at n2 ⊢
  rw [mul_add, n1, n2, f3, f1, f2]
  linear_combination (-(K : ℂ) / (2 * Real.pi) * ∫ v : ℝ,
    wave K (Real.sqrt (lengthSquare p (Real.cos v))) * phaseExp μ (-1 * v) *
      ((rise c v * χ v * (ρ (Real.sqrt (lengthSquare p (Real.cos v))) /
        Real.sqrt (lengthSquare p (Real.cos v))) : ℝ) : ℂ)) * Complex.I_sq

end HearingTetrahedra.Wave.WedgeFrontPole
