import HearingTetrahedra.Wave.WedgeFrontPole.OrderSum

/-!
# Abel means of the sums over the angular orders

The sum over the angular orders is the limit of its Abel means. An Abel mean is an integral
against a density, which is a combination of Poisson kernels and of conjugate Poisson kernels at
the two optical azimuths.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- One half of the Poisson kernel with ratio `a`. -/
def poissonHalf (a x : ℝ) : ℝ := (1 - a ^ 2) / (2 * sumDenominator a x)

/-- The Poisson kernel in terms of the cosine sum. -/
theorem poissonHalf_eq {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (x : ℝ) :
    poissonHalf a x = 1 / 2 + cosSum a x := by
  have h := (sumDenominator_pos ha ha1 x).ne'
  rw [poissonHalf, cosSum]
  have h2 : sumDenominator a x = 1 - 2 * a * Real.cos x + a ^ 2 := rfl
  field_simp
  rw [h2]
  ring

/-- The trigonometric sums with a ratio below one are continuous. -/
theorem continuous_sums {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    Continuous (cosSum a) ∧ Continuous (sinSum a) := by
  have h1 : Continuous (sumDenominator a) := by
    unfold sumDenominator
    fun_prop
  have h2 (x : ℝ) : sumDenominator a x ≠ 0 := (sumDenominator_pos ha ha1 x).ne'
  constructor
  · unfold cosSum
    exact Continuous.div (by fun_prop) h1 h2
  · unfold sinSum
    exact Continuous.div (by fun_prop) h1 h2

/-- The density of the Abel mean with ratio `a`. -/
def abelDensity (ν a y : ℝ) : ℂ :=
  ((ν / (2 * Real.pi) : ℝ) : ℂ) *
    (((poissonHalf a (ν * (y - Real.pi)) + poissonHalf a (ν * (y + Real.pi)) : ℝ) : ℂ) +
      Complex.I * ((sinSum a (ν * (y - Real.pi)) - sinSum a (ν * (y + Real.pi)) : ℝ) : ℂ))

/-- The product of the phase of an order and a cosine as a combination of cosines and
sines. -/
theorem phase_mul_cos (μ y : ℝ) : phaseExp μ (-Real.pi) * (Real.cos (μ * y) : ℂ) =
    1 / 2 * ((Real.cos (μ * (y - Real.pi)) + Real.cos (μ * (y + Real.pi)) : ℝ) : ℂ) +
      Complex.I / 2 * ((Real.sin (μ * (y - Real.pi)) - Real.sin (μ * (y + Real.pi)) : ℝ) : ℂ) := by
  have h1 : phaseExp μ (-Real.pi) =
      (Real.cos (μ * Real.pi) : ℂ) - (Real.sin (μ * Real.pi) : ℂ) * Complex.I := by
    rw [phaseExp]
    have e : Complex.I * μ * (-Real.pi : ℂ) = ((-(μ * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  rw [h1, mul_sub, mul_add, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
  push_cast
  ring

/-- The density is a sum over the angular orders. -/
theorem hasSum_abelDensity {ν a : ℝ} (ha : 0 < a) (ha1 : a < 1) (y : ℝ) :
    HasSum (fun j : ℕ => ((a ^ (j + 1) : ℝ) : ℂ) * (phaseExp (((j : ℝ) + 1) * ν) (-Real.pi) *
      (Real.cos (((j : ℝ) + 1) * ν * y) : ℂ)))
      (1 / 2 * ((cosSum a (ν * (y - Real.pi)) + cosSum a (ν * (y + Real.pi)) : ℝ) : ℂ) +
        Complex.I / 2 *
          ((sinSum a (ν * (y - Real.pi)) - sinSum a (ν * (y + Real.pi)) : ℝ) : ℂ)) := by
  have h (x : ℝ) := hasSum_trigonometric ha.le ha1 x
  have h1 := Complex.hasSum_ofReal.mpr
    ((h (ν * (y - Real.pi))).1.add (h (ν * (y + Real.pi))).1)
  have h2 := Complex.hasSum_ofReal.mpr
    ((h (ν * (y - Real.pi))).2.sub (h (ν * (y + Real.pi))).2)
  refine (congrArg (fun f => HasSum f _) (funext fun j => ?_)).mpr
    ((h1.mul_left (1 / 2)).add (h2.mul_left (Complex.I / 2)))
  rw [phase_mul_cos]
  simp only [mul_assoc]
  push_cast
  ring

/-- An Abel mean of the sum over the orders is an integral against the density. -/
theorem abel_mean_eq {ν a : ℝ} (ha : 0 < a) (ha1 : a < 1) (s : ℝ) {h : ℝ → ℂ}
    (hh : Continuous h) (hc : HasCompactSupport h) :
    ((ν / Real.pi : ℝ) : ℂ) * (1 / 2 * (∫ v, h v) +
      ∑' j : ℕ, ((a ^ (j + 1) : ℝ) : ℂ) * orderTerm ν s h j) =
        ∫ v, abelDensity ν a (s + v) * h v := by
  have hi : Integrable h := hh.integrable_of_hasCompactSupport hc
  let F : ℕ → ℝ → ℂ := fun j v => ((a ^ (j + 1) : ℝ) : ℂ) *
    (phaseExp (((j : ℝ) + 1) * ν) (-Real.pi) * (Real.cos (((j : ℝ) + 1) * ν * (s + v)) : ℂ)) * h v
  have hcont (j : ℕ) : Continuous (F j) := by
    have h1 : Continuous fun v : ℝ => (Real.cos (((j : ℝ) + 1) * ν * (s + v)) : ℂ) := by fun_prop
    exact (continuous_const.mul (continuous_const.mul h1)).mul hh
  have hF (j : ℕ) : Integrable (F j) := (hcont j).integrable_of_hasCompactSupport hc.mul_left
  have hn (j : ℕ) : ∫ v, ‖F j v‖ ≤ a ^ (j + 1) * ∫ v, ‖h v‖ := by
    rw [← integral_const_mul]
    refine integral_mono (hF j).norm (hi.norm.const_mul _) fun v => ?_
    simp only [F]
    have h6 (μ : ℝ) : ‖phaseExp μ (-Real.pi)‖ = 1 := by
      rw [← Complex.ofReal_neg, phaseExp_ofReal, RowEvaluation.norm_wave]
    rw [norm_mul, norm_mul, norm_mul, h6, Complex.norm_real, Complex.norm_real, one_mul,
      Real.norm_of_nonneg (pow_pos ha _).le, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_of_le_one_right (pow_pos ha _).le (Real.abs_cos_le_one _)
  have hs : Summable fun j => ∫ v, ‖F j v‖ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun v => norm_nonneg _) hn ?_
    refine Summable.mul_right _ ?_
    simpa only [pow_succ] using (summable_geometric_of_lt_one ha.le ha1).mul_right a
  have h1 := (hasSum_integral_of_summable_integral_norm hF hs).tsum_eq
  have h2 (j : ℕ) : ∫ v, F j v = ((a ^ (j + 1) : ℝ) : ℂ) * orderTerm ν s h j := by
    rw [orderTerm, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [F]
    ring
  simp only [h2] at h1
  let G : ℝ → ℂ := fun v => ∑' j, F j v
  have h3 (v : ℝ) : abelDensity ν a (s + v) * h v =
      ((ν / Real.pi : ℝ) : ℂ) * (1 / 2 * h v + G v) := by
    have h4 := ((hasSum_abelDensity (ν := ν) ha ha1 (s + v)).mul_right (h v)).tsum_eq
    simp only [G, F]
    rw [h4, abelDensity, poissonHalf_eq ha.le ha1, poissonHalf_eq ha.le ha1]
    push_cast
    ring
  have hG : Integrable G := by
    have h5 : G = fun v => (1 / 2 * ((cosSum a (ν * (s + v - Real.pi)) +
        cosSum a (ν * (s + v + Real.pi)) : ℝ) : ℂ) + Complex.I / 2 *
          ((sinSum a (ν * (s + v - Real.pi)) - sinSum a (ν * (s + v + Real.pi)) : ℝ) : ℂ)) *
            h v := by
      funext v
      exact ((hasSum_abelDensity (ν := ν) ha ha1 (s + v)).mul_right (h v)).tsum_eq
    obtain ⟨c1, c2⟩ := continuous_sums ha.le ha1
    have l1 : Continuous fun v : ℝ => ν * (s + v - Real.pi) := by fun_prop
    have l2 : Continuous fun v : ℝ => ν * (s + v + Real.pi) := by fun_prop
    rw [h5]
    exact (((continuous_const.mul (Complex.continuous_ofReal.comp
      ((c1.comp l1).add (c1.comp l2)))).add (continuous_const.mul (Complex.continuous_ofReal.comp
        ((c2.comp l1).sub (c2.comp l2))))).mul hh).integrable_of_hasCompactSupport hc.mul_left
  rw [h1]
  simp only [h3]
  rw [integral_const_mul, integral_add (hi.const_mul _) hG, integral_const_mul]

/-- The sum over the orders is the limit of its Abel means. -/
theorem tendsto_abel_mean {ν : ℝ} (hν : 0 < ν) (s : ℝ) {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) :
    Tendsto (fun a => ∫ v, abelDensity ν a (s + v) * h v) (𝓝[<] 1) (𝓝 (orderSum ν s h)) := by
  have hsum := summable_orderTerm hh hc hν s
  have hev : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a ∧ a < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)).and self_mem_nhdsWithin
  have h1 : Tendsto (fun a : ℝ => ∑' j : ℕ, ((a ^ (j + 1) : ℝ) : ℂ) * orderTerm ν s h j)
      (𝓝[<] 1) (𝓝 (∑' j : ℕ, orderTerm ν s h j)) := by
    refine tendsto_tsum_of_dominated_convergence hsum.norm (fun j => ?_) ?_
    · have h2 : Tendsto (fun a : ℝ => ((a ^ (j + 1) : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 1) := by
        have h3 : Continuous fun a : ℝ => ((a ^ (j + 1) : ℝ) : ℂ) := by fun_prop
        have h4 := (h3.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
        simpa using h4
      simpa using h2.mul_const (orderTerm ν s h j)
    · filter_upwards [hev] with a ha j
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos ha.1 _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha.1.le ha.2.le)
  have h2 := (h1.const_add (1 / 2 * ∫ v, h v)).const_mul ((ν / Real.pi : ℝ) : ℂ)
  refine h2.congr' ?_
  filter_upwards [hev] with a ha
  exact abel_mean_eq ha.1 ha.2 s hh.continuous hc

/-- The denominator is bounded below near the pole. -/
theorem sumDenominator_ge_sq {a x : ℝ} (ha : 1 / 2 ≤ a) (hx : |x| ≤ Real.pi) :
    (1 - a) ^ 2 + x ^ 2 / 5 ≤ sumDenominator a x := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq hx
  have hπ : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h2 : x ^ 2 / 5 ≤ 2 / Real.pi ^ 2 * x ^ 2 := by
    have h3 : (1 : ℝ) / 5 ≤ 2 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    nlinarith [sq_nonneg x]
  have h4 : x ^ 2 / 5 ≤ 1 - Real.cos x := by linarith
  have h5 : 0 ≤ x ^ 2 / 5 := by positivity
  unfold sumDenominator
  nlinarith

/-- The Poisson kernel has a simple pole at most, uniformly in the ratio. -/
theorem abs_poissonHalf_mul_le {a x : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hx : |x| ≤ Real.pi) :
    |poissonHalf a x| * |x| ≤ 2 := by
  have h1 := sumDenominator_ge_sq ha hx
  have h2 := sumDenominator_pos (by linarith : 0 ≤ a) ha1 x
  have h3 : 0 < 1 - a ^ 2 := by nlinarith
  rw [poissonHalf, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h4 := sq_nonneg (5 * (1 - a) - 2 * |x|)
  have h5 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h6 := abs_nonneg x
  have h7 : 0 ≤ (1 - a) ^ 2 * |x| := by positivity
  nlinarith

/-- The conjugate Poisson kernel has a simple pole at most, uniformly in the ratio. -/
theorem abs_sinSum_mul_le {a x : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hx : |x| ≤ Real.pi) :
    |sinSum a x| * |x| ≤ 5 := by
  have h1 := sumDenominator_ge_sq ha hx
  have h2 := sumDenominator_pos (by linarith : 0 ≤ a) ha1 x
  rw [sinSum, abs_div, abs_of_pos h2, div_mul_eq_mul_div, div_le_iff₀ h2, abs_mul,
    abs_of_pos (by linarith : 0 < a)]
  have h3 := Real.abs_sin_le_abs (x := x)
  have h4 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h6 := abs_nonneg x
  have h7 : a * |Real.sin x| ≤ |x| := by
    calc _ ≤ 1 * |x| := mul_le_mul ha1.le h3 (abs_nonneg _) (by norm_num)
      _ = |x| := one_mul _
  have h8 := mul_le_mul_of_nonneg_right h7 h6
  nlinarith [sq_nonneg (1 - a)]

/-- The Poisson kernel tends to zero away from the pole. -/
theorem tendsto_poissonHalf {x : ℝ} (hx : 0 < 1 - Real.cos x) :
    Tendsto (fun a => poissonHalf a x) (𝓝[<] 1) (𝓝 0) := by
  have h1 := (tendsto_cosSum hx).const_add (1 / 2)
  have h2 : (1 / 2 : ℝ) + -(1 / 2) = 0 := by norm_num
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos),
    self_mem_nhdsWithin] with a ha ha1
  exact (poissonHalf_eq ha.le ha1 x).symm

/-- The value of the conjugate Poisson kernel at the ratio one. -/
theorem sinSum_one {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    sinSum 1 x = 1 / 2 * (Real.cos (x / 2) / Real.sin (x / 2)) := by
  have h1 : x = 2 * (x / 2) := by ring
  have h2 : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    conv_lhs => rw [h1]
    rw [Real.sin_two_mul]
  have h3 : sumDenominator 1 x = 4 * Real.sin (x / 2) ^ 2 := by
    have h4 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      conv_lhs => rw [h1]
      rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (x / 2)]
      ring
    rw [sumDenominator, h4]
    ring
  rw [sinSum, h2, h3]
  field_simp
  ring

/-- The conjugate parts of the density converge to the angular kernel. -/
theorem angularKernel_eq_sinSum {ν y : ℝ} (h : RegularAzimuth ν y) :
    ν / (2 * Real.pi) * (sinSum 1 (ν * (y - Real.pi)) - sinSum 1 (ν * (y + Real.pi))) =
      angularKernel ν y := by
  obtain ⟨h1, h2⟩ := h.sin_ne_zero
  have e1 : ν * (y - Real.pi) / 2 = -(ν * (Real.pi - y) / 2) := by ring
  have e2 : ν * (y + Real.pi) / 2 = ν * (Real.pi + y) / 2 := by ring
  rw [sinSum_one (by rw [e1, Real.sin_neg]; exact neg_ne_zero.mpr h2),
    sinSum_one (by rwa [e2]), e1, e2, Real.sin_neg, Real.cos_neg, angularKernel_eq_cot h1 h2]
  have hπ := Real.pi_ne_zero
  field_simp
  ring

/-- At a regular azimuth the density converges to the angular kernel. -/
theorem tendsto_abelDensity {ν y : ℝ} (h : RegularAzimuth ν y) :
    Tendsto (fun a => abelDensity ν a y) (𝓝[<] 1) (𝓝 (Complex.I * (angularKernel ν y : ℂ))) := by
  obtain ⟨h1, h2⟩ := h.one_sub_cos_pos
  have e1 : Real.cos (ν * (y - Real.pi)) = Real.cos (ν * (Real.pi - y)) := by
    rw [← Real.cos_neg]
    congr 1
    ring
  have h3 : 0 < 1 - Real.cos (ν * (y - Real.pi)) := by rwa [e1]
  have h4 : 0 < 1 - Real.cos (ν * (y + Real.pi)) := by rwa [add_comm]
  have t1 := (tendsto_poissonHalf h3).add (tendsto_poissonHalf h4)
  have t2 := ((continuousAt_sinSum zero_le_one h3).tendsto.sub
    (continuousAt_sinSum zero_le_one h4).tendsto).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have t3 := ((Complex.continuous_ofReal.tendsto _).comp t1).add
    (((Complex.continuous_ofReal.tendsto _).comp t2).const_mul Complex.I)
  have t4 := t3.const_mul ((ν / (2 * Real.pi) : ℝ) : ℂ)
  refine (congrArg (fun t => Tendsto (fun a => abelDensity ν a y) (𝓝[<] 1) (𝓝 t)) ?_).mpr t4
  rw [← angularKernel_eq_sinSum h]
  push_cast
  ring

end HearingTetrahedra.Wave.WedgeFrontPole
