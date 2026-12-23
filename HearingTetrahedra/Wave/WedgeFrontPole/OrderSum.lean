import HearingTetrahedra.Wave.WedgeFrontPole.OrderError

/-!
# Sums over the angular orders

A function of the angle of a broken line is summed against the angular modes. The sum converges
absolutely for smooth functions with compact support, and it is linear. For one angular order
the superposition of free kernels along the rays is an integral over the circular paths and the
error of the rotation.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The term of the angular order `(j + 1) ν` for a function `h` of the angle. -/
def orderTerm (ν s : ℝ) (h : ℝ → ℂ) (j : ℕ) : ℂ :=
  phaseExp (((j : ℝ) + 1) * ν) (-Real.pi) *
    ∫ v : ℝ, (Real.cos (((j : ℝ) + 1) * ν * (s + v)) : ℂ) * h v

/-- The sum over the angular orders of a function `h` of the angle, at the azimuth `s`. -/
def orderSum (ν s : ℝ) (h : ℝ → ℂ) : ℂ :=
  ((ν / Real.pi : ℝ) : ℂ) * (1 / 2 * (∫ v, h v) + ∑' j : ℕ, orderTerm ν s h j)

/-- A cosine as a combination of two oscillations. -/
theorem cos_eq_wave (μ s v : ℝ) : (Real.cos (μ * (s + v)) : ℂ) =
    1 / 2 * (wave μ s * wave μ v + wave μ (-s) * wave μ (-v)) := by
  simp only [wave]
  rw [← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_cos, Complex.cos]
  have e1 : ((μ * (s + v) : ℝ) : ℂ) * Complex.I =
      Complex.I * ((μ * s : ℝ) : ℂ) + Complex.I * ((μ * v : ℝ) : ℂ) := by
    push_cast
    ring
  have e2 : -((μ * (s + v) : ℝ) : ℂ) * Complex.I =
      Complex.I * ((μ * -s : ℝ) : ℂ) + Complex.I * ((μ * -v : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e1, e2]
  ring

/-- The Fourier integrals of a smooth function with compact support decay. -/
theorem exists_fourier_bound {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : ℝ, 0 < μ → ‖∫ v, wave μ (σ * v) * h v‖ ≤ C / μ ^ 2 := by
  have hd (v : ℝ) : HasDerivAt (fun v : ℝ => σ * v) σ v := by
    simpa using (hasDerivAt_id v).const_mul σ
  have hφ : ContDiff ℝ ∞ fun z : ℝ × ℝ => σ * z.2 := by fun_prop
  obtain ⟨U, hU, h1⟩ := exists_real_decay (volume : Measure ℝ) (p₀ := (0 : ℝ)) hc.isCompact
    isOpen_univ (fun _ _ => mem_univ _) hφ.contDiffOn
      (g := fun z => h z.2) (hh.comp contDiff_snd).contDiffOn
        (Eventually.of_forall fun p q hq => image_eq_zero_of_notMem_tsupport hq)
          fun v _ => Or.inl ⟨1, by
            rw [fderiv_curve (c := fun v : ℝ => v) (hφ.differentiable (by simp) _)
              (hasDerivAt_id v) (hd v)]
            exact hσ⟩
  obtain ⟨C, hC, h2⟩ := h1 2
  exact ⟨C, hC, fun μ hμ => h2 0 (mem_of_mem_nhds hU) μ hμ⟩

/-- The terms of the sum over the orders are bounded by the inverse squares of the orders. -/
theorem exists_orderTerm_bound {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℝ, 0 < ν → ∀ (s : ℝ) (j : ℕ),
      ‖orderTerm ν s h j‖ ≤ C * (1 / (((j : ℝ) + 1) * ν) ^ 2) := by
  obtain ⟨C, hC, h1⟩ := exists_fourier_bound hh hc one_ne_zero
  obtain ⟨D, hD, h2⟩ := exists_fourier_bound hh hc (neg_ne_zero.mpr one_ne_zero)
  refine ⟨C + D, add_nonneg hC hD, fun ν hν s j => ?_⟩
  have hμ : 0 < ((j : ℝ) + 1) * ν := by positivity
  have hw (σ : ℝ) : Integrable fun v => wave (((j : ℝ) + 1) * ν) (σ * v) * h v := by
    have h3 : Continuous fun v : ℝ => σ * v := by fun_prop
    exact (((contDiff_wave _).continuous.comp h3).mul hh.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have h3 := h1 _ hμ
  have h4 := h2 _ hμ
  unfold orderTerm
  generalize ((j : ℝ) + 1) * ν = μ at *
  have h5 : ∫ v : ℝ, (Real.cos (μ * (s + v)) : ℂ) * h v =
      1 / 2 * wave μ s * (∫ v, wave μ (1 * v) * h v) +
        1 / 2 * wave μ (-s) * ∫ v, wave μ (-1 * v) * h v := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hw 1).const_mul _) ((hw (-1)).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    beta_reduce
    rw [cos_eq_wave, one_mul, neg_one_mul]
    ring
  have h6 : phaseExp μ (-Real.pi) = wave μ (-Real.pi) := by
    rw [← phaseExp_ofReal, Complex.ofReal_neg]
  rw [norm_mul, h6, RowEvaluation.norm_wave, one_mul, h5]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, RowEvaluation.norm_wave, mul_one]
  have h7 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h7]
  have h8 : (C + D) * (1 / μ ^ 2) = C / μ ^ 2 + D / μ ^ 2 := by ring
  rw [h8]
  have h9 := norm_nonneg (∫ v, wave μ (1 * v) * h v)
  have h10 := norm_nonneg (∫ v, wave μ (-1 * v) * h v)
  linarith

/-- The sum over the orders converges absolutely for smooth functions with compact support. -/
theorem summable_orderTerm {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) {ν : ℝ}
    (hν : 0 < ν) (s : ℝ) : Summable (orderTerm ν s h) := by
  obtain ⟨C, -, h1⟩ := exists_orderTerm_bound hh hc
  exact ((summable_order_sq ν).mul_left C).of_norm_bounded (h1 ν hν s)

/-- The terms are linear in the function of the angle. -/
theorem orderTerm_sub {f g : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (ν s : ℝ) (j : ℕ) :
    orderTerm ν s (fun v => f v - g v) j = orderTerm ν s f j - orderTerm ν s g j := by
  have hw : Continuous fun v : ℝ => (Real.cos (((j : ℝ) + 1) * ν * (s + v)) : ℂ) := by fun_prop
  have h1 := (hw.mul hf).integrable_of_hasCompactSupport (μ := volume) hfc.mul_left
  have h2 := (hw.mul hg).integrable_of_hasCompactSupport (μ := volume) hgc.mul_left
  rw [orderTerm, orderTerm, orderTerm, ← mul_sub]
  congr 1
  refine Eq.trans ?_ (integral_sub h1 h2)
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  beta_reduce
  ring

/-- The sum over the orders is linear in the function of the angle. -/
theorem orderSum_sub {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {ν : ℝ} (hν : 0 < ν) (s : ℝ) :
    orderSum ν s (fun v => f v - g v) = orderSum ν s f - orderSum ν s g := by
  have h1 := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hfc
  have h2 := hg.continuous.integrable_of_hasCompactSupport (μ := volume) hgc
  simp only [orderSum, orderTerm_sub hf.continuous hfc hg.continuous hgc]
  rw [integral_sub h1 h2, (summable_orderTerm hf hfc hν s).tsum_sub
    (summable_orderTerm hg hgc hν s)]
  ring

/-- For an even function of the angle the azimuth enters through one cosine. -/
theorem orderTerm_even {h : ℝ → ℂ} (hh : Continuous h) (hc : HasCompactSupport h)
    (he : ∀ v, h (-v) = h v) (ν s : ℝ) (j : ℕ) :
    orderTerm ν s h j = (Real.cos (((j : ℝ) + 1) * ν * s) : ℂ) *
      (phaseExp (((j : ℝ) + 1) * ν) (-Real.pi) *
        ∫ v : ℝ, (Real.cos (((j : ℝ) + 1) * ν * v) : ℂ) * h v) := by
  unfold orderTerm
  generalize ((j : ℝ) + 1) * ν = μ
  have hw1 : Continuous fun v : ℝ => (Real.cos (μ * v) : ℂ) := by fun_prop
  have hw2 : Continuous fun v : ℝ => (Real.sin (μ * v) : ℂ) := by fun_prop
  have i1 := (hw1.mul hh).integrable_of_hasCompactSupport (μ := volume) hc.mul_left
  have i2 := (hw2.mul hh).integrable_of_hasCompactSupport (μ := volume) hc.mul_left
  have h0 : ∫ v : ℝ, (Real.sin (μ * v) : ℂ) * h v = 0 := by
    have h1 := integral_neg_eq_self (fun v : ℝ => (Real.sin (μ * v) : ℂ) * h v) volume
    simp only [he, mul_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, integral_neg] at h1
    exact self_eq_neg.mp h1.symm
  have h1 : ∫ v : ℝ, (Real.cos (μ * (s + v)) : ℂ) * h v =
      (Real.cos (μ * s) : ℂ) * (∫ v : ℝ, (Real.cos (μ * v) : ℂ) * h v) -
        (Real.sin (μ * s) : ℂ) * ∫ v : ℝ, (Real.sin (μ * v) : ℂ) * h v := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine Eq.trans ?_ (integral_sub (i1.const_mul _) (i2.const_mul _))
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    beta_reduce
    rw [mul_add, Real.cos_add]
    push_cast
    ring
  rw [h1, h0]
  ring

/-- The weight of a ray after a rotation by a straight angle. -/
theorem cos_rotated (μ v : ℝ) : (Real.cos (μ * (v - Real.pi)) : ℂ) =
    phaseExp μ (-Real.pi) * (Real.cos (μ * v) : ℂ) +
      (Real.sin (Real.pi * μ) : ℂ) * (Complex.I * phaseExp μ (-1 * v)) := by
  have h1 (t : ℝ) : phaseExp μ ((-t : ℝ) : ℂ) =
      (Real.cos (μ * t) : ℂ) - (Real.sin (μ * t) : ℂ) * Complex.I := by
    rw [phaseExp]
    have e : Complex.I * μ * ((-t : ℝ) : ℂ) = ((-(μ * t) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  have h2 := h1 Real.pi
  have h3 := h1 v
  rw [Complex.ofReal_neg] at h2 h3
  rw [neg_one_mul, h2, h3, mul_sub, Real.cos_sub, mul_comm Real.pi μ]
  push_cast
  linear_combination (Complex.sin (μ * Real.pi) * Complex.sin (μ * v)) * Complex.I_sq

/-- The superposition of free kernels along the rays of one order: an integral over the
circular paths near the straight one, and the error of the rotation. -/
theorem integral_ray_order {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : tsupport ρ ⊆ Ioi 0)
    (hχ : Continuous χ) (hχ0 : ∀ v, 1 < v → χ v = 0) {p : FrontParam} {μ K : ℝ}
    (hcirc : ∀ v ∈ Ico 0 Real.pi, (χ v : ℂ) * circleWave ρ p K v = circleWave ρ p K v)
    (hi : IntegrableOn (fun q => (rayWeight μ q : ℂ) * rayKernel (WedgeFrontKernel.timeTest ρ K)
      (rayLength (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2) (2 * (p.1 * p.2.1)) q)) (Ioi (-Real.pi))) :
    ∫ q in Ioi (-Real.pi), (rayWeight μ q : ℂ) * rayKernel (WedgeFrontKernel.timeTest ρ K)
      (rayLength (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2) (2 * (p.1 * p.2.1)) q) =
        phaseExp μ (-Real.pi) * (∫ v in Ioi (0 : ℝ), (Real.cos (μ * v) : ℂ) *
          ((χ v : ℂ) * circleWave ρ p K v)) +
            (Real.sin (Real.pi * μ) : ℂ) * orderError ρ χ p μ K := by
  have hπ := Real.pi_gt_three
  have hcw := continuous_circleWave hρ h0 p K
  let H : ℝ → ℂ := fun v => (χ v : ℂ) * circleWave ρ p K v
  have hH : Continuous H := (Complex.continuous_ofReal.comp hχ).mul hcw
  have hH0 (v : ℝ) (hv : 1 < v) : H v = 0 := by
    simp only [H, hχ0 v hv, Complex.ofReal_zero, zero_mul]
  have hint {w : ℝ → ℂ} (hw : Continuous w) : IntegrableOn (fun v => w v * H v) (Ioi 0) := by
    have h1 : IntegrableOn (fun v => w v * H v) (Icc 0 1) :=
      (hw.mul hH).continuousOn.integrableOn_compact isCompact_Icc
    refine IntegrableOn.of_forall_sdiff_eq_zero h1 measurableSet_Ioi fun t ht => ?_
    have h6 : 1 < t := by
      by_contra h7
      exact ht.2 ⟨le_of_lt ht.1, not_lt.mp h7⟩
    rw [hH0 t h6, mul_zero]
  have w1 : Continuous fun v : ℝ => (Real.cos (μ * v) : ℂ) := by fun_prop
  have w2 : Continuous fun v : ℝ => phaseExp μ (-1 * v) :=
    (contDiff_phaseExp μ).continuous.comp (by fun_prop)
  have w3 : Continuous fun v : ℝ => (Real.cos (μ * (v - Real.pi)) : ℂ) := by fun_prop
  -- The circular rays.
  have c1 : ∫ q in Ioc (-Real.pi) 0, (rayWeight μ q : ℂ) * rayKernel (WedgeFrontKernel.timeTest ρ K)
      (rayLength (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2) (2 * (p.1 * p.2.1)) q) =
        ∫ v in Ioi (0 : ℝ), (Real.cos (μ * (v - Real.pi)) : ℂ) * H v := by
    have e1 : ∫ q in Ioc (-Real.pi) 0, (rayWeight μ q : ℂ) * rayKernel (WedgeFrontKernel.timeTest ρ K)
        (rayLength (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2) (2 * (p.1 * p.2.1)) q) =
          ∫ q in (0 - Real.pi)..(Real.pi - Real.pi),
            (Real.cos (μ * q) : ℂ) * circleWave ρ p K (q + Real.pi) := by
      rw [zero_sub, sub_self, intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
      have e2 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 - 2 * (p.1 * p.2.1) * Real.cos q =
          lengthSquare p (Real.cos (q + Real.pi)) := by
        rw [Real.cos_add_pi, lengthSquare]
        ring
      simp only [rayWeight, rayLength, if_pos hq.2, circleWave, e2]
    rw [e1, ← intervalIntegral.integral_comp_sub_right (fun q => (Real.cos (μ * q) : ℂ) *
      circleWave ρ p K (q + Real.pi)) Real.pi, intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo]
    have e3 : ∫ v in Ioo 0 Real.pi, (Real.cos (μ * (v - Real.pi)) : ℂ) *
        circleWave ρ p K (v - Real.pi + Real.pi) =
          ∫ v in Ioo 0 Real.pi, (Real.cos (μ * (v - Real.pi)) : ℂ) * H v := by
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      simp only [H]
      rw [hcirc v ⟨hv.1.le, hv.2⟩, sub_add_cancel]
    rw [e3]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun t ht => ht.1) fun t ht => ?_).symm
    have h6 : 1 < t := by
      by_contra h7
      exact ht.2 ⟨ht.1, by linarith⟩
    rw [hH0 t h6, mul_zero]
  -- The hyperbolic rays.
  have c2 : ∫ q in Ioi (0 : ℝ), (rayWeight μ q : ℂ) * rayKernel (WedgeFrontKernel.timeTest ρ K)
      (rayLength (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2) (2 * (p.1 * p.2.1)) q) =
        -(Real.sin (Real.pi * μ) : ℂ) *
          ∫ u in Ioi (0 : ℝ), phaseExp μ (Complex.I * u) * hyperWave ρ p K u := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    have h1 : ¬q ≤ 0 := not_le.mpr hq
    have h2 : phaseExp μ (Complex.I * q) = ((Real.exp (-μ * q) : ℝ) : ℂ) := by
      rw [phaseExp, Complex.ofReal_exp]
      congr 1
      push_cast
      linear_combination (μ * q : ℂ) * Complex.I_sq
    simp only [rayWeight, rayLength, if_neg h1, hyperWave, h2, lengthSquare]
    push_cast
    ring
  rw [← Ioc_union_Ioi_eq_Ioi (by linarith : -Real.pi ≤ 0),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi (by linarith))), c1, c2]
  have c3 : ∫ v in Ioi (0 : ℝ), (Real.cos (μ * (v - Real.pi)) : ℂ) * H v =
      phaseExp μ (-Real.pi) * (∫ v in Ioi (0 : ℝ), (Real.cos (μ * v) : ℂ) * H v) +
        (Real.sin (Real.pi * μ) : ℂ) * Complex.I *
          ∫ v in Ioi (0 : ℝ), phaseExp μ (-1 * v) * H v := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine Eq.trans ?_ (integral_add ((hint w1).const_mul _) ((hint w2).const_mul _))
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    beta_reduce
    rw [cos_rotated]
    ring
  rw [c3, orderError]
  ring

end HearingTetrahedra.Wave.WedgeFrontPole
