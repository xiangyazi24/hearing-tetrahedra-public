import HearingTetrahedra.Wave.WedgeFrontKernel.TimeDirections
import HearingTetrahedra.Wave.WedgeFrontPole.QuadrantPhase

/-!
# The error of the rotation for one angular order

Near the straight path, the integral of the oscillation of the path length times the exponential
of an angular order is rotated from the positive real to the positive imaginary hyperbolic
angles. The error decays faster than every power of the sum of the frequency and the order.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The holomorphic integrand of one angular order. -/
def orderIntegrand (p : FrontParam) (μ K : ℝ) (w : ℂ) : ℂ :=
  phaseExp K (frontRoot p w) * phaseExp μ (Complex.I * w) * (frontRoot p w)⁻¹

/-- The integrand of one angular order is holomorphic near the origin. -/
theorem differentiableOn_orderIntegrand {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1)
    (μ K : ℝ) : DifferentiableOn ℂ (orderIntegrand p μ K) (Metric.ball 0 1) := by
  intro w hw
  have h0 : ray (Complex.arg w) * (‖w‖ : ℂ) = w := by
    rw [ray, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have h1 : complexSquare p (Complex.cosh w) ∈ Complex.slitPlane := by
    rw [← h0]
    refine complexSquare_mem hr hr' ?_
    rwa [abs_of_nonneg (norm_nonneg w), ← mem_ball_zero_iff]
  have h2 : DifferentiableAt ℂ (frontRoot p) w := (hasDerivAt_frontRoot h1).differentiableAt
  have h3 : DifferentiableAt ℂ (fun w : ℂ => phaseExp K (frontRoot p w)) w :=
    (h2.const_mul _).cexp
  have h4 : DifferentiableAt ℂ (fun w : ℂ => phaseExp μ (Complex.I * w)) w :=
    ((differentiableAt_id.const_mul Complex.I).const_mul _).cexp
  exact ((h3.mul h4).mul (h2.inv (croot_ne_zero _))).differentiableWithinAt

/-- The integral over a rotated half line decays, uniformly in the angle. -/
theorem exists_quadrant_decay {p₀ : FrontParam} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1) {c : ℝ}
    (hc : 0 < c) (hc1 : 2 * c < 1) :
    ∃ U ∈ 𝓝 p₀, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ U, ∀ θ ∈ Icc 0 (Real.pi / 2),
      ∀ μ : ℝ, 0 ≤ μ → ∀ K : ℝ, 0 < K →
        ‖∫ t, phaseExp K (quadrantPhase ((p, θ), t)) * phaseExp μ (quadrantOrder ((p, θ), t)) *
          quadrantAmplitude c ((p, θ), t)‖ ≤ C / (K + μ) ^ N := by
  have hL (t : ℝ) (ht : t ∈ Icc c (2 * c)) : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨hc.trans_le ht.1, ht.2.trans_lt hc1⟩
  have hLa (t : ℝ) (ht : t ∈ Icc c (2 * c)) : |t| < 1 := by
    rw [abs_of_pos (hL t ht).1]
    exact (hL t ht).2
  have a1 : ContinuousAt (fun p : FrontParam => p.1) p₀ := by fun_prop
  have a2 : ContinuousAt (fun p : FrontParam => p.2.1) p₀ := by fun_prop
  refine exists_order_decay volume isCompact_Icc isCompact_Icc isOpen_quadrantDomain
    (fun θ _ t ht => complexSquare_mem hr hr' (hLa t ht)) contDiffOn_quadrantPhase
      contDiff_quadrantOrder.contDiffOn (contDiffOn_quadrantAmplitude c)
        (fun θ _ => Eventually.of_forall fun z t ht => ?_) ?_
          (fun θ hθ t ht a ha => Or.inl ⟨1, quadrant_nonstationary hr hr' hθ (hL t ht) ha⟩)
  · rw [quadrantAmplitude, deriv_rise_eq_zero hc ht, Complex.ofReal_zero, zero_mul]
  · filter_upwards [a1.eventually_const_lt hr, a2.eventually_const_lt hr'] with p h1 h2 θ hθ t ht
    refine ⟨frontRoot_im_nonneg h1 h2 hθ (hLa t ht), ?_⟩
    have h3 : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have h4 : (quadrantOrder ((p, θ), t)).im = t * Real.cos θ := by
      rw [quadrantOrder, Complex.I_mul_im]
      simp only [ray_mul_eq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [h4]
    exact mul_nonneg (hL t ht).1.le h3

/-- The rotation of the half line for one angular order. -/
theorem orderRapid_rotation {p₀ : FrontParam} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1) {c : ℝ}
    (hc : 0 < c) (hc1 : 2 * c < 1) :
    OrderRapid p₀ fun p μ K =>
      (∫ t in (0 : ℝ)..(2 * c), ((1 - rise c t : ℝ) : ℂ) *
        (Complex.I * orderIntegrand p μ K (Complex.I * t))) -
          ∫ t in (0 : ℝ)..(2 * c), ((1 - rise c t : ℝ) : ℂ) * orderIntegrand p μ K t := by
  have hπ : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  obtain ⟨U, hU, h⟩ := exists_quadrant_decay hr hr' hc hc1
  have a1 : ContinuousAt (fun p : FrontParam => p.1) p₀ := by fun_prop
  have a2 : ContinuousAt (fun p : FrontParam => p.2.1) p₀ := by fun_prop
  refine ⟨_, inter_mem hU ((a1.eventually_const_lt hr).and (a2.eventually_const_lt hr')),
    fun N => ?_⟩
  obtain ⟨C, hC, h1⟩ := h N
  refine ⟨C * (Real.pi / 2), by positivity, fun p hp μ hμ K hK => ?_⟩
  have hχ : ContDiff ℝ ∞ fun t : ℝ => ((1 - rise c t : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_rise c))
  have hd (t : ℝ) : deriv (fun t : ℝ => ((1 - rise c t : ℝ) : ℂ)) t =
      -((deriv (rise c) t : ℝ) : ℂ) := by
    have h3 := ((contDiff_rise c).differentiable (by simp) t).hasDerivAt
    have h4 := (h3.const_sub 1).ofReal_comp
    rw [h4.deriv, Complex.ofReal_neg]
  have h2 := rotate_half_line (a := 2 * c) (differentiableOn_orderIntegrand hp.2.1 hp.2.2 μ K) hχ
    (by linarith) hc1 (by rw [rise_eq_one hc le_rfl, sub_self, Complex.ofReal_zero])
  beta_reduce
  rw [h2, norm_neg, norm_mul, Complex.norm_I, one_mul]
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi / 2)
    (C := C / (K + μ) ^ N) (f := fun θ => ∫ t in (0 : ℝ)..(2 * c),
      deriv (fun t : ℝ => ((1 - rise c t : ℝ) : ℂ)) t *
        ((t : ℂ) * (ray θ * orderIntegrand p μ K (ray θ * t)))) fun θ hθ => by
    rw [uIoc_of_le hπ] at hθ
    have h4 := h1 p hp.1 θ (Ioc_subset_Icc_self hθ) μ hμ K hK
    rw [integral_eq_interval (a := 0) (b := 2 * c) (by linarith) fun t ht => ?_] at h4
    · rw [← norm_neg, ← intervalIntegral.integral_neg] at h4
      refine (congrArg norm (intervalIntegral.integral_congr fun t _ => ?_)).trans_le h4
      simp only [hd, orderIntegrand, quadrantAmplitude, quadrantPhase, quadrantOrder]
      ring
    · rw [quadrantAmplitude, deriv_rise_eq_zero hc fun h5 =>
        ht ⟨hc.trans_le h5.1, h5.2⟩, Complex.ofReal_zero, zero_mul, mul_zero]
  refine h3.trans_eq ?_
  rw [sub_zero, abs_of_nonneg hπ]
  ring

end HearingTetrahedra.Wave.WedgeFrontPole
