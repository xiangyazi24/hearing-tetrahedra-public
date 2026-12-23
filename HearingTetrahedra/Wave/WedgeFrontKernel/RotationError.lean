import HearingTetrahedra.Wave.WedgeFrontKernel.FrontRoot

/-!
# The error of the rotation of the hyperbolic paths

The integrals of the wedge function against the oscillation of the path length, along the real
and along the imaginary hyperbolic angles, agree up to every power of the frequency, uniformly
near one value of the parameters.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The holomorphic integrand of the hyperbolic paths. -/
def frontIntegrandAt (ν : ℝ) (p : FrontParam) (K : ℝ) (w : ℂ) : ℂ :=
  phaseExp K (frontRoot p w) * frontAmplitude ν (p, w)

/-- The integrand is holomorphic where the parameters are regular. -/
theorem differentiableAt_frontIntegrand {ν : ℝ} {p : FrontParam} {w : ℂ}
    (h : (p, w) ∈ frontDomain ν) (K : ℝ) : DifferentiableAt ℂ (frontIntegrandAt ν p K) w := by
  have h1 : DifferentiableAt ℂ (frontRoot p) w := (hasDerivAt_frontRoot h.1).differentiableAt
  have hc : DifferentiableAt ℂ (fun w : ℂ => Complex.cosh (ν * w)) w :=
    (Complex.differentiable_cosh _).comp w ((differentiable_const _).mul differentiable_id w)
  have h2 : DifferentiableAt ℂ (hyperKernel ν p.2.2.2) w := by
    unfold hyperKernel
    exact (((differentiableAt_const _).div (hc.sub (differentiableAt_const _)) h.2.1).add
      ((differentiableAt_const _).div (hc.sub (differentiableAt_const _)) h.2.2)).const_mul _
  exact ((h1.const_mul _).cexp).mul (h2.mul (h1.inv (croot_ne_zero _)))

/-- The amplitude of the rotated contour in the parameters, the angle and the radius. -/
def rotatedAmplitude (ν : ℝ) (χ : ℝ → ℂ) (z : (FrontParam × ℝ) × ℝ) : ℂ :=
  deriv χ z.2 * ((z.2 : ℂ) * (ray z.1.2 * frontAmplitude ν (z.1.1, ray z.1.2 * z.2)))

/-- The point of the regular domain on the rotated contour. -/
def rotatedPoint (z : (FrontParam × ℝ) × ℝ) : FrontParam × ℂ := (z.1.1, ray z.1.2 * z.2)

/-- The rotated point depends smoothly on its parameters. -/
theorem contDiff_rotatedPoint : ContDiff ℝ ∞ rotatedPoint :=
  (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_ray.comp (contDiff_snd.comp contDiff_fst)).mul
      (Complex.ofRealCLM.contDiff.comp contDiff_snd))

/-- The phase of the rotated contour. -/
def rotatedPhase (z : (FrontParam × ℝ) × ℝ) : ℂ := frontRoot (rotatedPoint z).1 (rotatedPoint z).2

/-- The regular domain of the rotated contour. -/
def rotatedDomain (ν : ℝ) : Set ((FrontParam × ℝ) × ℝ) := rotatedPoint ⁻¹' frontDomain ν

/-- The regular domain of the rotated contour is open. -/
theorem isOpen_rotatedDomain (ν : ℝ) : IsOpen (rotatedDomain ν) :=
  (isOpen_frontDomain ν).preimage contDiff_rotatedPoint.continuous

/-- The phase of the rotated contour is smooth. -/
theorem contDiffOn_rotatedPhase (ν : ℝ) : ContDiffOn ℝ ∞ rotatedPhase (rotatedDomain ν) :=
  (contDiffOn_frontRoot ν).comp contDiff_rotatedPoint.contDiffOn fun _ hz => hz

/-- The amplitude of the rotated contour is smooth. -/
theorem contDiffOn_rotatedAmplitude (ν : ℝ) {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiffOn ℝ ∞ (rotatedAmplitude ν χ) (rotatedDomain ν) := by
  have hdχ : ContDiff ℝ ∞ (deriv χ) := by simpa using hχ.iterate_deriv 1
  have h1 : ContDiffOn ℝ ∞ (fun z => frontAmplitude ν (rotatedPoint z)) (rotatedDomain ν) :=
    (contDiffOn_frontAmplitude ν).comp contDiff_rotatedPoint.contDiffOn fun _ hz => hz
  have h2 : ContDiff ℝ ∞ fun z : (FrontParam × ℝ) × ℝ => deriv χ z.2 := hdχ.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun z : (FrontParam × ℝ) × ℝ => (z.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun z : (FrontParam × ℝ) × ℝ => ray z.1.2 :=
    contDiff_ray.comp (contDiff_snd.comp contDiff_fst)
  exact h2.contDiffOn.mul (h3.contDiffOn.mul (h4.contDiffOn.mul h1))

/-- The modulus of a point on a ray. -/
theorem norm_ray_mul (θ t : ℝ) : ‖ray θ * (t : ℂ)‖ = |t| := by
  rw [norm_mul, norm_ray, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The derivative of the phase of the rotated contour in the radius. -/
theorem hasDerivAt_rotatedPhase {p : FrontParam} {θ t : ℝ}
    (h : complexSquare p (Complex.cosh (ray θ * t)) ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ => rotatedPhase ((p, θ), t))
      (frontRoot p (ray θ * t) * ((complexSquare p (Complex.cosh (ray θ * t)))⁻¹ / 2) *
        (((2 * (p.1 * p.2.1) : ℝ) : ℂ) * Complex.sinh (ray θ * t)) * ray θ) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => ray θ * (t : ℂ)) (ray θ) t := by
    simpa only [mul_one] using h1.const_mul (ray θ)
  have h3 := (hasDerivAt_frontRoot h).comp t h2
  exact h3

/-- The phase of the rotated contour is differentiable at the regular points. -/
theorem differentiableAt_rotatedPhase {ν : ℝ} {z : (FrontParam × ℝ) × ℝ}
    (h : z ∈ rotatedDomain ν) : DifferentiableAt ℝ rotatedPhase z :=
  ((contDiffOn_rotatedPhase ν).contDiffAt
    ((isOpen_rotatedDomain ν).mem_nhds h)).differentiableAt (by simp)

/-- The phase of the rotated contour has no critical point away from the origin. -/
theorem fderiv_rotatedPhase_ne_zero {ν : ℝ} {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1)
    {θ t : ℝ} (h : (p, ray θ * (t : ℂ)) ∈ frontDomain ν) (h0 : t ≠ 0) (h1 : |t| < 1) :
    fderiv ℝ rotatedPhase ((p, θ), t) (0, 1) ≠ 0 := by
  have hw0 : ray θ * (t : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_ray_mul]
    exact abs_ne_zero.mpr h0
  have hw1 : ‖ray θ * (t : ℂ)‖ < 1 := by rwa [norm_ray_mul]
  have h4 : complexSquare p (Complex.cosh (ray θ * t)) ∈ Complex.slitPlane := h.1
  have h5 : DifferentiableAt ℝ rotatedPhase ((p, θ), t) :=
    differentiableAt_rotatedPhase (ν := ν) h
  have h6 := fderiv_real_slice h5 (hasDerivAt_rotatedPhase h4)
  rw [h6]
  exact mul_ne_zero (frontRoot_deriv_ne_zero hr hr' h4 (csinh_ne_zero hw0 hw1))
    (Complex.exp_ne_zero _)

/-- The integral over a rotated contour. -/
def rotatedIntegral (ν : ℝ) (χ : ℝ → ℂ) (z : FrontParam × ℝ) (K : ℝ) : ℂ :=
  ∫ t : ℝ, phaseExp K (rotatedPhase (z, t)) * rotatedAmplitude ν χ (z, t)

/-- The integral over a rotated contour in terms of the holomorphic integrand. -/
theorem rotatedIntegral_eq (ν : ℝ) (χ : ℝ → ℂ) (p : FrontParam) (θ K : ℝ) :
    rotatedIntegral ν χ (p, θ) K =
      ∫ t : ℝ, deriv χ t * ((t : ℂ) * (ray θ * frontIntegrandAt ν p K (ray θ * t))) := by
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [rotatedAmplitude, rotatedPhase, rotatedPoint, frontIntegrandAt]
  ring

/-- Decay of the integrals over the rotated contours near one angle. -/
theorem exists_rotated_local {ν η : ℝ} (hη1 : η ≤ 1) {p₀ : FrontParam} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) (hreg : ∀ w : ℂ, ‖w‖ < η → (p₀, w) ∈ frontDomain ν) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hds : tsupport (deriv χ) ⊆ Ioo (-η) η)
    (h0 : (0 : ℝ) ∉ tsupport (deriv χ)) (θ : ℝ) :
    ∃ U ∈ 𝓝 (p₀, θ), ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ U, z.2 ∈ Icc 0 (Real.pi / 2) → ∀ K : ℝ, 0 < K →
        ‖rotatedIntegral ν χ z K‖ ≤ C / K ^ N := by
  have hLO : ∀ t ∈ tsupport (deriv χ), ((p₀, θ), t) ∈ rotatedDomain ν := fun t ht =>
    hreg _ (by rw [norm_ray_mul]; exact abs_lt.mpr (hds ht))
  have hsupp : ∀ᶠ p in 𝓝 (p₀, θ), ∀ t, t ∉ tsupport (deriv χ) →
      rotatedAmplitude ν χ (p, t) = 0 := Eventually.of_forall fun p t ht => by
    rw [rotatedAmplitude, image_eq_zero_of_notMem_tsupport ht, zero_mul]
  have hn : ∀ t ∈ tsupport (deriv χ), (∃ e : ℝ, fderiv ℝ rotatedPhase ((p₀, θ), t) (0, e) ≠ 0) ∨
      rotatedAmplitude ν χ =ᶠ[𝓝 ((p₀, θ), t)] 0 := fun t ht =>
    Or.inl ⟨1, fderiv_rotatedPhase_ne_zero hr hr' (hLO t ht) (fun h => h0 (h ▸ ht))
      ((abs_lt.mpr (hds ht)).trans_le hη1)⟩
  obtain ⟨U, hU, h⟩ := exists_local_decay volume hc.deriv.isCompact (isOpen_rotatedDomain ν) hLO
    (contDiffOn_rotatedPhase ν) (contDiffOn_rotatedAmplitude ν hχ) hsupp hn
  have a1 : ContinuousAt (fun z : FrontParam × ℝ => z.1.1) (p₀, θ) := by fun_prop
  have a2 : ContinuousAt (fun z : FrontParam × ℝ => z.1.2.1) (p₀, θ) := by fun_prop
  have hpos : ∀ᶠ z : FrontParam × ℝ in 𝓝 (p₀, θ), 0 < z.1.1 ∧ 0 < z.1.2.1 :=
    (a1.eventually_const_lt hr).and (a2.eventually_const_lt hr')
  refine ⟨_, inter_mem hU hpos, fun N => ?_⟩
  obtain ⟨C, hC, h4⟩ := h N
  refine ⟨C, hC, fun z hz hzθ K hK => h4 z hz.1 K hK fun t ht => ?_⟩
  exact frontRoot_im_nonneg hz.2.1 hz.2.2 hzθ ((abs_lt.mpr (hds ht)).trans_le hη1)

/-- Uniform decay of the integrals over the rotated contours. -/
theorem exists_rotated_decay {ν η : ℝ} (hη1 : η ≤ 1) {p₀ : FrontParam} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) (hreg : ∀ w : ℂ, ‖w‖ < η → (p₀, w) ∈ frontDomain ν) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ioo (-η) η)
    (hone : χ =ᶠ[𝓝 0] 1) :
    ∃ U ∈ 𝓝 p₀, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ U, ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ K : ℝ, 0 < K →
      ‖∫ t : ℝ, deriv χ t * ((t : ℂ) * (ray θ * frontIntegrandAt ν p K (ray θ * t)))‖ ≤
        C / K ^ N := by
  have h0 : (0 : ℝ) ∉ tsupport (deriv χ) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hone.eventuallyEq_nhds] with t ht
    rw [ht.deriv_eq]
    simp
  obtain ⟨U, hU, h⟩ := exists_compact_rapid (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi / 2))
    fun θ _ => exists_rotated_local hη1 hr hr' hreg hχ hc (tsupport_deriv_subset.trans hs) h0 θ
  refine ⟨U, hU, fun N => ?_⟩
  obtain ⟨C, hC, h1⟩ := h N
  refine ⟨C, hC, fun p hp θ hθ K hK => ?_⟩
  rw [← rotatedIntegral_eq]
  exact h1 p hp θ hθ K hK

/-- The rotation of the contour changes the integral only by a rapidly decaying term. -/
theorem rapidNear_rotation {ν η : ℝ} (hη1 : η ≤ 1) {p₀ : FrontParam} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) (hreg : ∀ w : ℂ, ‖w‖ < η → (p₀, w) ∈ frontDomain ν)
    (hreg' : ∀ᶠ p in 𝓝 p₀, ∀ w : ℂ, ‖w‖ < η → (p, w) ∈ frontDomain ν) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ioo (-η) η)
    (hone : χ =ᶠ[𝓝 0] 1) :
    RapidNear p₀ fun p K => (∫ t : ℝ, χ t * frontIntegrandAt ν p K t) -
      ∫ t : ℝ, χ t * (Complex.I * frontIntegrandAt ν p K (Complex.I * t)) := by
  have hπ : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  obtain ⟨U, hU, h⟩ := exists_rotated_decay hη1 hr hr' hreg hχ hc hs hone
  refine ⟨_, inter_mem hU hreg', fun N => ?_⟩
  obtain ⟨C, hC, h1⟩ := h N
  refine ⟨C * (Real.pi / 2), by positivity, fun p hp K hK => ?_⟩
  have hE : DifferentiableOn ℂ (frontIntegrandAt ν p K) (Metric.ball 0 η) := fun w hw =>
    (differentiableAt_frontIntegrand (hp.2 w (mem_ball_zero_iff.mp hw)) K).differentiableWithinAt
  have h2 := rotate_contour hE hχ hc hs
  rw [norm_sub_rev, h2, norm_neg, norm_mul, Complex.norm_I, one_mul]
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi / 2)
    (C := C / K ^ N) (f := fun θ => ∫ t : ℝ, deriv χ t *
      ((t : ℂ) * (ray θ * frontIntegrandAt ν p K (ray θ * t)))) fun θ hθ => by
    rw [uIoc_of_le hπ] at hθ
    exact h1 p hp.1 θ (Ioc_subset_Icc_self hθ) K hK
  refine h3.trans_eq ?_
  rw [sub_zero, abs_of_nonneg hπ]
  ring

end HearingTetrahedra.Wave.WedgeFrontKernel
