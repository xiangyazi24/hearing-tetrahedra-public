import HearingTetrahedra.Wave.WedgeFrontKernel.CircularKernel
import HearingTetrahedra.Wave.WedgeFrontPole.HalfRotation
import HearingTetrahedra.Wave.WedgeFrontPole.OrderDecay
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The rotated half line for one angular order

Along a rotated half line of hyperbolic angles the derivative of the path length and the
derivative of the exponent of an angular order lie in one quadrant. A convex combination of the
two therefore has no critical point, and the rotation from the real to the imaginary axis
changes the integral of one order by a term that decays faster than every power of the sum of
the frequency and the order.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- A smooth step that vanishes up to `c` and equals one from `2 c` on. -/
def rise (c v : ℝ) : ℝ := Real.smoothTransition (v / c - 1)

/-- The step is smooth. -/
theorem contDiff_rise (c : ℝ) : ContDiff ℝ ∞ (rise c) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const c).sub contDiff_const)

/-- The step vanishes up to `c`. -/
theorem rise_eq_zero {c v : ℝ} (hc : 0 < c) (hv : v ≤ c) : rise c v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith [(div_le_one hc).mpr hv])

/-- The step equals one from `2 c` on. -/
theorem rise_eq_one {c v : ℝ} (hc : 0 < c) (hv : 2 * c ≤ v) : rise c v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hc).mpr hv])

/-- The derivative of the step lives between `c` and `2 c`. -/
theorem deriv_rise_eq_zero {c v : ℝ} (hc : 0 < c) (hv : v ∉ Icc c (2 * c)) :
    deriv (rise c) v = 0 := by
  have h : ∃ a : ℝ, rise c =ᶠ[𝓝 v] fun _ => a := by
    by_cases h1 : v < c
    · refine ⟨0, ?_⟩
      filter_upwards [Iio_mem_nhds h1] with t ht using rise_eq_zero hc (le_of_lt ht)
    · have h2 : 2 * c < v := by
        by_contra h3
        exact hv ⟨not_lt.mp h1, not_lt.mp h3⟩
      refine ⟨1, ?_⟩
      filter_upwards [Ioi_mem_nhds h2] with t ht using rise_eq_one hc (le_of_lt ht)
  obtain ⟨a, ha⟩ := h
  rw [ha.deriv_eq, deriv_const]

/-- The square of the holomorphic root. -/
theorem croot_sq {z : ℂ} (hz : z ≠ 0) : croot z ^ 2 = z := by
  rw [croot, ← Complex.exp_nat_mul]
  have h : ((2 : ℕ) : ℂ) * (Complex.log z / 2) = Complex.log z := by
    push_cast
    ring
  rw [h, Complex.exp_log hz]

/-- The root has positive real part on the slit plane. -/
theorem croot_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (croot z).re := by
  have h1 : (Complex.log z / 2).im = Complex.arg z / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
  rw [croot, Complex.exp_re, h1]
  have h2 := Complex.neg_pi_lt_arg z
  have h3 := lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.mem_slitPlane_iff_arg.mp hz).1
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- The real and the imaginary part of a point on a ray. -/
theorem ray_mul_eq (θ t : ℝ) :
    ray θ * t = ((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [ray, Complex.exp_mul_I]
  push_cast
  ring

/-- The squared length has positive real part near the origin. -/
theorem complexSquare_re_pos {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1) {θ t : ℝ}
    (ht : |t| < 1) : 0 < (complexSquare p (Complex.cosh (ray θ * t))).re := by
  have h1 : (Complex.cosh (ray θ * t)).re =
      Real.cosh (t * Real.cos θ) * Real.cos (t * Real.sin θ) := by
    rw [ray_mul_eq, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have h2 : |t * Real.sin θ| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one θ)).trans_lt ht
  have h3 : 0 < Real.cos (t * Real.sin θ) := by
    have h4 := abs_lt.mp h2
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have h5 := Real.cosh_pos (t * Real.cos θ)
  rw [complexSquare, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, h1]
  have h6 := mul_pos (mul_pos two_pos (mul_pos hr hr')) (mul_pos h5 h3)
  have h7 := sq_nonneg p.1
  have h8 := sq_nonneg p.2.1
  have h9 := sq_nonneg p.2.2.1
  linarith

/-- The squared length lies in the slit plane near the origin. -/
theorem complexSquare_mem {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1) {θ t : ℝ}
    (ht : |t| < 1) : complexSquare p (Complex.cosh (ray θ * t)) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (complexSquare_re_pos hr hr' ht))

/-- The hyperbolic sine in the closed first quadrant. -/
theorem csinh_quadrant {θ t : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ (Complex.sinh (ray θ * t)).re ∧ 0 ≤ (Complex.sinh (ray θ * t)).im := by
  have hπ := Real.pi_gt_three
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])
  have h1 : 0 ≤ t * Real.sin θ := mul_nonneg ht.1.le hs
  have h2 : t * Real.sin θ ≤ 1 := by nlinarith [Real.sin_le_one θ, ht.1, ht.2]
  have h3 : 0 ≤ Real.cos (t * Real.sin θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have h4 : 0 ≤ Real.sin (t * Real.sin θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)
  have h5 : 0 ≤ Real.sinh (t * Real.cos θ) := Real.sinh_nonneg_iff.mpr (mul_nonneg ht.1.le hc)
  have h6 := (Real.cosh_pos (t * Real.cos θ)).le
  have e : Complex.sinh (ray θ * t) =
      ((Real.sinh (t * Real.cos θ) * Real.cos (t * Real.sin θ) : ℝ) : ℂ) +
        ((Real.cosh (t * Real.cos θ) * Real.sin (t * Real.sin θ) : ℝ) : ℂ) * Complex.I := by
    rw [ray_mul_eq, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  rw [e]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
    sub_zero]
  exact ⟨mul_nonneg h5 h3, mul_nonneg h6 h4⟩

/-- The sum of the real and the imaginary part of the derivative of the length is positive in
the first quadrant. -/
theorem frontRoot_deriv_quadrant {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1) {θ t : ℝ}
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) (ht : t ∈ Ioo (0 : ℝ) 1) {d : ℂ}
    (hd : d = frontRoot p (ray θ * t) *
      ((complexSquare p (Complex.cosh (ray θ * t)))⁻¹ / 2) *
        (((2 * (p.1 * p.2.1) : ℝ) : ℂ) * Complex.sinh (ray θ * t))) : 0 < d.re + d.im := by
  have hta : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
  have h1 := complexSquare_mem (θ := θ) hr hr' hta
  have h2 := complexSquare_re_pos (θ := θ) hr hr' hta
  have h3 := frontRoot_im_nonneg hr hr' hθ hta
  have h4 := croot_re_pos h1
  have h5 := croot_sq (Complex.slitPlane_ne_zero h1)
  obtain ⟨s1, s2⟩ := csinh_quadrant hθ ht
  have hw0 : ray θ * (t : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr ht.1.ne')
  have h6 : Complex.sinh (ray θ * t) ≠ 0 :=
    csinh_ne_zero hw0 (by rwa [norm_ray_mul])
  unfold frontRoot at hd h3
  generalize complexSquare p (Complex.cosh (ray θ * t)) = S at *
  generalize Complex.sinh (ray θ * t) = X at *
  have hR0 : croot S ≠ 0 := croot_ne_zero S
  generalize croot S = R at *
  have hB : 0 < p.1 * p.2.1 := mul_pos hr hr'
  generalize p.1 * p.2.1 = B at *
  have h7 : d * R = (B : ℂ) * X := by
    rw [hd, ← h5]
    push_cast
    field_simp
  have h8 : R.im < R.re := by
    have h9 : S.re = R.re ^ 2 - R.im ^ 2 := by
      rw [← h5, pow_two, Complex.mul_re]
      ring
    rw [h9] at h2
    nlinarith
  have h9 : 0 < X.re + X.im := by
    refine lt_of_le_of_ne (add_nonneg s1 s2) fun h => h6 ?_
    exact Complex.ext (by simp only [Complex.zero_re]; linarith)
      (by simp only [Complex.zero_im]; linarith)
  have e1 := congrArg Complex.re h7
  have e2 := congrArg Complex.im h7
  rw [Complex.mul_re, Complex.re_ofReal_mul] at e1
  rw [Complex.mul_im, Complex.im_ofReal_mul] at e2
  have h10 : (d.re + d.im) * (R.re ^ 2 + R.im ^ 2) =
      B * (X.re * (R.re - R.im) + X.im * (R.re + R.im)) := by
    linear_combination (R.re - R.im) * e1 + (R.re + R.im) * e2
  have h11 : 0 < B * (X.re * (R.re - R.im) + X.im * (R.re + R.im)) := by
    refine mul_pos hB ?_
    have k1 : 0 < R.re - R.im := by linarith
    have k2 : R.re - R.im ≤ R.re + R.im := by linarith
    nlinarith [mul_pos h9 k1, mul_le_mul_of_nonneg_left k2 s2]
  rw [← h10] at h11
  exact (pos_iff_pos_of_mul_pos h11).mpr (by positivity)

/-- The parameters where the complex length is regular. -/
def rootDomain : Set (FrontParam × ℂ) :=
  {z | complexSquare z.1 (Complex.cosh z.2) ∈ Complex.slitPlane}

/-- The regular parameters are open. -/
theorem isOpen_rootDomain : IsOpen rootDomain :=
  Complex.isOpen_slitPlane.preimage contDiff_complexSquare.continuous

/-- The complex length is smooth on its regular domain. -/
theorem contDiffOn_root :
    ContDiffOn ℝ ∞ (fun z : FrontParam × ℂ => frontRoot z.1 z.2) rootDomain :=
  contDiffOn_croot.comp contDiff_complexSquare.contDiffOn fun _ hz => hz

/-- The phase of the length on the rotated half line. -/
def quadrantPhase (z : (FrontParam × ℝ) × ℝ) : ℂ := frontRoot z.1.1 (ray z.1.2 * z.2)

/-- The phase of the angular order on the rotated half line. -/
def quadrantOrder (z : (FrontParam × ℝ) × ℝ) : ℂ := Complex.I * (ray z.1.2 * z.2)

/-- The amplitude on the rotated half line. -/
def quadrantAmplitude (c : ℝ) (z : (FrontParam × ℝ) × ℝ) : ℂ :=
  ((deriv (rise c) z.2 : ℝ) : ℂ) * ((z.2 : ℂ) * (ray z.1.2 * (quadrantPhase z)⁻¹))

/-- The regular parameters of the rotated half line. -/
def quadrantDomain : Set ((FrontParam × ℝ) × ℝ) := rotatedPoint ⁻¹' rootDomain

/-- The regular parameters of the rotated half line are open. -/
theorem isOpen_quadrantDomain : IsOpen quadrantDomain :=
  isOpen_rootDomain.preimage contDiff_rotatedPoint.continuous

/-- The phase of the length is smooth. -/
theorem contDiffOn_quadrantPhase : ContDiffOn ℝ ∞ quadrantPhase quadrantDomain := by
  have h1 : MapsTo rotatedPoint quadrantDomain rootDomain := fun _ hz => hz
  have h2 := contDiffOn_root.comp contDiff_rotatedPoint.contDiffOn h1
  exact h2

/-- The phase of the angular order is smooth. -/
theorem contDiff_quadrantOrder : ContDiff ℝ ∞ quadrantOrder :=
  contDiff_const.mul (contDiff_snd.comp contDiff_rotatedPoint)

/-- The amplitude is smooth. -/
theorem contDiffOn_quadrantAmplitude (c : ℝ) :
    ContDiffOn ℝ ∞ (quadrantAmplitude c) quadrantDomain := by
  have h0 : ContDiff ℝ ∞ (deriv (rise c)) := by simpa using (contDiff_rise c).iterate_deriv 1
  have h1 : ContDiff ℝ ∞ fun z : (FrontParam × ℝ) × ℝ => ((deriv (rise c) z.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (h0.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun z : (FrontParam × ℝ) × ℝ => (z.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun z : (FrontParam × ℝ) × ℝ => ray z.1.2 :=
    contDiff_ray.comp (contDiff_snd.comp contDiff_fst)
  exact h1.contDiffOn.mul (h2.contDiffOn.mul (h3.contDiffOn.mul
    (contDiffOn_quadrantPhase.inv fun _ _ => croot_ne_zero _)))

/-- No convex combination of the two phases is stationary on the rotated half line. -/
theorem quadrant_nonstationary {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1) {θ t a : ℝ}
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    (a : ℂ) * fderiv ℝ quadrantPhase ((p, θ), t) (0, 1) +
      ((1 - a : ℝ) : ℂ) * fderiv ℝ quadrantOrder ((p, θ), t) (0, 1) ≠ 0 := by
  have hta : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
  have h1 := complexSquare_mem (θ := θ) hr hr' hta
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h3 : HasDerivAt (fun t : ℝ => ray θ * (t : ℂ)) (ray θ) t := by
    simpa only [mul_one] using h2.const_mul (ray θ)
  have h4 := (hasDerivAt_frontRoot h1).comp t h3
  have h5 := h3.const_mul Complex.I
  have d1 : DifferentiableAt ℝ quadrantPhase ((p, θ), t) :=
    (contDiffOn_quadrantPhase.contDiffAt (isOpen_quadrantDomain.mem_nhds h1)).differentiableAt
      (by simp)
  have d2 : DifferentiableAt ℝ quadrantOrder ((p, θ), t) :=
    contDiff_quadrantOrder.differentiable (by simp) _
  rw [fderiv_real_slice d1 h4, fderiv_real_slice d2 h5]
  have h6 := frontRoot_deriv_quadrant hr hr' hθ ht rfl
  generalize frontRoot p (ray θ * t) * ((complexSquare p (Complex.cosh (ray θ * t)))⁻¹ / 2) *
    (((2 * (p.1 * p.2.1) : ℝ) : ℂ) * Complex.sinh (ray θ * t)) = d at *
  intro h
  have h7 : ((a : ℂ) * d + ((1 - a : ℝ) : ℂ) * Complex.I) * ray θ = 0 := by
    rw [← h]
    ring
  have h8 := (mul_eq_zero.mp h7).resolve_right (Complex.exp_ne_zero _)
  have e1 := congrArg Complex.re h8
  have e2 := congrArg Complex.im h8
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.I_re,
    Complex.zero_re] at e1
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.I_im,
    Complex.zero_im] at e2
  rcases ha.1.eq_or_lt with h9 | h9
  · rw [← h9] at e2
    linarith
  · nlinarith [mul_pos h9 h6, ha.2]

end HearingTetrahedra.Wave.WedgeFrontPole
