import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import HearingTetrahedra.Wave.WedgeFrontKernel.ContourRotation
import HearingTetrahedra.Wave.WedgeFrontKernel.RapidNear
import HearingTetrahedra.Wave.WedgeFrontKernel.WedgeFunction

/-!
# The length of a path through the edge at a complex hyperbolic angle

The length is the square root of `r² + r'² + Z² + 2 r r' cosh w`. It is holomorphic near
`w = 0`, has nonnegative imaginary part in the quadrant swept by the rotation, and has no
critical point except `w = 0`.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The holomorphic square root on the slit plane. -/
def croot (z : ℂ) : ℂ := Complex.exp (Complex.log z / 2)

/-- The square root of a positive number. -/
theorem croot_ofReal {x : ℝ} (hx : 0 < x) : croot x = (Real.sqrt x : ℂ) := by
  rw [croot, ← Complex.ofReal_log hx.le, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_exp, Real.exp_half, Real.exp_log hx]

/-- The square root does not vanish. -/
theorem croot_ne_zero (z : ℂ) : croot z ≠ 0 := Complex.exp_ne_zero _

/-- The square root maps the closed upper half plane to itself. -/
theorem croot_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (croot z).im := by
  have h1 : (Complex.log z / 2).im = Complex.arg z / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
  rw [croot, Complex.exp_im, h1]
  refine mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · exact div_nonneg (Complex.arg_nonneg_iff.mpr hz) zero_le_two
  · linarith [Complex.arg_le_pi z, Real.pi_pos]

/-- The square root is holomorphic on the slit plane. -/
theorem hasDerivAt_croot {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt croot (croot z * (z⁻¹ / 2)) z :=
  ((Complex.hasDerivAt_log hz).div_const 2).cexp

/-- The square root is smooth on the slit plane. -/
theorem contDiffOn_croot : ContDiffOn ℝ ∞ croot Complex.slitPlane := by
  intro z hz
  have h : ContDiffAt ℂ ∞ croot z := ((Complex.contDiffAt_log hz).div_const 2).cexp
  exact (h.restrict_scalars ℝ).contDiffWithinAt

/-- The parameters `(r, r', Z, s)`: two radii, a height and an azimuth. -/
abbrev FrontParam : Type := ℝ × ℝ × ℝ × ℝ

/-- The squared length of the path, as a function of the cosine of its angle. -/
def lengthSquare (p : FrontParam) (c : ℝ) : ℝ :=
  p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + 2 * (p.1 * p.2.1) * c

/-- The squared length at a complex value of the cosine. -/
def complexSquare (p : FrontParam) (c : ℂ) : ℂ :=
  ((p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 : ℝ) : ℂ) + ((2 * (p.1 * p.2.1) : ℝ) : ℂ) * c

/-- The two squared lengths agree for real cosines. -/
theorem complexSquare_ofReal (p : FrontParam) (c : ℝ) :
    complexSquare p c = (lengthSquare p c : ℂ) := by
  unfold complexSquare lengthSquare
  push_cast
  ring

/-- The complex length of the path at hyperbolic angle `w`. -/
def frontRoot (p : FrontParam) (w : ℂ) : ℂ := croot (complexSquare p (Complex.cosh w))

/-- The hyperbolic cosine is smooth over the reals. -/
theorem contDiff_ccosh : ContDiff ℝ ∞ Complex.cosh := by
  have h : Complex.cosh = fun w => (Complex.exp w + Complex.exp (-w)) / 2 := rfl
  rw [h]
  exact ((contDiff_id.cexp).add contDiff_id.neg.cexp).div_const 2

/-- The squared length is smooth. -/
theorem contDiff_complexSquare :
    ContDiff ℝ ∞ fun z : FrontParam × ℂ => complexSquare z.1 (Complex.cosh z.2) := by
  have h1 : ContDiff ℝ ∞ fun z : FrontParam × ℂ => z.1.1 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2.1 ^ 2 := by
    fun_prop
  have h2 : ContDiff ℝ ∞ fun z : FrontParam × ℂ => 2 * (z.1.1 * z.1.2.1) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h1).add
    ((Complex.ofRealCLM.contDiff.comp h2).mul (contDiff_ccosh.comp contDiff_snd))

/-- The parameters and angles where the length and the wedge function are regular. -/
def frontDomain (ν : ℝ) : Set (FrontParam × ℂ) :=
  {z | complexSquare z.1 (Complex.cosh z.2) ∈ Complex.slitPlane ∧
    (z.1.2.2.2, z.2) ∈ hyperDomain ν}

/-- The regular domain is open. -/
theorem isOpen_frontDomain (ν : ℝ) : IsOpen (frontDomain ν) :=
  (Complex.isOpen_slitPlane.preimage contDiff_complexSquare.continuous).inter
    ((isOpen_hyperDomain ν).preimage
      (by fun_prop : Continuous fun z : FrontParam × ℂ => (z.1.2.2.2, z.2)))

/-- The length is smooth on the regular domain. -/
theorem contDiffOn_frontRoot (ν : ℝ) :
    ContDiffOn ℝ ∞ (fun z : FrontParam × ℂ => frontRoot z.1 z.2) (frontDomain ν) :=
  contDiffOn_croot.comp contDiff_complexSquare.contDiffOn fun _ hz => hz.1

/-- The amplitude of the hyperbolic paths. -/
def frontAmplitude (ν : ℝ) (z : FrontParam × ℂ) : ℂ :=
  hyperKernel ν z.1.2.2.2 z.2 * (frontRoot z.1 z.2)⁻¹

/-- The amplitude is smooth on the regular domain. -/
theorem contDiffOn_frontAmplitude (ν : ℝ) :
    ContDiffOn ℝ ∞ (frontAmplitude ν) (frontDomain ν) := by
  have h1 : ContDiff ℝ ∞ fun z : FrontParam × ℂ => (z.1.2.2.2, z.2) := by fun_prop
  exact ((contDiffOn_hyperKernel ν).comp h1.contDiffOn fun _ hz => hz.2).mul
    ((contDiffOn_frontRoot ν).inv fun _ _ => croot_ne_zero _)

/-- The derivative of the length in the hyperbolic angle. -/
theorem hasDerivAt_frontRoot {p : FrontParam} {w : ℂ}
    (h : complexSquare p (Complex.cosh w) ∈ Complex.slitPlane) :
    HasDerivAt (frontRoot p) (frontRoot p w * ((complexSquare p (Complex.cosh w))⁻¹ / 2) *
      (((2 * (p.1 * p.2.1) : ℝ) : ℂ) * Complex.sinh w)) w := by
  have h1 : HasDerivAt (fun w => complexSquare p (Complex.cosh w))
      (((2 * (p.1 * p.2.1) : ℝ) : ℂ) * Complex.sinh w) w :=
    ((Complex.hasDerivAt_cosh w).const_mul _).const_add _
  exact HasDerivAt.comp w (hasDerivAt_croot h) h1

/-- The hyperbolic sine has no zero near the origin except the origin. -/
theorem csinh_ne_zero {w : ℂ} (h0 : w ≠ 0) (h1 : ‖w‖ < 1) : Complex.sinh w ≠ 0 := by
  intro h
  have h2 : Complex.sin (w * Complex.I) = 0 := by rw [Complex.sin_mul_I, h, zero_mul]
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h2
  have h3 : ‖w‖ = |(k : ℝ)| * Real.pi := by
    have h4 := congrArg norm hk
    rwa [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast] at h4
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply h0
    rw [← norm_eq_zero, h3]
    simp
  have h5 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  nlinarith [Real.pi_gt_three]

/-- The derivative of the length does not vanish away from the origin. -/
theorem frontRoot_deriv_ne_zero {p : FrontParam} {w : ℂ} (hr : 0 < p.1) (hr' : 0 < p.2.1)
    (h : complexSquare p (Complex.cosh w) ∈ Complex.slitPlane) (hw : Complex.sinh w ≠ 0) :
    frontRoot p w * ((complexSquare p (Complex.cosh w))⁻¹ / 2) *
      (((2 * (p.1 * p.2.1) : ℝ) : ℂ) * Complex.sinh w) ≠ 0 := by
  have h1 : ((2 * (p.1 * p.2.1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact mul_ne_zero (mul_ne_zero (croot_ne_zero _)
    (div_ne_zero (inv_ne_zero (Complex.slitPlane_ne_zero h)) two_ne_zero)) (mul_ne_zero h1 hw)

/-- The length has nonnegative imaginary part in the quadrant of the rotation. -/
theorem frontRoot_im_nonneg {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1) {θ t : ℝ}
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) (ht : |t| < 1) : 0 ≤ (frontRoot p (ray θ * t)).im := by
  apply croot_im_nonneg
  have h1 : ray θ * t = ((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [ray, Complex.exp_mul_I]
    push_cast
    ring
  have h2 : (Complex.cosh (ray θ * t)).im =
      Real.sinh (t * Real.cos θ) * Real.sin (t * Real.sin θ) := by
    rw [h1, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have h3 : (complexSquare p (Complex.cosh (ray θ * t))).im =
      2 * (p.1 * p.2.1) * (Real.sinh (t * Real.cos θ) * Real.sin (t * Real.sin θ)) := by
    rw [complexSquare, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, h2]
  rw [h3]
  have hπ := Real.pi_gt_three
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])
  have hs1 := Real.sin_le_one θ
  have ht' := abs_lt.mp ht
  refine mul_nonneg (by positivity) ?_
  rcases le_total 0 t with h0 | h0
  · refine mul_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg h0 hc)) ?_
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg h0 hs) (by nlinarith)
  · refine mul_nonneg_of_nonpos_of_nonpos
      (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h0 hc)) ?_
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonpos_of_nonneg h0 hs)
      (by nlinarith)

/-- The derivative of a function of a parameter and a real variable along the variable. -/
theorem fderiv_real_slice {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P × ℝ → F} {p : P} {t : ℝ} {d : F}
    (hf : DifferentiableAt ℝ f (p, t)) (hd : HasDerivAt (fun t => f (p, t)) d t) :
    fderiv ℝ f (p, t) (0, 1) = d := by
  have h1 : HasDerivAt (fun t : ℝ => (p, t)) ((0 : P), (1 : ℝ)) t :=
    (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
  exact (hf.hasFDerivAt.comp_hasDerivAt t h1).unique hd

/-- A property that holds near `(p₀, 0)` holds on a uniform ball for all `p` near `p₀`. -/
theorem exists_uniform_ball {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] {p₀ : P}
    {S : P × E → Prop} (h : ∀ᶠ z in 𝓝 (p₀, (0 : E)), S z) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ p in 𝓝 p₀, ∀ w : E, ‖w‖ < η → S (p, w) := by
  rw [nhds_prod_eq, eventually_prod_iff] at h
  obtain ⟨a, ha, b, hb, hab⟩ := h
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.mp hb
  refine ⟨η, hη, ?_⟩
  filter_upwards [ha] with p hp w hw
  exact hab hp (hball w (mem_ball_zero_iff.mpr hw))

/-- The regular domain contains the origin at positive radii and a regular azimuth. -/
theorem origin_mem_frontDomain {ν : ℝ} {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1)
    (hs : RegularAzimuth ν p.2.2.2) : (p, (0 : ℂ)) ∈ frontDomain ν := by
  constructor
  · rw [Complex.cosh_zero, ← Complex.ofReal_one, complexSquare_ofReal]
    refine Complex.ofReal_mem_slitPlane.mpr ?_
    unfold lengthSquare
    positivity
  · simpa using hs.mem_hyperDomain 0

end HearingTetrahedra.Wave.WedgeFrontKernel
