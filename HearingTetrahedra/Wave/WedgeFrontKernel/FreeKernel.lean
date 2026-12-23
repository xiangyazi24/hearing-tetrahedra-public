import HearingTetrahedra.Wave.WedgeKernel.SineLaplace
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The free kernel of a function of the frequency

The free kernel of a function `h` of the frequency at distance `R` is the integral of `h λ`
against `λ sin (λ R) / (2 π² R)` over positive frequencies. For a Gaussian this is the heat
kernel; for the cosine transform of a time test `φ` supported in positive times it is
`-φ' R / (2 π R)`.
-/

noncomputable section

open Filter FourierTransform MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The heat kernel of three-dimensional space at distance `R` and time `t`. -/
def heatFree (t R : ℝ) : ℝ :=
  Real.exp (-R ^ 2 / (4 * t)) / (8 * (Real.pi * t) * Real.sqrt (Real.pi * t))

/-- The spectral density of free space at distance `R`. -/
def freeDensity (R x : ℝ) : ℝ := x * Real.sin (x * R) / (2 * Real.pi ^ 2 * R)

/-- The spectral density grows at most quadratically, uniformly in the distance. -/
theorem abs_freeDensity_le {R : ℝ} (hR : 0 < R) (x : ℝ) : |freeDensity R x| ≤ x ^ 2 := by
  have hπ := Real.pi_gt_three
  have h1 : |Real.sin (x * R)| ≤ |x| * R := by
    have h2 : |Real.sin (x * R)| ≤ |x * R| := Real.abs_sin_le_abs
    rwa [abs_mul, abs_of_pos hR] at h2
  rw [freeDensity, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2 * R),
    div_le_iff₀ (by positivity)]
  have h3 : |x| * |Real.sin (x * R)| ≤ x ^ 2 * R := by
    calc _ ≤ |x| * (|x| * R) := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
      _ = x ^ 2 * R := by rw [← mul_assoc, abs_mul_abs_self]; ring
  refine h3.trans ?_
  have h4 : 0 ≤ x ^ 2 * R := by positivity
  nlinarith [sq_nonneg (Real.pi - 1)]

/-- The heat kernel is the Gaussian integral of the free spectral density. -/
theorem integral_gaussian_freeDensity {t R : ℝ} (ht : 0 < t) (hR : 0 < R) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-t * x ^ 2) * freeDensity R x = heatFree t R := by
  have h := WedgeKernel.gaussianSineFirstMoment ht R
  have h1 (x : ℝ) : Real.exp (-t * x ^ 2) * freeDensity R x =
      (1 / (2 * Real.pi ^ 2 * R)) * (x * Real.sin (R * x) * Real.exp (-t * x ^ 2)) := by
    rw [freeDensity, mul_comm x R]
    ring
  simp only [h1]
  rw [integral_const_mul, h, heatFree, Real.sqrt_div Real.pi_pos.le,
    Real.sqrt_mul Real.pi_pos.le]
  have h2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have h3 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h4 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h5 := Real.pi_pos
  field_simp
  rw [h2]
  ring

/-- The transform of a time test at the frequency `s`. -/
def timeTransform (φ : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ t : ℝ, φ t * Complex.exp (Complex.I * ((s * t : ℝ) : ℂ))

/-- The doubled cosine transform of a time test. -/
def cosineTransform (φ : ℝ → ℂ) (s : ℝ) : ℂ := timeTransform φ s + timeTransform φ (-s)

/-- The cosine transform is even. -/
theorem cosineTransform_neg (φ : ℝ → ℂ) (s : ℝ) : cosineTransform φ (-s) = cosineTransform φ s := by
  rw [cosineTransform, cosineTransform, neg_neg, add_comm]

/-- The time transform is a Fourier transform. -/
theorem timeTransform_eq_fourier (φ : ℝ → ℂ) (w : ℝ) :
    timeTransform φ (-(2 * Real.pi * w)) = 𝓕 φ w := by
  rw [Real.fourier_real_eq_integral_exp_smul, timeTransform]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  beta_reduce
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- The transform of a smooth compactly supported test decays faster than every power. -/
theorem timeTransform_decay {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖timeTransform φ s‖ ≤ C / (1 + s ^ 2) ^ M := by
  let f : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hφ
  let K := 2 ^ (2 * M) * (Finset.Iic ((2 * M, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) (𝓕 f)
  have hK (x : ℝ) : (1 + |x|) ^ (2 * M) * ‖𝓕 φ x‖ ≤ K := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2 * M, 0)) (k := 2 * M)
      (n := 0) le_rfl le_rfl (𝓕 f) x
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  have hK0 : 0 ≤ K := le_trans (by positivity) (hK 0)
  refine ⟨(2 * Real.pi) ^ (2 * M) * K, by positivity, fun s => ?_⟩
  have hπ := Real.pi_gt_three
  let x := -s / (2 * Real.pi)
  have hs : s = -(2 * Real.pi * x) := by
    simp only [x]
    field_simp
  have h1 : 1 + s ^ 2 ≤ (2 * Real.pi * (1 + |x|)) ^ 2 := by
    have h2 : |s| = 2 * Real.pi * |x| := by
      rw [hs, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have h3 : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by
      rw [← sq_abs s]
      nlinarith [abs_nonneg s]
    refine h3.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    rw [h2]
    nlinarith [abs_nonneg x]
  have h4 : timeTransform φ s = 𝓕 φ x := by rw [hs, timeTransform_eq_fourier]
  rw [le_div_iff₀ (by positivity), h4]
  calc ‖𝓕 φ x‖ * (1 + s ^ 2) ^ M
      ≤ ‖𝓕 φ x‖ * ((2 * Real.pi * (1 + |x|)) ^ 2) ^ M := by gcongr
    _ = (2 * Real.pi) ^ (2 * M) * ((1 + |x|) ^ (2 * M) * ‖𝓕 φ x‖) := by
        rw [← pow_mul, mul_pow]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hK x) (by positivity)

/-- The time transform is continuous. -/
theorem continuous_timeTransform {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Continuous (timeTransform φ) := by
  let f : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hφ
  have h1 : timeTransform φ = fun s => (𝓕 f) (-s / (2 * Real.pi)) := by
    funext s
    have hπ := Real.pi_pos
    have h2 : s = -(2 * Real.pi * (-s / (2 * Real.pi))) := by field_simp
    conv_lhs => rw [h2, timeTransform_eq_fourier]
    rfl
  rw [h1]
  exact (𝓕 f).continuous.comp (by fun_prop)

/-- Integration over the line by pairs of opposite points. -/
theorem integral_eq_integral_Ioi_add_neg {G : ℝ → ℂ} (hG : Integrable G) :
    ∫ x, G x = ∫ x in Ioi (0 : ℝ), (G x + G (-x)) := by
  have h1 := integral_add_compl (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))) hG
  rw [compl_Ioi] at h1
  have h2 := integral_comp_neg_Ioi (0 : ℝ) G
  rw [neg_zero] at h2
  rw [integral_add hG.integrableOn hG.comp_neg.integrableOn, h2, h1]

/-- The derivative of a time test in terms of its Fourier transform. -/
theorem deriv_eq_integral {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (R : ℝ) :
    Integrable (fun w : ℝ => Complex.exp ((2 * Real.pi * (w * R) : ℝ) * Complex.I) *
        (2 * Real.pi * Complex.I * w * 𝓕 φ w)) ∧
      deriv φ R = ∫ w : ℝ, Complex.exp ((2 * Real.pi * (w * R) : ℝ) * Complex.I) *
        (2 * Real.pi * Complex.I * w * 𝓕 φ w) := by
  let f : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hφ
  let d : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ f
  have h1 (w : ℝ) : (𝓕 d) w = 2 * Real.pi * Complex.I * w * 𝓕 φ w := by
    have h2 := congrFun (Real.fourier_deriv (f := φ) f.integrable
      (hφ.differentiable (by simp)) d.integrable) w
    exact h2
  have h3 : 𝓕⁻ (𝓕 d) = d := FourierTransform.fourierInv_fourier_eq d
  have h4 : deriv φ R = (𝓕⁻ (fun w : ℝ => (𝓕 d : 𝓢(ℝ, ℂ)) w) : ℝ → ℂ) R := by
    have h5 := congrFun (SchwartzMap.fourierInv_coe (𝓕 d)) R
    rw [h3] at h5
    exact h5
  constructor
  · simp only [← h1]
    refine ((𝓕 d).integrable).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun w => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  · rw [h4, Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    beta_reduce
    rw [smul_eq_mul, h1]
    simp [mul_comm R w]

/-- The free kernel of the cosine transform of a test supported in positive times. -/
theorem integral_cosineTransform_freeDensity {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) {R : ℝ} (hR : 0 < R) :
    ∫ x in Ioi (0 : ℝ), cosineTransform φ x * (freeDensity R x : ℂ) =
      -deriv φ R / (2 * Real.pi * R) := by
  have hπ := Real.pi_pos
  obtain ⟨hi1, h1⟩ := deriv_eq_integral hφ hc R
  obtain ⟨hi2, h2⟩ := deriv_eq_integral hφ hc (-R)
  have h0 : deriv φ (-R) = 0 := by
    have h3 : -R ∉ tsupport φ := fun h => by
      have h4 := mem_Ioi.mp (hs h)
      linarith
    rw [(notMem_tsupport_iff_eventuallyEq.mp h3).deriv_eq]
    simp
  let G : ℝ → ℂ := fun x => x * Real.sin (x * R) * cosineTransform φ x
  have h3 : deriv φ R = -2 * ∫ w in Ioi (0 : ℝ), G (2 * Real.pi * w) := by
    have h4 : deriv φ R = deriv φ R - deriv φ (-R) := by rw [h0, sub_zero]
    have h5 := integral_eq_integral_Ioi_add_neg (hi1.sub hi2)
    simp only [Pi.sub_apply] at h5
    rw [h4, h1, h2, ← integral_sub hi1 hi2, h5, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    simp only [G, cosineTransform, timeTransform_eq_fourier]
    have h5 : timeTransform φ (2 * Real.pi * w) = 𝓕 φ (-w) := by
      rw [← timeTransform_eq_fourier]
      congr 1
      ring
    have h6 (x : ℝ) : Complex.exp ((x : ℂ) * Complex.I) = Real.cos x + Real.sin x * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    simp only [h5, h6]
    rw [show 2 * Real.pi * (w * -R) = -(2 * Real.pi * w * R) by ring,
      show 2 * Real.pi * (-w * R) = -(2 * Real.pi * w * R) by ring,
      show 2 * Real.pi * (-w * -R) = 2 * Real.pi * w * R by ring,
      show 2 * Real.pi * (w * R) = 2 * Real.pi * w * R by ring, Real.cos_neg, Real.sin_neg]
    push_cast
    linear_combination (4 * Real.pi * w * Complex.sin (2 * Real.pi * w * R) *
      (𝓕 φ w + 𝓕 φ (-w))) * Complex.I_sq
  rw [integral_comp_mul_left_Ioi G 0 (by positivity : 0 < 2 * Real.pi), mul_zero] at h3
  have h7 (x : ℝ) : cosineTransform φ x * (freeDensity R x : ℂ) =
      ((1 / (2 * Real.pi ^ 2 * R) : ℝ) : ℂ) * G x := by
    simp only [G, freeDensity]
    push_cast
    ring
  simp only [h7]
  rw [integral_const_mul, h3, Complex.real_smul]
  have h8 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ.ne'
  have h9 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  push_cast
  field_simp

end HearingTetrahedra.Wave.WedgeFrontKernel
