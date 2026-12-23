import HearingTetrahedra.Wave.PeriodicTrace.AnalyticRow
import HearingTetrahedra.Wave.GlideSeparation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The signed circle integral of one row

In the coordinate `u = 2 sin (φ / 2)` the phase `cos φ - 1` is exactly `-u²/2`. The circle
integral is then a quadratic-phase integral with a smooth compact amplitude, and its all-order
coefficients are the Gamma-normalized Taylor coefficients of the Borel transform of the row
germ.
-/

noncomputable section

open Filter Complex MeasureTheory
open scoped Topology FourierTransform SchwartzMap ContDiff
open HearingTetrahedra.ActiveRow
open HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.QuadraticPhase
open HearingTetrahedra.Wave.GlideResidual

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- A smooth angular cutoff supported in `(-δ, δ)` and equal to one near the
stationary direction. -/
structure CircleCutoff (χ : ℝ → ℝ) (δ : ℝ) : Prop where
  /-- Smoothness of every order. -/
  smooth : ContDiff ℝ ∞ χ
  /-- The support lies in the aperture. -/
  support : tsupport χ ⊆ Set.Ioo (-δ) δ
  /-- The cutoff is one near zero. -/
  near_one : χ =ᶠ[𝓝 0] 1

/-- Enlarging the aperture preserves validity. -/
theorem CircleCutoff.mono {χ : ℝ → ℝ} {δ ε : ℝ} (h : CircleCutoff χ δ) (hd : δ ≤ ε) :
    CircleCutoff χ ε :=
  ⟨h.smooth, h.support.trans (Set.Ioo_subset_Ioo (neg_le_neg hd) hd), h.near_one⟩

/-- Angular cutoffs exist in every aperture. -/
theorem exists_circleCutoff {δ : ℝ} (hδ : 0 < δ) : ∃ χ : ℝ → ℝ, CircleCutoff χ δ := by
  let B : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  refine ⟨B, B.contDiff, ?_, B.eventuallyEq_one⟩
  rw [B.tsupport_eq, Real.closedBall_eq_Icc]
  have hB : B.rOut = δ / 2 := rfl
  rw [hB]
  exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The trace contribution of the signed circle of a row at period `L`: the
operator `-(i/2π) ∂_k` applied to the reduced circle integral of the row's
varying kernel minus its frozen number. -/
def rowCircle (χ : ℝ → ℝ) (L : ℝ) (r : Row) (k : ℝ) : ℂ :=
  Complex.I * L / (4 * Real.pi) * ∫ φ : ℝ,
    Complex.exp (Complex.I * ((k * L * Real.cos φ : ℝ) : ℂ)) *
      ((Real.cos φ * χ φ * r.term waveVaryingFn waveOneFn (Real.tan φ ^ 2) : ℝ) : ℂ)

/-- The amplitude of the circle integral as a function of `u²`. -/
def circleProfile (g : ℂ → ℂ) (y : ℂ) : ℂ :=
  (1 - y / 2) * g (((1 - y / 2) ^ 2)⁻¹ - 1) * ((1 - y / 4) ^ (1 / 2 : ℂ))⁻¹

private theorem circleProfile_analyticAt {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (circleProfile g) 0 := by
  have h1 : AnalyticAt ℂ (fun y : ℂ => 1 - y / 2) 0 := by fun_prop
  have h2 : AnalyticAt ℂ (fun y : ℂ => 1 - y / 4) 0 := by fun_prop
  have h3 : AnalyticAt ℂ (fun y : ℂ => ((1 - y / 2) ^ 2)⁻¹ - 1) 0 :=
    ((h1.pow 2).inv (by simp)).sub analyticAt_const
  have h4 : AnalyticAt ℂ (fun y : ℂ => g (((1 - y / 2) ^ 2)⁻¹ - 1)) 0 :=
    AnalyticAt.fun_comp (by simpa using hg) h3
  exact (h1.mul h4).mul ((h2.cpow analyticAt_const (by simp)).inv (by simp))

/-- The amplitude in the normal coordinate, with zero extension by the cutoff. -/
private def circleAmp (χ : ℝ → ℝ) (g : ℂ → ℂ) (u : ℝ) : ℂ :=
  (χ (2 * Real.arcsin (u / 2)) : ℂ) * circleProfile g ((u : ℂ) ^ 2)

private theorem angle_coord {φ : ℝ} (h : |φ| < 1) :
    2 * Real.arcsin (2 * Real.sin (φ / 2) / 2) = φ := by
  have hb := abs_lt.mp h
  have hp := Real.pi_gt_three
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
    Real.arcsin_sin (by linarith [hb.1]) (by linarith [hb.2])]
  ring

private theorem coord_angle {u : ℝ} (h : |2 * Real.arcsin (u / 2)| < 1) :
    |u| < 2 ∧ 2 * Real.sin (2 * Real.arcsin (u / 2) / 2) = u := by
  have hp := Real.pi_gt_three
  have hb := abs_lt.mp h
  have h1 : u / 2 < 1 := by
    by_contra hc
    rw [Real.arcsin_of_one_le (not_lt.mp hc)] at hb
    linarith [hb.2]
  have h2 : -1 < u / 2 := by
    by_contra hc
    rw [Real.arcsin_of_le_neg_one (not_lt.mp hc)] at hb
    linarith [hb.1]
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.sin_arcsin h2.le h1.le]
  ring

private theorem abs_coord_le (φ : ℝ) : |2 * Real.sin (φ / 2)| ≤ |φ| := by
  rw [abs_mul, abs_two]
  have h := Real.abs_sin_le_abs (x := φ / 2)
  rw [abs_div, abs_two] at h
  linarith

private theorem cutoff_zero {χ : ℝ → ℝ} {δ : ℝ} (hχ : CircleCutoff χ δ) {φ : ℝ}
    (h : δ ≤ |φ|) : χ φ = 0 := by
  by_contra hn
  have hs := hχ.support (subset_tsupport _ hn)
  exact absurd (abs_lt.mpr hs) (not_lt.mpr h)

private theorem circleAmp_compact {χ : ℝ → ℝ} {δ : ℝ} (hχ : CircleCutoff χ δ) (hδ : δ ≤ 1)
    (g : ℂ → ℂ) : HasCompactSupport (circleAmp χ g) := by
  apply HasCompactSupport.intro (K := Set.Icc (-2 : ℝ) 2) isCompact_Icc
  intro u hu
  have hn : ¬ |2 * Real.arcsin (u / 2)| < 1 := fun h =>
    hu (abs_le.mp (coord_angle h).1.le)
  rw [circleAmp, cutoff_zero hχ (hδ.trans (not_lt.mp hn))]
  simp

private theorem circleAmp_smooth {χ : ℝ → ℝ} {δ : ℝ} (hχ : CircleCutoff χ δ) (hδ : δ ≤ 1)
    {g : ℂ → ℂ} (hg : ∀ u : ℝ, |u| < δ → AnalyticAt ℂ (circleProfile g) ((u : ℂ) ^ 2)) :
    ContDiff ℝ ∞ (circleAmp χ g) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hc : Continuous (fun u : ℝ => 2 * Real.arcsin (u / 2)) :=
    continuous_const.mul (Real.continuous_arcsin.comp (by fun_prop))
  by_cases h : 2 * Real.arcsin (u / 2) ∈ tsupport χ
  · have hs : |2 * Real.arcsin (u / 2)| < δ := abs_lt.mpr (hχ.support h)
    obtain ⟨h2, he⟩ := coord_angle (hs.trans_le hδ)
    have hb := abs_lt.mp h2
    have hu : |u| < δ := by
      rw [← he]
      exact (abs_coord_le _).trans_lt hs
    have hh : ContDiffAt ℝ ∞ (fun u : ℝ => u / 2) u := by fun_prop
    have ha0 : ContDiffAt ℝ ∞ (fun u : ℝ => Real.arcsin (u / 2)) u :=
      ContDiffAt.comp (g := Real.arcsin) u
        (Real.contDiffAt_arcsin (by linarith [hb.1]) (by linarith [hb.2])) hh
    have ha : ContDiffAt ℝ ∞ (fun u : ℝ => 2 * Real.arcsin (u / 2)) u :=
      contDiffAt_const.mul ha0
    have h1 : ContDiffAt ℝ ∞ (fun u : ℝ => (χ (2 * Real.arcsin (u / 2)) : ℂ)) u :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp u (hχ.smooth.contDiffAt.comp u ha)
    have h3 : AnalyticAt ℝ (fun u : ℝ => circleProfile g ((u : ℂ) ^ 2)) u :=
      AnalyticAt.fun_comp (f := fun u : ℝ => (u : ℂ) ^ 2) (hg u hu).restrictScalars
        ((Complex.ofRealCLM.analyticAt u).pow 2)
    exact h1.mul h3.contDiffAt
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds h)] with t ht
    rw [circleAmp, image_eq_zero_of_notMem_tsupport ht]
    simp

private theorem profile_at_coord {g : ℂ → ℂ} {φ T : ℝ} (hφ : |φ| < 1)
    (hg : g ((Real.tan φ ^ 2 : ℝ) : ℂ) = (T : ℂ)) :
    (Real.cos (φ / 2) : ℂ) * circleProfile g (((2 * Real.sin (φ / 2) : ℝ) : ℂ) ^ 2) =
      ((Real.cos φ * T : ℝ) : ℂ) := by
  have hb := abs_lt.mp hφ
  have hp := Real.pi_gt_three
  have hc2 : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have h1 : (1 : ℂ) - ((2 * Real.sin (φ / 2) : ℝ) : ℂ) ^ 2 / 2 = (Real.cos φ : ℂ) := by
    have h : 1 - (2 * Real.sin (φ / 2)) ^ 2 / 2 = Real.cos φ := by
      have h3 := Real.cos_two_mul (φ / 2)
      have h4 := Real.sin_sq_add_cos_sq (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at h3
      rw [h3]
      linarith
    exact_mod_cast h
  have h2 : (1 : ℂ) - ((2 * Real.sin (φ / 2) : ℝ) : ℂ) ^ 2 / 4 =
      ((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) := by
    have h : 1 - (2 * Real.sin (φ / 2)) ^ 2 / 4 = Real.cos (φ / 2) ^ 2 := by
      have h4 := Real.sin_sq_add_cos_sq (φ / 2)
      linarith
    exact_mod_cast h
  have h3 : ((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.cos (φ / 2) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hc2.le]
  have h4 : ((Real.cos φ : ℂ) ^ 2)⁻¹ - 1 = ((Real.tan φ ^ 2 : ℝ) : ℂ) := by
    have h : (Real.cos φ ^ 2)⁻¹ - 1 = Real.tan φ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq]
      field_simp
    exact_mod_cast h
  have hn : (Real.cos (φ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc2.ne'
  rw [circleProfile, h1, h2, h3, h4, hg, Complex.ofReal_mul]
  field_simp

private theorem kernel_coord (L k φ : ℝ) :
    Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) *
        kernel (I * ((L / (2 * Real.pi) * k : ℝ) : ℂ)) (2 * Real.sin (φ / 2)) =
      Complex.exp (Complex.I * ((k * L * Real.cos φ : ℝ) : ℂ)) := by
  have h : Real.cos φ = 1 - (2 * Real.sin (φ / 2)) ^ 2 / 2 := by
    have h3 := Real.cos_two_mul (φ / 2)
    have h4 := Real.sin_sq_add_cos_sq (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h3
    rw [h3]
    linarith
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [kernel, ← Complex.exp_add, h]
  congr 1
  push_cast
  field_simp
  ring

/-- The circle integral is an exact quadratic-phase integral. -/
private theorem circle_eq_pairing {χ : ℝ → ℝ} {δ : ℝ} (hχ : CircleCutoff χ δ) (hδ : δ ≤ 1)
    {g : ℂ → ℂ} {T : ℝ → ℝ} (hT : ∀ x : ℝ, 0 < x → g (x : ℂ) = (T x : ℂ)) (L k : ℝ) :
    (∫ φ : ℝ, Complex.exp (Complex.I * ((k * L * Real.cos φ : ℝ) : ℂ)) *
      ((Real.cos φ * χ φ * T (Real.tan φ ^ 2) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) *
        pairing (I * ((L / (2 * Real.pi) * k : ℝ) : ℂ)) (circleAmp χ g) := by
  let s : Set ℝ := Set.Ioo (-1) 1
  let c : ℝ → ℝ := fun φ => 2 * Real.sin (φ / 2)
  let G : ℝ → ℂ := fun u => kernel (I * ((L / (2 * Real.pi) * k : ℝ) : ℂ)) u * circleAmp χ g u
  have hinj : Set.InjOn c s := by
    intro x hx y hy he
    have h1 := angle_coord (abs_lt.mpr hx)
    have h2 := angle_coord (abs_lt.mpr hy)
    change 2 * Real.sin (x / 2) = 2 * Real.sin (y / 2) at he
    rw [← h1, ← h2, he]
  have hder : ∀ x ∈ s, HasDerivWithinAt c (Real.cos (x / 2)) s x := by
    intro x _
    have h := (((hasDerivAt_id x).div_const 2).sin).const_mul 2
    have h' : HasDerivAt c (2 * (Real.cos (x / 2) * (1 / 2))) x := h
    rw [show 2 * (Real.cos (x / 2) * (1 / 2)) = Real.cos (x / 2) by ring] at h'
    exact h'.hasDerivWithinAt
  have hout : ∀ u, u ∉ c '' s → G u = 0 := by
    intro u hu
    have hn : ¬ |2 * Real.arcsin (u / 2)| < 1 := fun h =>
      hu ⟨_, abs_lt.mp h, (coord_angle h).2⟩
    change _ * circleAmp χ g u = 0
    rw [circleAmp, cutoff_zero hχ (hδ.trans (not_lt.mp hn))]
    simp
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj G
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout] at hchange
  have hl : ∀ φ, φ ∉ s → Complex.exp (Complex.I * ((k * L * Real.cos φ : ℝ) : ℂ)) *
      ((Real.cos φ * χ φ * T (Real.tan φ ^ 2) : ℝ) : ℂ) = 0 := by
    intro φ hφ
    have hn : ¬ |φ| < 1 := fun h => hφ (abs_lt.mp h)
    rw [cutoff_zero hχ (hδ.trans (not_lt.mp hn))]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hl]
  change _ = _ * ∫ u : ℝ, G u
  rw [hchange, ← integral_const_mul]
  apply integral_congr_ae
  have h00 : ∀ᵐ φ : ℝ, φ ≠ 0 := by
    have h := compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) 0)
    exact h
  have h0 : ∀ᵐ φ : ℝ ∂(volume.restrict s), φ ≠ 0 := ae_restrict_of_ae h00
  filter_upwards [h0, ae_restrict_mem measurableSet_Ioo] with φ hφ hs
  have hφ1 : |φ| < 1 := abs_lt.mpr hs
  have hb := abs_lt.mp hφ1
  have hp := Real.pi_gt_three
  have hc2 : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have htan : 0 < Real.tan φ ^ 2 := by
    have hcp : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hsn : Real.sin φ ≠ 0 := by
      intro h
      exact hφ ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hb.1]) (by linarith [hb.2])).mp h)
    rw [Real.tan_eq_sin_div_cos]
    positivity
  have hprof := profile_at_coord hφ1 (hT _ htan)
  change _ = Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) *
    (|Real.cos (φ / 2)| • (kernel (I * ((L / (2 * Real.pi) * k : ℝ) : ℂ)) (2 * Real.sin (φ / 2)) *
      ((χ (2 * Real.arcsin (2 * Real.sin (φ / 2) / 2)) : ℂ) *
        circleProfile g (((2 * Real.sin (φ / 2) : ℝ) : ℂ) ^ 2))))
  rw [angle_coord hφ1, abs_of_pos hc2, Complex.real_smul, ← kernel_coord L k φ]
  push_cast at hprof ⊢
  linear_combination (-(Complex.exp (Complex.I * ((k : ℂ) * L)) *
    kernel (I * ((L : ℂ) / (2 * Real.pi) * k)) (2 * Real.sin (φ / 2)) * χ φ)) * hprof

/-- Moments of the inverse Fourier transform are normalized even derivatives at zero. -/
private theorem moment_eq_deriv (S : 𝓢(ℝ, ℂ)) (j : ℕ) :
    (j.factorial : ℂ) * ((-4 * (Real.pi : ℂ) ^ 2) ^ j * moment (𝓕⁻ S) j) =
      I ^ j * iteratedDeriv (2 * j) S 0 := by
  let g : 𝓢(ℝ, ℂ) := 𝓕⁻ S
  have hfg : (𝓕 g : 𝓢(ℝ, ℂ)) = S := FourierTransform.fourier_fourierInv_eq S
  have hint : ∀ n : ℕ, (n : ℕ∞) ≤ ⊤ → Integrable (fun x : ℝ => x ^ n • g x) := by
    intro n _
    have h := g.integrable_pow_mul volume n
    refine (integrable_norm_iff ?_).mp (h.congr ?_)
    · exact ((continuous_id.pow n).smul g.continuous).aestronglyMeasurable
    · exact .of_forall fun x => by simp
  have h := congrFun (Real.iteratedDeriv_fourier (f := g) (N := ⊤) (n := 2 * j) hint le_top) 0
  have hS : (S : ℝ → ℂ) = 𝓕 (g : ℝ → ℂ) := by
    rw [← SchwartzMap.fourier_coe, hfg]
  have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [hS, h, Real.fourier_real_eq_integral_exp_smul]
  change (j.factorial : ℂ) * ((-4 * (Real.pi : ℂ) ^ 2) ^ j *
    ∫ x : ℝ, (I * (x : ℂ) ^ 2) ^ j / (j.factorial : ℂ) * g x) = _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext x
  have e : (-2 * (Real.pi : ℂ) * I * x) ^ (2 * j) =
      (-4 * (Real.pi : ℂ) ^ 2) ^ j * ((x : ℂ) ^ 2) ^ j := by
    rw [pow_mul, ← mul_pow]
    congr 1
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * x ^ 2) * Complex.I_sq
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, smul_eq_mul]
  rw [e, mul_pow I]
  field_simp

/-- The Borel normalization of a row germ is the circle profile on the
imaginary axis. -/
private theorem borelNormalized_eq (L : ℝ) (hL : 0 < L) (g : ℂ → ℂ) (ζ : ℂ) :
    borelNormalized L g ζ =
      (Complex.exp (Complex.I * Real.pi / 4) * (L / 2 : ℂ) ^ (1 / 2 : ℂ) / (2 * Real.pi)) *
        circleProfile g ((-2 * I / L) * ζ) := by
  have hn : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have h1 : (1 : ℂ) - (-2 * I / L) * ζ / 2 = 1 + I * ζ / L := by ring
  have h2 : (1 : ℂ) - (-2 * I / L) * ζ / 4 = 1 + I * ζ / (2 * L) := by
    field_simp
    ring
  rw [borelNormalized, borelU, borelZ, circleProfile, h1, h2, div_eq_mul_inv (1 + I * ζ / L),
    show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  ring

/-- The scale of the Fresnel factor. -/
private theorem fresnel_mul {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    (I * ((a * k : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt k : ℂ) * (I * (a : ℂ)) ^ (1 / 2 : ℂ) := by
  have h₁ : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have h₂ : I * (a : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
  rw [show I * ((a * k : ℝ) : ℂ) = (k : ℂ) * (I * (a : ℂ)) by push_cast; ring,
    Complex.cpow_def_of_ne_zero (mul_ne_zero h₁ h₂), Complex.log_ofReal_mul hk h₂,
    Complex.ofReal_log hk.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero h₁, ← Complex.cpow_def_of_ne_zero h₂,
    Real.sqrt_eq_rpow, Complex.ofReal_cpow hk.le]
  norm_num

/-- The two forms of the leading normalization of the circle integral. -/
private theorem leading_constant {L : ℝ} (hL : 0 < L) :
    I * L / (4 * Real.pi) * ((I * ((L / (2 * Real.pi) : ℝ) : ℂ)) ^ (1 / 2 : ℂ))⁻¹ =
      (Real.sqrt Real.pi : ℂ) *
        (Complex.exp (Complex.I * Real.pi / 4) * (L / 2 : ℂ) ^ (1 / 2 : ℂ) / (2 * Real.pi)) := by
  have hp := Real.pi_pos
  have ha : 0 < L / (2 * Real.pi) := by positivity
  have hI : I ^ (1 / 2 : ℂ) = Complex.exp (Complex.I * Real.pi / 4) := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]
    congr 1
    ring
  have h1 : (I * ((L / (2 * Real.pi) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (L / (2 * Real.pi)) : ℂ) * Complex.exp (Complex.I * Real.pi / 4) := by
    have h := fresnel_mul (a := 1) one_pos ha
    rw [one_mul, Complex.ofReal_one, mul_one, hI] at h
    exact h
  have h2 : (L / 2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (L / 2) : ℂ) := by
    rw [show (L / 2 : ℂ) = ((L / 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  have hs : Real.sqrt Real.pi * Real.sqrt (L / (2 * Real.pi)) = Real.sqrt (L / 2) := by
    rw [← Real.sqrt_mul hp.le]
    congr 1
    field_simp
  have hE : Complex.exp (Complex.I * Real.pi / 4) ^ 2 = I := by
    rw [← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (Complex.I * Real.pi / 4) = Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have hq : (Real.sqrt (L / 2) : ℂ) ^ 2 = L / 2 := by
    have h := Real.sq_sqrt (show 0 ≤ L / 2 by positivity)
    have h' := congrArg (fun x : ℝ => (x : ℂ)) h
    push_cast at h'
    exact h'
  have hs' : (Real.sqrt Real.pi : ℂ) * (Real.sqrt (L / (2 * Real.pi)) : ℂ) =
      (Real.sqrt (L / 2) : ℂ) := by exact_mod_cast hs
  have hn1 : (Real.sqrt (L / (2 * Real.pi)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  have hn2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hn3 := Complex.exp_ne_zero (Complex.I * Real.pi / 4)
  rw [h1, h2, ← div_eq_mul_inv, div_eq_iff (mul_ne_zero hn1 hn3)]
  clear hI h1 h2 hs
  generalize Complex.exp (Complex.I * Real.pi / 4) = E at hE hn3 ⊢
  generalize (Real.sqrt (L / 2) : ℂ) = s at hq hs' ⊢
  generalize (Real.sqrt (L / (2 * Real.pi)) : ℂ) = q at hn1 hs' ⊢
  generalize (Real.sqrt Real.pi : ℂ) = R at hs' ⊢
  field_simp
  linear_combination 2 * ((-2 * E ^ 2 * s) * hs' - 2 * E ^ 2 * hq - (L : ℂ) * hE)

/-- The half-integer Gamma value in factorial form. -/
private theorem gamma_half (j : ℕ) :
    Real.Gamma ((j : ℝ) + 1 / 2) * (4 ^ j * j.factorial) =
      (2 * j).factorial * Real.sqrt Real.pi := by
  induction j with
  | zero => simp [-one_div, Real.Gamma_one_half_eq]
  | succ j ih =>
    have h : ((j + 1 : ℕ) : ℝ) + 1 / 2 = ((j : ℝ) + 1 / 2) + 1 := by push_cast; ring
    rw [h, Real.Gamma_add_one (by positivity), show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    push_cast
    linear_combination (4 * ((j : ℝ) + 1 / 2) * (j + 1)) * ih

/-- The circle integral of every physical row has a complete selected
expansion whose Borel read is the row germ. The coefficients depend neither
on the cutoff nor on anything but the row and the period. -/
theorem rowCircle_expansion {L : ℝ} (hL : 0 < L) (r : Row) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℕ → ℂ, BorelRowExpansion L (fun _ : Fin 1 => r) c ∧
      ∀ χ : ℝ → ℝ, CircleCutoff χ δ → SelectedExpansion
        (fun k => Complex.exp (-(Complex.I * ((k * L : ℝ) : ℂ))) * rowCircle χ L r k) c := by
  obtain ⟨g, hg, hT⟩ := exists_row_germ r
  have hprof := circleProfile_analyticAt hg
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hprof.eventually_analyticAt
  let δ : ℝ := min 1 ρ
  have hδ : 0 < δ := lt_min one_pos hρ
  have hreg : ∀ u : ℝ, |u| < δ → AnalyticAt ℂ (circleProfile g) ((u : ℂ) ^ 2) := by
    intro u hu
    apply hball
    rw [dist_zero_right, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |u| < 1 := hu.trans_le (min_le_left _ _)
    have h2 : |u| < ρ := hu.trans_le (min_le_right _ _)
    nlinarith [abs_nonneg u]
  let K : ℂ := Complex.exp (Complex.I * Real.pi / 4) * (L / 2 : ℂ) ^ (1 / 2 : ℂ) / (2 * Real.pi)
  let c : ℕ → ℂ := fun j => (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) / (j.factorial : ℂ) *
    (K * ((-2 * I / L) ^ j * iteratedDeriv j (circleProfile g) 0))
  have hΓ (j : ℕ) : (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hfac (j : ℕ) : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hLn : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  refine ⟨δ, hδ, c, ⟨g, hg, ?_, ?_⟩, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hT x hx]
    simp [rowSum]
  · intro j
    have hf : borelNormalized L g = fun ζ => K * circleProfile g ((-2 * I / L) * ζ) :=
      funext (borelNormalized_eq L hL g)
    rw [hf, iteratedDeriv_const_mul_field, iteratedDeriv_comp_linear _ j hprof]
    have h1 := hΓ j
    have h2 := hfac j
    simp only [c]
    generalize (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) = G at h1 ⊢
    field_simp
  · intro χ hχ
    have hδ1 : δ ≤ 1 := min_le_left _ _
    let S : 𝓢(ℝ, ℂ) :=
      (circleAmp_compact hχ hδ1 g).toSchwartzMap (circleAmp_smooth hχ hδ1 hreg)
    let a : ℝ := L / (2 * Real.pi)
    have ha : 0 < a := div_pos hL (by positivity)
    let P : ℂ := (I * (a : ℂ)) ^ (1 / 2 : ℂ)
    have hP : P ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr ha.ne')))
    let V : Tower := scale (I * L / (4 * Real.pi) * P⁻¹) (quadraticTower a ha S)
    have hread := GlideResidual.read (delay V) (fun k =>
      Complex.exp (-(Complex.I * ((k * L : ℝ) : ℂ))) * rowCircle χ L r k) (by
        intro k hk
        have hsk : (Real.sqrt k : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk).ne'
        have hsq : (Real.sqrt k : ℂ) ^ 2 = (k : ℂ) := by exact_mod_cast Real.sq_sqrt hk.le
        have hv : (quadraticTower a ha S).value 0 k =
            (I * ((a * k : ℝ) : ℂ)) ^ (1 / 2 : ℂ) * pairing (I * ((a * k : ℝ) : ℂ)) S := by
          change (k : ℂ) ^ 0 * ((I * ((a * k : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
            pairing (I * ((a * k : ℝ) : ℂ)) S - ∑ l ∈ Finset.range 0, _) = _
          simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero]
        have hE : Complex.exp (-(Complex.I * ((k * L : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) = 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        change _ = (I * L / (4 * Real.pi) * P⁻¹) * (quadraticTower a ha S).value 0 k / k
        rw [hv, fresnel_mul ha hk, rowCircle,
          circle_eq_pairing hχ hδ1 (T := r.term waveVaryingFn waveOneFn) hT L k]
        change Complex.exp (-(Complex.I * ((k * L : ℝ) : ℂ))) * (I * L / (4 * Real.pi) *
          (Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) *
            pairing (I * ((a * k : ℝ) : ℂ)) (circleAmp χ g))) / _ = _
        have hSa : (S : ℝ → ℂ) = circleAmp χ g := rfl
        rw [hSa]
        change _ = I * L / (4 * Real.pi) * P⁻¹ * ((Real.sqrt k : ℂ) * P *
          pairing (I * ((a * k : ℝ) : ℂ)) (circleAmp χ g)) / k
        rw [← hsq]
        generalize pairing (I * ((a * k : ℝ) : ℂ)) (circleAmp χ g) = Q
        field_simp
        linear_combination (Q : ℂ) * hE)
    refine ⟨1, _, ?_, ?_, hread⟩
    · intro _
      exact interleave_even (delay V).coeff 0
    · intro j
      rw [show 1 + 1 + 2 * j = 2 * (j + 1) by ring, interleave_even]
      change c j = (I * L / (4 * Real.pi) * P⁻¹) *
        (((Real.pi / a : ℝ) : ℂ) ^ j * moment (𝓕⁻ S) j)
      have hm := moment_eq_deriv S j
      have hS : (S : ℝ → ℂ) =ᶠ[𝓝 0] fun u : ℝ => circleProfile g ((u : ℂ) ^ 2) := by
        have ht : Tendsto (fun u : ℝ => 2 * Real.arcsin (u / 2)) (𝓝 0) (𝓝 0) := by
          have hc : Continuous (fun u : ℝ => 2 * Real.arcsin (u / 2)) :=
            continuous_const.mul (Real.continuous_arcsin.comp (by fun_prop))
          simpa using hc.tendsto 0
        filter_upwards [ht.eventually hχ.near_one] with u hu
        change (χ (2 * Real.arcsin (u / 2)) : ℂ) * _ = _
        rw [hu]
        simp
      rw [hS.iteratedDeriv_eq] at hm
      have hd := iteratedDeriv_comp_sq j hprof
      have hG : (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) * (4 ^ j * j.factorial) =
          (2 * j).factorial * (Real.sqrt Real.pi : ℂ) := by exact_mod_cast gamma_half j
      have hK : I * L / (4 * Real.pi) * P⁻¹ = (Real.sqrt Real.pi : ℂ) * K := leading_constant hL
      have hpa : ((Real.pi / a : ℝ) : ℂ) ^ j * (I ^ j * 4 ^ j) =
          (-2 * I / L) ^ j * (-4 * (Real.pi : ℂ) ^ 2) ^ j := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        congr 1
        simp only [a]
        push_cast
        field_simp
      have hw : (-4 * (Real.pi : ℂ) ^ 2) ^ j ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
      have h4 : (4 : ℂ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hK]
      simp only [c]
      generalize iteratedDeriv (2 * j) (fun u : ℝ => circleProfile g ((u : ℂ) ^ 2)) 0 = D at hm hd
      generalize iteratedDeriv j (circleProfile g) 0 = D' at hd ⊢
      generalize moment (𝓕⁻ S) j = M at hm ⊢
      generalize (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) = G at hG ⊢
      generalize ((Real.pi / a : ℝ) : ℂ) ^ j = A at hpa ⊢
      generalize (-2 * I / (L : ℂ)) ^ j = B at hpa ⊢
      generalize (-4 * (Real.pi : ℂ) ^ 2) ^ j = W at hpa hm hw
      generalize (4 : ℂ) ^ j = F at hG hpa h4
      have hj := hfac j
      generalize (j.factorial : ℂ) = J at hm hd hG hj ⊢
      generalize ((2 * j).factorial : ℂ) = J2 at hd hG
      generalize (Real.sqrt Real.pi : ℂ) = R at hG ⊢
      generalize I ^ j = Z at hm hpa
      have hgoal : (W * F * J * J) * (G / J * (K * (B * D'))) =
          (W * F * J * J) * (R * K * (A * M)) := by
        have e : (W * F * J * J) * (G / J * (K * (B * D'))) = W * F * J * G * K * B * D' := by
          field_simp
        rw [e]
        linear_combination (W * K * B * D') * hG - (R * K * F * J * A) * hm -
          (R * K * J * D) * hpa - (R * K * B * W) * hd
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hw h4) hj) hj) hgoal

end HearingTetrahedra.Wave.PeriodicTrace
