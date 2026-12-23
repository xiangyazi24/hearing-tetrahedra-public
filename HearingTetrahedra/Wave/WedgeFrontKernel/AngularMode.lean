import HearingTetrahedra.Wave.WedgeFrontKernel.FreeKernel
import HearingTetrahedra.Wave.WedgeFrontKernel.GaussianDetermination
import HearingTetrahedra.Wave.WedgeFrontKernel.ModeSummability
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The wave kernel of one angular mode

For one angular order the spectral integral of a function of the frequency is a superposition of
free kernels: over the chords at the angles of the circular part and over the paths of the
hyperbolic part of the Schläfli integral. The identity holds for Gaussians, hence for the cosine
transforms of time tests.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
open HearingTetrahedra.Wave.WedgeFront

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The frequency of a pair of a radial and an axial frequency. -/
def modeFrequency (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

/-- The square of the frequency. -/
theorem modeFrequency_sq (p : ℝ × ℝ) : modeFrequency p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The frequency is measurable. -/
theorem measurable_modeFrequency : Measurable modeFrequency := by
  unfold modeFrequency
  fun_prop

/-- Functions of the frequency with decay are integrable against an angular mode. -/
theorem integrable_modeDensity {k : ℝ → ℂ} (hk : Continuous k) {C : ℝ}
    (hC : ∀ x, ‖k x‖ ≤ C / (1 + x ^ 2) ^ 5) {μ r r' : ℝ} (hμ : 1 < μ) (hr : 0 < r)
    (hr' : 0 < r') (Z : ℝ) :
    Integrable (fun p => k (modeFrequency p) * modeDensity μ r r' Z p) modeMeasure := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  constructor
  · exact ((hk.measurable.comp measurable_modeFrequency).mul
      (measurable_modeDensity (by linarith) hr.le hr'.le Z)).aestronglyMeasurable
  · obtain ⟨D, -, hD⟩ := exists_mode_bound (max r r')
    have h := hD μ r r' Z hμ hr (le_max_left _ _) hr' (le_max_right _ _)
    have h1 (p : ℝ × ℝ) : ‖k (modeFrequency p) * modeDensity μ r r' Z p‖ₑ ≤
        ENNReal.ofReal C * ENNReal.ofReal (‖modeDensity μ r r' Z p‖ *
          (1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 5)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hC0, norm_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := hC (modeFrequency p)
      rw [modeFrequency_sq, ← add_assoc] at h2
      calc _ ≤ C / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 5 * ‖modeDensity μ r r' Z p‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = _ := by ring
    refine (lintegral_mono h1).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.trans_lt ENNReal.ofReal_lt_top)

/-- Gaussians have the decay required of functions of the frequency. -/
theorem exists_gaussian_decay {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ x : ℝ, ‖(Real.exp (-t * x ^ 2) : ℂ)‖ ≤ C / (1 + x ^ 2) ^ 5 := by
  refine ⟨(1 + 5 / t) ^ 5, fun x => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, le_div_iff₀ (by positivity)]
  have h1 : 1 + x ^ 2 ≤ (1 + 5 / t) * Real.exp (t * x ^ 2 / 5) := by
    have h2 := Real.add_one_le_exp (t * x ^ 2 / 5)
    have h3 : 1 + x ^ 2 ≤ (1 + 5 / t) * (t * x ^ 2 / 5 + 1) := by
      have h4 : (1 + 5 / t) * (t * x ^ 2 / 5 + 1) = 1 + x ^ 2 + t * x ^ 2 / 5 + 5 / t := by
        field_simp
        ring
      rw [h4]
      have h5 : 0 ≤ t * x ^ 2 / 5 + 5 / t := by positivity
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h6 := pow_le_pow_left₀ (by positivity) h1 5
  have h7 : Real.exp (t * x ^ 2 / 5) ^ 5 = Real.exp (t * x ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, h7] at h6
  calc _ ≤ Real.exp (-t * x ^ 2) * ((1 + 5 / t) ^ 5 * Real.exp (t * x ^ 2)) :=
        mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
    _ = (1 + 5 / t) ^ 5 * (Real.exp (-t * x ^ 2) * Real.exp (t * x ^ 2)) := by ring
    _ = _ := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

/-- The weight of a ray in the Schläfli integral of order `μ`. Nonpositive parameters
belong to the circular part and positive ones to the hyperbolic part. -/
def rayWeight (μ p : ℝ) : ℝ :=
  if p ≤ 0 then Real.cos (μ * p) else -(Real.sin (Real.pi * μ) * Real.exp (-μ * p))

/-- The length of a ray. -/
def rayLength (A B p : ℝ) : ℝ :=
  if p ≤ 0 then Real.sqrt (A - B * Real.cos p) else Real.sqrt (A + B * Real.cosh p)

/-- The weights are measurable. -/
theorem measurable_rayWeight (μ : ℝ) : Measurable (rayWeight μ) :=
  Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

/-- The lengths are measurable. -/
theorem measurable_rayLength (A B : ℝ) : Measurable (rayLength A B) :=
  Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

/-- The weights are integrable. -/
theorem integrableOn_rayWeight {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (rayWeight μ) (Ioi (-Real.pi)) := by
  rw [← Ioc_union_Ioi_eq_Ioi (neg_nonpos.mpr Real.pi_pos.le)]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_fun (f := fun p => Real.cos (μ * p)) ?_
      (fun p hp => (if_pos hp.2).symm) measurableSet_Ioc
    exact (by fun_prop : Continuous fun p => Real.cos (μ * p)).integrableOn_Ioc
  · refine IntegrableOn.congr_fun
      (f := fun p => -(Real.sin (Real.pi * μ) * Real.exp (-μ * p))) ?_
      (fun p hp => (if_neg (not_le.mpr hp)).symm) measurableSet_Ioi
    exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0).const_mul _).neg

/-- The lengths are positive almost everywhere. -/
theorem rayLength_pos {A B p : ℝ} (hB : 0 < B) (hA : B ≤ A) (hp : -Real.pi < p) (h0 : p ≠ 0) :
    0 < rayLength A B p := by
  unfold rayLength
  split_ifs with h
  · have h1 : p < 0 := lt_of_le_of_ne h h0
    have h2 : Real.cos p < 1 := by
      have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith : -p ≤ Real.pi)
        (by linarith : 0 < -p)
      rwa [Real.cos_zero, Real.cos_neg] at h3
    exact Real.sqrt_pos.mpr (by nlinarith)
  · have h1 := Real.cosh_pos p
    exact Real.sqrt_pos.mpr (by nlinarith)

/-- The measure of a ray parameter and a frequency. -/
def rayMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (-Real.pi))).prod (volume.restrict (Ioi 0))

/-- The spectral density of the superposition of free kernels. -/
def rayDensity (μ A B : ℝ) (q : ℝ × ℝ) : ℂ :=
  ((4 * Real.pi * rayWeight μ q.1 * freeDensity (rayLength A B q.1) q.2 : ℝ) : ℂ)

/-- The free density of a ray grows at most quadratically. -/
theorem abs_freeDensity_ray_le (A B p x : ℝ) : |freeDensity (rayLength A B p) x| ≤ x ^ 2 := by
  have h0 : 0 ≤ rayLength A B p := by
    unfold rayLength
    split_ifs <;> exact Real.sqrt_nonneg _
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    simpa [freeDensity] using sq_nonneg x
  · exact abs_freeDensity_le h x

/-- A decaying function of the frequency is integrable against a quadratic weight. -/
theorem integrable_decay_sq {k : ℝ → ℂ} (hk : Continuous k) {C : ℝ}
    (hC : ∀ x, ‖k x‖ ≤ C / (1 + x ^ 2) ^ 5) : Integrable fun x : ℝ => ‖k x‖ * x ^ 2 := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine (integrable_inv_one_add_sq.const_mul C).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_right (hC x) (sq_nonneg x)).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have h2 : x ^ 2 * (1 + x ^ 2) ≤ (1 + x ^ 2) ^ 5 := by
    calc x ^ 2 * (1 + x ^ 2) ≤ (1 + x ^ 2) * (1 + x ^ 2) := by nlinarith [sq_nonneg x]
      _ = (1 + x ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h2 hC0]

/-- Functions of the frequency with decay are integrable against the ray density, and the
frequency integral can be taken first. -/
theorem integral_rayDensity {k : ℝ → ℂ} (hk : Continuous k) {C : ℝ}
    (hC : ∀ x, ‖k x‖ ≤ C / (1 + x ^ 2) ^ 5) {μ : ℝ} (hμ : 0 < μ) (A B : ℝ) :
    Integrable (fun q : ℝ × ℝ => k q.2 * rayDensity μ A B q) rayMeasure ∧
      ∫ q, k q.2 * rayDensity μ A B q ∂rayMeasure =
        ∫ p in Ioi (-Real.pi), ((4 * Real.pi * rayWeight μ p : ℝ) : ℂ) *
          ∫ x in Ioi (0 : ℝ), k x * (freeDensity (rayLength A B p) x : ℂ) := by
  have h1 : Integrable (fun q : ℝ × ℝ => k q.2 * rayDensity μ A B q) rayMeasure := by
    have h2 := ((integrableOn_rayWeight hμ).norm.const_mul (4 * Real.pi)).mul_prod
      (integrable_decay_sq hk hC).integrableOn (ν := volume.restrict (Ioi 0))
    refine h2.mono' ?_ (ae_of_all _ fun q => ?_)
    · refine (Measurable.mul (hk.measurable.comp measurable_snd) ?_).aestronglyMeasurable
      refine Complex.measurable_ofReal.comp ?_
      have h3 : Measurable fun q : ℝ × ℝ => rayWeight μ q.1 :=
        (measurable_rayWeight μ).comp measurable_fst
      have h4 : Measurable fun q : ℝ × ℝ => rayLength A B q.1 :=
        (measurable_rayLength A B).comp measurable_fst
      unfold freeDensity
      fun_prop
    · rw [norm_mul, rayDensity, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 4 * Real.pi), Real.norm_eq_abs]
      have h5 := abs_freeDensity_ray_le A B q.1 q.2
      calc _ = 4 * Real.pi * |rayWeight μ q.1| * ‖k q.2‖ *
            |freeDensity (rayLength A B q.1) q.2| := by ring
        _ ≤ 4 * Real.pi * |rayWeight μ q.1| * ‖k q.2‖ * q.2 ^ 2 :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring
  refine ⟨h1, ?_⟩
  rw [rayMeasure, integral_prod _ h1]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [rayDensity]
  push_cast
  ring

end HearingTetrahedra.Wave.WedgeFrontKernel
