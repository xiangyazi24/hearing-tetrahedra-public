import HearingTetrahedra.Wave.WedgeFrontKernel.AngularMode

/-!
# The time-tested wave kernel of one angular mode

The Gaussian identity of an angular mode is evaluated by the Weber integral on the spectral side
and by the Schläfli integral on the side of the rays. Gaussians determine the identity for the
cosine transform of a time test `φ`; there the free kernel at distance `R` is `-φ' R / (2 π R)`.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
open HearingTetrahedra.Wave.WedgeFront

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The Gaussian integral of a character. -/
theorem integral_gaussian_character {t : ℝ} (ht : 0 < t) (Z : ℝ) :
    ∫ x : ℝ, (Real.exp (-t * x ^ 2) : ℂ) * Complex.exp ((x * Z : ℝ) * Complex.I) =
      ((Real.sqrt (Real.pi / t) * Real.exp (-Z ^ 2 / (4 * t)) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (t : ℂ))
    (by simpa only [Complex.ofReal_re] using ht) (Z : ℂ)
  have h1 : ((Real.pi : ℂ) / t) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / t) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  rw [h1] at h
  push_cast
  convert h using 1
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [mul_comm]
    congr 2
    ring

/-- The Gaussian integral of an angular mode on the spectral side. -/
theorem integral_gaussian_modeDensity {μ t r r' : ℝ} (hμ : 0 ≤ μ) (ht : 0 < t) (hr : 0 < r)
    (hr' : 0 < r') (Z : ℝ) :
    ∫ p, (Real.exp (-t * modeFrequency p ^ 2) : ℂ) * modeDensity μ r r' Z p ∂modeMeasure =
      ((Real.sqrt (Real.pi / t) / (2 * t) *
        Real.exp (-(r ^ 2 + r' ^ 2 + Z ^ 2) / (4 * t)) *
          modifiedBesselI μ (r * r' / (2 * t)) : ℝ) : ℂ) := by
  have h1 (p : ℝ × ℝ) : (Real.exp (-t * modeFrequency p ^ 2) : ℂ) * modeDensity μ r r' Z p =
      ((Real.exp (-t * p.1 ^ 2) * modeRadial μ r r' p.1 : ℝ) : ℂ) *
        ((Real.exp (-t * p.2 ^ 2) : ℂ) * Complex.exp ((p.2 * Z : ℝ) * Complex.I)) := by
    rw [modeFrequency_sq, mul_add, Real.exp_add, modeDensity]
    push_cast
    ring
  simp only [h1]
  rw [modeMeasure, integral_prod_mul
    (fun s : ℝ => ((Real.exp (-t * s ^ 2) * modeRadial μ r r' s : ℝ) : ℂ))
    (fun x : ℝ => (Real.exp (-t * x ^ 2) : ℂ) * Complex.exp ((x * Z : ℝ) * Complex.I)),
    integral_gaussian_character ht, integral_complex_ofReal, (weber_modeRadial hμ ht hr hr').2,
    ← Complex.ofReal_mul]
  congr 1
  rw [show -(r ^ 2 + r' ^ 2 + Z ^ 2) / (4 * t) = -(r ^ 2 + r' ^ 2) / (4 * t) + -Z ^ 2 / (4 * t) by
    ring, Real.exp_add]
  ring

/-- The heat kernel along the rays of one angular order. -/
theorem integral_rayWeight_heatFree {μ t A B : ℝ} (hμ : 1 < μ) (ht : 0 < t) (hB : 0 < B)
    (hA : B ≤ A) :
    ∫ p in Ioi (-Real.pi), 4 * Real.pi * rayWeight μ p * heatFree t (rayLength A B p) =
      4 * Real.pi / (8 * (Real.pi * t) * Real.sqrt (Real.pi * t)) * Real.exp (-A / (4 * t)) *
        (Real.pi * modifiedBesselI μ (B / (4 * t))) := by
  let z := B / (4 * t)
  let K := 4 * Real.pi / (8 * (Real.pi * t) * Real.sqrt (Real.pi * t)) * Real.exp (-A / (4 * t))
  have hz : 0 < z := by positivity
  have h1 : ∀ p ∈ Ioc (-Real.pi) 0, 4 * Real.pi * rayWeight μ p * heatFree t (rayLength A B p) =
      K * (Real.exp (z * Real.cos p) * Real.cos (μ * p)) := by
    intro p hp
    have h2 : Real.exp (-(A - B * Real.cos p) / (4 * t)) =
        Real.exp (-A / (4 * t)) * Real.exp (z * Real.cos p) := by
      rw [← Real.exp_add]
      congr 1
      simp only [z]
      ring
    rw [rayWeight, if_pos hp.2, rayLength, if_pos hp.2, heatFree,
      Real.sq_sqrt (by nlinarith [Real.cos_le_one p]), h2]
    simp only [K]
    ring
  have h3 : ∀ p ∈ Ioi (0 : ℝ), 4 * Real.pi * rayWeight μ p * heatFree t (rayLength A B p) =
      K * (-(Real.sin (Real.pi * μ) * Real.exp (-(z * Real.cosh p + μ * p)))) := by
    intro p hp
    have h4 : Real.exp (-(A + B * Real.cosh p) / (4 * t)) * Real.exp (-μ * p) =
        Real.exp (-A / (4 * t)) * Real.exp (-(z * Real.cosh p + μ * p)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [z]
      ring
    rw [rayWeight, if_neg (not_le.mpr hp), rayLength, if_neg (not_le.mpr hp), heatFree,
      Real.sq_sqrt (by nlinarith [Real.cosh_pos p])]
    simp only [K]
    linear_combination (-(4 * Real.pi * Real.sin (Real.pi * μ) /
      (8 * (Real.pi * t) * Real.sqrt (Real.pi * t)))) * h4
  have hi1 : IntegrableOn (fun p => K * (Real.exp (z * Real.cos p) * Real.cos (μ * p)))
      (Ioc (-Real.pi) 0) :=
    (by fun_prop : Continuous fun p =>
      K * (Real.exp (z * Real.cos p) * Real.cos (μ * p))).integrableOn_Ioc
  have hi2 : IntegrableOn (fun p : ℝ => K * (-(Real.sin (Real.pi * μ) *
      Real.exp (-(z * Real.cosh p + μ * p))))) (Ioi 0) :=
    (((GermFormula.BlockAmplitude.angularHyperbolic_integrable (by linarith) hz.le).const_mul
      _).neg).const_mul _
  rw [← Ioc_union_Ioi_eq_Ioi (neg_nonpos.mpr Real.pi_pos.le),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi1.congr_fun (fun p hp => (h1 p hp).symm) measurableSet_Ioc)
      (hi2.congr_fun (fun p hp => (h3 p hp).symm) measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_congr_fun measurableSet_Ioi h3,
    integral_const_mul, integral_const_mul, integral_neg, integral_const_mul, ← mul_add]
  congr 1
  have h5 : ∫ p in Ioc (-Real.pi) 0, Real.exp (z * Real.cos p) * Real.cos (μ * p) =
      ∫ v in (0 : ℝ)..Real.pi, Real.exp (z * Real.cos v) * Real.cos (μ * v) := by
    rw [← intervalIntegral.integral_of_le (neg_nonpos.mpr Real.pi_pos.le), ← neg_zero (G := ℝ),
      ← intervalIntegral.integral_comp_neg, neg_zero]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp
  rw [h5, schlaefli hμ hz, sub_eq_add_neg]

/-- The Gaussian integrals of an angular mode and of its rays agree. -/
theorem mode_gaussian {μ t r r' : ℝ} (hμ : 1 < μ) (ht : 0 < t) (hr : 0 < r) (hr' : 0 < r')
    (Z : ℝ) :
    ∫ p, (Real.exp (-t * modeFrequency p ^ 2) : ℂ) * modeDensity μ r r' Z p ∂modeMeasure =
      ∫ q, (Real.exp (-t * q.2 ^ 2) : ℂ) *
        rayDensity μ (r ^ 2 + r' ^ 2 + Z ^ 2) (2 * (r * r')) q ∂rayMeasure := by
  let A := r ^ 2 + r' ^ 2 + Z ^ 2
  let B := 2 * (r * r')
  have hB : 0 < B := by positivity
  have hA : B ≤ A := by
    simp only [A, B]
    nlinarith [sq_nonneg (r - r'), sq_nonneg Z]
  obtain ⟨C, hC⟩ := exists_gaussian_decay ht
  rw [integral_gaussian_modeDensity (by linarith) ht hr hr' Z,
    (integral_rayDensity (k := fun x => (Real.exp (-t * x ^ 2) : ℂ)) (by fun_prop) hC
      (by linarith) A B).2]
  have h1 : ∀ᵐ p ∂volume.restrict (Ioi (-Real.pi)), ((4 * Real.pi * rayWeight μ p : ℝ) : ℂ) *
      ∫ x in Ioi (0 : ℝ), (Real.exp (-t * x ^ 2) : ℂ) * (freeDensity (rayLength A B p) x : ℂ) =
        ((4 * Real.pi * rayWeight μ p * heatFree t (rayLength A B p) : ℝ) : ℂ) := by
    have h0 : ∀ᵐ p : ℝ ∂volume.restrict (Ioi (-Real.pi)), p ≠ 0 :=
      ae_restrict_of_ae (Measure.ae_ne volume 0)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h0] with p hp hp0
    rw [← integral_gaussian_freeDensity ht (rayLength_pos hB hA hp hp0),
      Complex.ofReal_mul (4 * Real.pi * rayWeight μ p),
      ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rw [integral_congr_ae h1, integral_complex_ofReal, integral_rayWeight_heatFree hμ ht hB hA]
  congr 1
  have h2 : B / (4 * t) = r * r' / (2 * t) := by
    simp only [B]
    field_simp
    ring
  rw [h2]
  change _ = 4 * Real.pi / (8 * (Real.pi * t) * Real.sqrt (Real.pi * t)) *
    Real.exp (-(r ^ 2 + r' ^ 2 + Z ^ 2) / (4 * t)) * _
  rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
  have h3 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have h4 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h5 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h6 := Real.pi_pos
  field_simp
  rw [h3]
  ring

/-- The free kernel of the cosine transform of a time test. -/
def rayKernel (φ : ℝ → ℂ) (R : ℝ) : ℂ := -deriv φ R / (2 * Real.pi * R)

/-- The cosine transform of a time test has the decay required of functions of the
frequency. -/
theorem cosineTransform_decay {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖cosineTransform φ x‖ ≤ C / (1 + x ^ 2) ^ M := by
  obtain ⟨C, hC0, hC⟩ := timeTransform_decay hφ hc M
  refine ⟨C + C, by positivity, fun x => ?_⟩
  have h2 := hC (-x)
  rw [neg_sq] at h2
  rw [add_div]
  exact (norm_add_le _ _).trans (add_le_add (hC x) h2)

/-- The time-tested wave kernel of one angular mode is a superposition of free kernels
along the rays of the Schläfli integral. -/
theorem mode_wave {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 0) {μ r r' : ℝ} (hμ : 1 < μ) (hr : 0 < r) (hr' : 0 < r') (Z : ℝ) :
    ∫ p, cosineTransform φ (modeFrequency p) * modeDensity μ r r' Z p ∂modeMeasure =
      ∫ p in Ioi (-Real.pi), ((4 * Real.pi * rayWeight μ p : ℝ) : ℂ) *
        rayKernel φ (rayLength (r ^ 2 + r' ^ 2 + Z ^ 2) (2 * (r * r')) p) := by
  let A := r ^ 2 + r' ^ 2 + Z ^ 2
  let B := 2 * (r * r')
  have hB : 0 < B := by positivity
  have hA : B ≤ A := by
    simp only [A, B]
    nlinarith [sq_nonneg (r - r'), sq_nonneg Z]
  obtain ⟨C, hC0, hC⟩ := cosineTransform_decay hφ hc 5
  have hk : Continuous (cosineTransform φ) :=
    (continuous_timeTransform hφ hc).add ((continuous_timeTransform hφ hc).comp continuous_neg)
  obtain ⟨hi, he⟩ := integral_rayDensity hk hC (by linarith : 0 < μ) A B
  have hM (x : ℝ) : ‖cosineTransform φ x‖ ≤ C := by
    refine (hC x).trans (div_le_self hC0 (one_le_pow₀ ?_))
    nlinarith [sq_nonneg x]
  have h0 : Tendsto (cosineTransform φ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => C / (1 + x ^ 2) ^ 5) atTop (𝓝 0) := by
      refine Tendsto.const_div_atTop ?_ C
      refine (tendsto_pow_atTop (by norm_num : (5 : ℕ) ≠ 0)).comp ?_
      exact tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    exact squeeze_zero_norm hC h1
  have h := integral_eq_of_gaussian_complex (μ := modeMeasure) (ν := rayMeasure)
    measurable_modeFrequency (m := Prod.snd) measurable_snd
    (A := modeDensity μ r r' Z) (B := rayDensity μ A B)
    (fun t ht => (exists_gaussian_decay ht).elim fun D hD =>
      integrable_modeDensity (k := fun x => (Real.exp (-t * x ^ 2) : ℂ)) (by fun_prop) hD hμ hr
        hr' Z)
    (fun t ht => (exists_gaussian_decay ht).elim fun D hD =>
      (integral_rayDensity (k := fun x => (Real.exp (-t * x ^ 2) : ℂ)) (by fun_prop) hD
        (by linarith) A B).1)
    (fun t ht => mode_gaussian hμ ht hr hr' Z) hk (cosineTransform_neg φ) h0 hM
    (integrable_modeDensity hk hC hμ hr hr' Z) hi
  rw [h, he]
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ p : ℝ ∂volume.restrict (Ioi (-Real.pi)), p ≠ 0 :=
    ae_restrict_of_ae (Measure.ae_ne volume 0)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, h1] with p hp hp0
  rw [integral_cosineTransform_freeDensity hφ hc hs (rayLength_pos hB hA hp hp0), rayKernel]

end HearingTetrahedra.Wave.WedgeFrontKernel
