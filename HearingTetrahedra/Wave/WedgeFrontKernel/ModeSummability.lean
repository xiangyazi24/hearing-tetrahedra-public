import HearingTetrahedra.Wave.WedgeFrontKernel.ModifiedBesselBound
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Summability of the angular modes of a wedge

The spectral integral of an angular mode against an inverse power of the frequency is written as
a superposition of Gaussian integrals. The Weber integral and the bound of the modified Bessel
function by the inverse square of the order make the sum over the angular orders converge,
uniformly for bounded radii.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology
open HearingTetrahedra.Wave.WedgeFront

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The Bessel function of the absolute value is measurable. -/
theorem measurable_besselJ {μ : ℝ} (hμ : 0 ≤ μ) (r : ℝ) (hr : 0 ≤ r) :
    Measurable fun s : ℝ => besselJ μ (|s| * r) := by
  apply measurable_of_tendsto_metrizable (f := fun N (s : ℝ) =>
    ∑ k ∈ Finset.range N, besselTerm μ (|s| * r) k)
  · intro N
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    unfold besselTerm modifiedBesselTerm
    fun_prop
  · exact tendsto_pi_nhds.mpr fun s =>
      (summable_besselTerm hμ (by positivity : 0 ≤ |s| * r)).hasSum.tendsto_sum_nat

/-- The measure of the radial and the axial frequency. -/
def modeMeasure : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod volume

/-- The frequency measure is sigma-finite. -/
instance : SigmaFinite modeMeasure :=
  inferInstanceAs (SigmaFinite ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)))

/-- The radial density of an angular mode at two radii. -/
def modeRadial (μ r r' s : ℝ) : ℝ := s * (besselJ μ (|s| * r) * besselJ μ (|s| * r'))

/-- The radial density is measurable. -/
theorem measurable_modeRadial {μ r r' : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    Measurable (modeRadial μ r r') :=
  measurable_id.mul ((measurable_besselJ hμ r hr).mul (measurable_besselJ hμ r' hr'))

/-- The Weber integral for the radial density. -/
theorem weber_modeRadial {μ t r r' : ℝ} (hμ : 0 ≤ μ) (ht : 0 < t) (hr : 0 < r) (hr' : 0 < r') :
    IntegrableOn (fun s => Real.exp (-t * s ^ 2) * modeRadial μ r r' s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), Real.exp (-t * s ^ 2) * modeRadial μ r r' s =
        1 / (2 * t) * Real.exp (-(r ^ 2 + r' ^ 2) / (4 * t)) *
          modifiedBesselI μ (r * r' / (2 * t)) := by
  obtain ⟨h1, h2⟩ := weber_integral hμ ht hr hr'
  have h3 : ∀ s ∈ Ioi (0 : ℝ), s * Real.exp (-t * s ^ 2) *
      (besselJ μ (s * r) * besselJ μ (s * r')) =
        Real.exp (-t * s ^ 2) * modeRadial μ r r' s := by
    intro s hs
    rw [modeRadial, abs_of_pos (mem_Ioi.mp hs)]
    ring
  exact ⟨h1.congr_fun h3 measurableSet_Ioi, by
    rw [← h2, setIntegral_congr_fun measurableSet_Ioi h3]⟩

/-- Monomials times the exponential are integrable. -/
theorem integrableOn_pow_mul_exp (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := 1)
    (by have := Nat.cast_nonneg (α := ℝ) n; linarith) one_pos one_pos
  simpa using h

/-- An inverse fifth power as a superposition of exponentials. -/
theorem integral_pow_exp {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ => t ^ 4 / 24 * Real.exp (-t * y)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ 4 / 24 * Real.exp (-t * y) = 1 / y ^ 5 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 4) (b := y) one_pos (by norm_num) hy
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 4) (b := y) (by norm_num)
    one_pos hy
  have h4 (t : ℝ) : t ^ (4 : ℝ) = t ^ 4 := by exact_mod_cast Real.rpow_natCast t 4
  have h1 (t : ℝ) : t ^ 4 / 24 * Real.exp (-t * y) =
      1 / 24 * (t ^ (4 : ℝ) * Real.exp (-y * t ^ (1 : ℝ))) := by
    rw [h4, Real.rpow_one, neg_mul, neg_mul, mul_comm t y]
    ring
  simp only [h1]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, h, show ((4 : ℝ) + 1) / 1 = ((4 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial, show -((4 : ℝ) + 1) / 1 = -((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hy.le, Real.rpow_natCast]
  norm_num [Nat.factorial]
  rw [mul_comm, mul_assoc]
  norm_num

/-- The Gaussian integral of the square density over both frequencies. -/
theorem gaussian_square {μ t r : ℝ} (hμ : 1 < μ) (ht : 0 < t) (hr : 0 < r) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-t * p.1 ^ 2) * modeRadial μ r r p.1 *
        Real.exp (-t * p.2 ^ 2)) modeMeasure ∧
      ∫ p, Real.exp (-t * p.1 ^ 2) * modeRadial μ r r p.1 * Real.exp (-t * p.2 ^ 2)
        ∂modeMeasure ≤ Real.sqrt (Real.pi / t) / (2 * t) * (1 + r ^ 2 / (2 * t)) ^ 2 / μ ^ 2 := by
  obtain ⟨h1, h2⟩ := weber_modeRadial (μ := μ) (by linarith) ht hr hr
  refine ⟨h1.mul_prod (integrable_exp_neg_mul_sq ht), ?_⟩
  rw [modeMeasure, integral_prod_mul (fun s => Real.exp (-t * s ^ 2) * modeRadial μ r r s)
    (fun z : ℝ => Real.exp (-t * z ^ 2)), h2, integral_gaussian]
  have h3 := modifiedBesselI_le hμ (z := r * r / (2 * t)) (by positivity)
  have h4 : Real.exp (-(r ^ 2 + r ^ 2) / (4 * t)) * Real.exp (r * r / (2 * t)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]
    congr 1
    field_simp
    ring
  have h5 : Real.exp (-(r ^ 2 + r ^ 2) / (4 * t)) * modifiedBesselI μ (r * r / (2 * t)) ≤
      (1 + r ^ 2 / (2 * t)) ^ 2 / μ ^ 2 := by
    calc _ ≤ Real.exp (-(r ^ 2 + r ^ 2) / (4 * t)) *
          ((1 + r * r / (2 * t)) ^ 2 * Real.exp (r * r / (2 * t)) / μ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = (Real.exp (-(r ^ 2 + r ^ 2) / (4 * t)) * Real.exp (r * r / (2 * t))) *
          ((1 + r * r / (2 * t)) ^ 2 / μ ^ 2) := by ring
      _ = _ := by rw [h4, one_mul, ← sq]
  calc _ = Real.sqrt (Real.pi / t) / (2 * t) * (Real.exp (-(r ^ 2 + r ^ 2) / (4 * t)) *
        modifiedBesselI μ (r * r / (2 * t))) := by ring
    _ ≤ Real.sqrt (Real.pi / t) / (2 * t) * ((1 + r ^ 2 / (2 * t)) ^ 2 / μ ^ 2) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- The time density that dominates the superposition for radii up to `S`. -/
def modeMajorant (S t : ℝ) : ℝ := (1 + t) * (t + S ^ 2) ^ 2 * Real.exp (-t)

/-- The time density is integrable. -/
theorem integrableOn_modeMajorant (S : ℝ) : IntegrableOn (modeMajorant S) (Ioi 0) := by
  have h (t : ℝ) : modeMajorant S t = t ^ 3 * Real.exp (-t) + (1 + 2 * S ^ 2) *
      (t ^ 2 * Real.exp (-t)) + (2 * S ^ 2 + S ^ 4) * (t ^ 1 * Real.exp (-t)) +
        S ^ 4 * (t ^ 0 * Real.exp (-t)) := by
    unfold modeMajorant
    ring
  rw [show modeMajorant S = _ from funext h]
  exact (((integrableOn_pow_mul_exp 3).add ((integrableOn_pow_mul_exp 2).const_mul _)).add
    ((integrableOn_pow_mul_exp 1).const_mul _)).add ((integrableOn_pow_mul_exp 0).const_mul _)

/-- The time density dominates. -/
theorem modeMajorant_bound {S t r μ : ℝ} (ht : 0 < t) (hr : 0 < r) (hrS : r ≤ S) :
    t ^ 4 / 24 * Real.exp (-t) *
        (Real.sqrt (Real.pi / t) / (2 * t) * (1 + r ^ 2 / (2 * t)) ^ 2 / μ ^ 2) ≤
      modeMajorant S t / μ ^ 2 := by
  have h1 : Real.sqrt (Real.pi / t) * t ≤ 2 * (1 + t) := by
    have h2 : Real.sqrt (Real.pi / t) * t = Real.sqrt (Real.pi * t) := by
      have h3 : Real.sqrt (Real.pi / t) * t = Real.sqrt (Real.pi / t) * Real.sqrt (t ^ 2) := by
        rw [Real.sqrt_sq ht.le]
      rw [h3, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    rw [h2]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.pi_lt_four, sq_nonneg (t - 1)]
  have h4 : (t + r ^ 2 / 2) ^ 2 ≤ (t + S ^ 2) ^ 2 := by
    have h5 : r ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hr.le hrS 2
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [sq_nonneg r]
  have h6 : t ^ 4 / 24 * Real.exp (-t) *
      (Real.sqrt (Real.pi / t) / (2 * t) * (1 + r ^ 2 / (2 * t)) ^ 2 / μ ^ 2) =
        (Real.sqrt (Real.pi / t) * t) * (t + r ^ 2 / 2) ^ 2 / 48 * Real.exp (-t) / μ ^ 2 := by
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp
    · field_simp
      ring
  rw [h6, modeMajorant]
  have h7 : (Real.sqrt (Real.pi / t) * t) * (t + r ^ 2 / 2) ^ 2 / 48 ≤
      (1 + t) * (t + S ^ 2) ^ 2 := by
    have h8 := mul_le_mul h1 h4 (by positivity) (by positivity)
    have h9 : 0 ≤ (1 + t) * (t + S ^ 2) ^ 2 := by positivity
    linarith
  gcongr

/-- The spectral integral of the square density against an inverse power. -/
theorem lintegral_square_le {S μ r : ℝ} (hμ : 1 < μ) (hr : 0 < r) (hrS : r ≤ S) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (modeRadial μ r r p.1 * (1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 5))
        ∂modeMeasure ≤
      ENNReal.ofReal ((∫ t in Ioi (0 : ℝ), modeMajorant S t) / μ ^ 2) := by
  let E : ℝ → ℝ × ℝ → ℝ := fun t p => t ^ 4 / 24 * Real.exp (-t) *
    (Real.exp (-t * p.1 ^ 2) * modeRadial μ r r p.1 * Real.exp (-t * p.2 ^ 2))
  have hmr : Measurable (modeRadial μ r r) := measurable_modeRadial (by linarith) hr.le hr.le
  have hpos : ∀ᵐ p : ℝ × ℝ ∂modeMeasure, 0 < p.1 := by
    have h : ∀ᵐ p : ℝ × ℝ ∂modeMeasure, p.1 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    exact h
  have hnn {s : ℝ} (hs : 0 < s) : 0 ≤ modeRadial μ r r s :=
    mul_nonneg hs.le (mul_self_nonneg _)
  have h1 : ∀ᵐ p : ℝ × ℝ ∂modeMeasure,
      ENNReal.ofReal (modeRadial μ r r p.1 * (1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 5)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (E t p) := by
    filter_upwards [hpos] with p hp
    obtain ⟨h2, h3⟩ := integral_pow_exp (y := 1 + p.1 ^ 2 + p.2 ^ 2) (by positivity)
    have h4 (t : ℝ) : E t p = modeRadial μ r r p.1 *
        (t ^ 4 / 24 * Real.exp (-t * (1 + p.1 ^ 2 + p.2 ^ 2))) := by
      have h5 : Real.exp (-t * (1 + p.1 ^ 2 + p.2 ^ 2)) =
          Real.exp (-t) * Real.exp (-t * p.1 ^ 2) * Real.exp (-t * p.2 ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [h5]
      simp only [E]
      ring
    simp only [h4]
    rw [← ofReal_integral_eq_lintegral_ofReal (h2.const_mul _), integral_const_mul, h3]
    refine ae_of_all _ fun t => mul_nonneg (hnn hp) (by positivity)
  rw [lintegral_congr_ae h1, lintegral_lintegral_swap]
  · have h5 : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ p, ENNReal.ofReal (E t p) ∂modeMeasure ≤
        ENNReal.ofReal (modeMajorant S t / μ ^ 2) := by
      intro t ht
      have ht0 : 0 < t := ht
      obtain ⟨h6, h7⟩ := gaussian_square hμ ht0 hr
      rw [← ofReal_integral_eq_lintegral_ofReal (h6.const_mul _), integral_const_mul]
      · refine ENNReal.ofReal_le_ofReal ?_
        refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans ?_
        exact modeMajorant_bound ht0 hr hrS
      · filter_upwards [hpos] with p hp
        have h8 := hnn hp
        simp only [Pi.zero_apply]
        positivity
    refine (setLIntegral_mono' measurableSet_Ioi h5).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_modeMajorant S).div_const _),
      integral_div]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    simp only [Pi.zero_apply, modeMajorant]
    positivity
  · have h9 : Measurable fun q : (ℝ × ℝ) × ℝ => E q.2 q.1 := by
      simp only [E]
      fun_prop
    exact h9.ennreal_ofReal.aemeasurable

/-- The spectral density of an angular mode at two radii and axial distance `Z`. -/
def modeDensity (μ r r' Z : ℝ) (p : ℝ × ℝ) : ℂ :=
  (modeRadial μ r r' p.1 : ℂ) * Complex.exp ((p.2 * Z : ℝ) * Complex.I)

/-- The density of an angular mode is measurable. -/
theorem measurable_modeDensity {μ r r' : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (hr' : 0 ≤ r') (Z : ℝ) :
    Measurable (modeDensity μ r r' Z) := by
  have h := measurable_modeRadial hμ hr hr'
  unfold modeDensity
  fun_prop

/-- The spectral integrals of the angular modes against an inverse power of the frequency
are bounded by the inverse square of the order, uniformly for bounded radii. -/
theorem exists_mode_bound (S : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ r r' Z : ℝ, 1 < μ → 0 < r → r ≤ S →
    0 < r' → r' ≤ S →
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖modeDensity μ r r' Z p‖ *
        (1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 5)) ∂modeMeasure ≤ ENNReal.ofReal (C / μ ^ 2) := by
  let I := ∫ t in Ioi (0 : ℝ), modeMajorant S t
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have ht0 : 0 < t := ht
    unfold modeMajorant
    positivity
  refine ⟨I + I, by positivity, fun μ r r' Z hμ hr hrS hr' hrS' => ?_⟩
  have hpos : ∀ᵐ p : ℝ × ℝ ∂modeMeasure, 0 < p.1 := by
    have h : ∀ᵐ p : ℝ × ℝ ∂modeMeasure, p.1 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    exact h
  have hm : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (modeRadial μ r r p.1 * (1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 5)) := by
    have h := measurable_modeRadial (μ := μ) (by linarith) hr.le hr.le
    fun_prop
  have h1 : ∀ᵐ p : ℝ × ℝ ∂modeMeasure, ENNReal.ofReal (‖modeDensity μ r r' Z p‖ *
      (1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 5)) ≤
        ENNReal.ofReal (modeRadial μ r r p.1 * (1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 5)) +
          ENNReal.ofReal (modeRadial μ r' r' p.1 * (1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 5)) := by
    filter_upwards [hpos] with p hp
    have h2 : 0 ≤ modeRadial μ r r p.1 := mul_nonneg hp.le (mul_self_nonneg _)
    have h3 : 0 ≤ modeRadial μ r' r' p.1 := mul_nonneg hp.le (mul_self_nonneg _)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [modeDensity, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      modeRadial, modeRadial, modeRadial, Real.norm_eq_abs, abs_mul, abs_of_pos hp, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (besselJ μ (p.1 * r) + besselJ μ (p.1 * r')),
        mul_self_nonneg (besselJ μ (p.1 * r)), mul_self_nonneg (besselJ μ (p.1 * r'))]
    · nlinarith [sq_nonneg (besselJ μ (p.1 * r) - besselJ μ (p.1 * r')),
        mul_self_nonneg (besselJ μ (p.1 * r)), mul_self_nonneg (besselJ μ (p.1 * r'))]
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_add_left hm, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (lintegral_square_le hμ hr hrS) (lintegral_square_le hμ hr' hrS')

end HearingTetrahedra.Wave.WedgeFrontKernel
