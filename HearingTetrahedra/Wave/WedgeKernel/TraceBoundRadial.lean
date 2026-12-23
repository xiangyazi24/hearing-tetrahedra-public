import HearingTetrahedra.Wave.WedgeKernel.TraceBoundTime
import HearingTetrahedra.Wave.LocalModel.HankelWeber
import HearingTetrahedra.Wave.LocalModel.HankelMajorant
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weber and Gaussian identities for the local trace

The radial frequency density is integrated against a Gaussian by Weber's
formula. Together with the axial Gaussian and the Gamma representation of the
cubic resolvent weight, this gives the exact heat-time decomposition used in
the trace bound.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology
open HearingTetrahedra.Wave.WedgeFront HearingTetrahedra.Wave.LocalModel

namespace HearingTetrahedra.Wave.WedgeKernel

/-- The measure of the radial and the axial frequency. -/
def modeMeasure : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod volume

/-- The frequency measure is sigma-finite. -/
instance : SigmaFinite modeMeasure :=
  inferInstanceAs (SigmaFinite ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)))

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

/-- The Bessel function is jointly measurable in the radius and the frequency. -/
theorem measurable_besselJ_mul {μ : ℝ} (hμ : 0 ≤ μ) :
    Measurable fun q : ℝ × ℝ => besselJ μ |q.1 * q.2| := by
  apply measurable_of_tendsto_metrizable (f := fun N (q : ℝ × ℝ) =>
    ∑ k ∈ Finset.range N, besselTerm μ |q.1 * q.2| k)
  · intro N
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    unfold besselTerm modifiedBesselTerm
    fun_prop
  · exact tendsto_pi_nhds.mpr fun q =>
      (summable_besselTerm hμ (abs_nonneg _)).hasSum.tendsto_sum_nat

/-- The radial density of the square of one Bessel mode. -/
def modeRadial (μ r s : ℝ) : ℝ := s * besselJ μ |s * r| ^ 2

/-- The radial square density is jointly measurable in the radius and frequency. -/
theorem measurable_modeRadial_uncurry {μ : ℝ} (hμ : 0 ≤ μ) :
    Measurable (Function.uncurry (modeRadial μ)) :=
  measurable_snd.mul (((measurable_besselJ_mul hμ).comp measurable_swap).pow_const 2)

/-- Ordinary Bessel functions vanish at zero at positive order. -/
theorem besselJ_zero {μ : ℝ} (hμ : 0 < μ) : besselJ μ 0 = 0 := by
  unfold besselJ besselTerm modifiedBesselTerm
  have hzero : ∀ k : ℕ, (-1 : ℝ) ^ k * (((0 : ℝ) / 2) ^ (μ + 2 * (k : ℝ)) /
      ((k.factorial : ℝ) * Real.Gamma (μ + k + 1))) = 0 := by
    intro k
    rw [show (0 : ℝ) / 2 = 0 by ring,
      Real.zero_rpow (by positivity : μ + 2 * (k : ℝ) ≠ 0)]
    norm_num
  simpa only [hzero] using (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0)

/-- The unsigned Bessel series dominates the alternating series in absolute value. -/
theorem abs_besselJ_le_modifiedBesselI {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 ≤ z) :
    |besselJ μ z| ≤ modifiedBesselI μ z := by
  have hterm (k : ℕ) : ‖besselTerm μ z k‖ = modifiedBesselTerm μ z k := by
    rw [Real.norm_eq_abs, besselTerm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (modifiedBesselTerm_nonneg (by linarith) hz k)]
  have hsum : Summable (fun k => ‖besselTerm μ z k‖) := by
    simpa only [hterm] using summable_modifiedBesselTerm hμ hz
  rw [← Real.norm_eq_abs, besselJ, modifiedBesselI]
  simpa only [hterm] using norm_tsum_le_tsum_norm hsum

/-- The modified Bessel series is bounded by its leading factor times an exponential. -/
theorem modifiedBesselI_le_exp {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 ≤ z) :
    modifiedBesselI μ z ≤
      ((z / 2) ^ μ / Real.Gamma (μ + 1)) * Real.exp (z ^ 2 / 4) := by
  let C : ℝ := (z / 2) ^ μ / Real.Gamma (μ + 1)
  have hexp : HasSum (fun k : ℕ => (z ^ 2 / 4) ^ k / (k.factorial : ℝ))
      (Real.exp (z ^ 2 / 4)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial _).hasSum
  calc
    modifiedBesselI μ z ≤ ∑' k : ℕ, C * ((z ^ 2 / 4) ^ k / (k.factorial : ℝ)) :=
      (summable_modifiedBesselTerm hμ hz).tsum_le_tsum
        (fun k => modifiedBesselTerm_le hμ hz k)
        ((Real.summable_pow_div_factorial _).mul_left C)
    _ = C * Real.exp (z ^ 2 / 4) := (hexp.mul_left C).tsum_eq

/-- The square density is integrable on every compact interval of radii. -/
theorem integrableOn_modeRadial {μ ρ R : ℝ} (hμ : 0 ≤ μ) (hρ : 0 < ρ) (hR : 0 ≤ R) :
    IntegrableOn (fun r => modeRadial μ r ρ) (Icc 0 R) := by
  have hmeas : AEStronglyMeasurable (fun r => modeRadial μ r ρ) (volume.restrict (Icc 0 R)) :=
    (measurable_modeRadial_uncurry hμ |>.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  let C : ℝ := ((|ρ| * R / 2) ^ μ / Real.Gamma (μ + 1)) * Real.exp ((|ρ| * R) ^ 2 / 4)
  have hconst : IntegrableOn (fun _ : ℝ => ρ * C ^ 2) (Icc 0 R) := integrableOn_const (by simp)
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hr0 : 0 ≤ r := hr.1
  have hrR : r ≤ R := hr.2
  have hz : |ρ * r| ≤ |ρ| * R := by
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_left hrR (abs_nonneg ρ)
  have hb : |besselJ μ (|ρ * r|)| ≤ C := by
    refine (abs_besselJ_le_modifiedBesselI hμ (abs_nonneg _)).trans ?_
    refine (modifiedBesselI_le_exp hμ (abs_nonneg _)).trans ?_
    dsimp [C]
    have hμpow : (|ρ * r| / 2) ^ μ ≤ (|ρ| * R / 2) ^ μ :=
      Real.rpow_le_rpow (by positivity) (by linarith) hμ
    have hexp : Real.exp ((|ρ * r|) ^ 2 / 4) ≤ Real.exp ((|ρ| * R) ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr
      have habs : 0 ≤ |ρ * r| := abs_nonneg _
      have habsR : 0 ≤ |ρ| * R := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hrR (abs_nonneg ρ)]
    have hlead := div_le_div_of_nonneg_right hμpow
      (Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1)).le
    exact mul_le_mul hlead hexp (Real.exp_pos _).le (by positivity)
  have hs : besselJ μ (|ρ * r|) ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [modeRadial, Real.norm_of_nonneg (mul_nonneg hρ.le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left hs hρ.le

/-- Weber's formula for the radial square density. -/
theorem weber_modeRadial {μ t r : ℝ} (hμ : 0 < μ) (ht : 0 < t) (hr : 0 < r) :
    IntegrableOn (fun s => Real.exp (-t * s ^ 2) * modeRadial μ r s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), Real.exp (-t * s ^ 2) * modeRadial μ r s =
        1 / (2 * t) * modifiedBesselIAmp μ (r ^ 2 / (2 * t)) := by
  have hW := weberIntegral (v := μ) (u := t) (r := r) (s := r) hμ ht hr hr
  obtain ⟨g, hg, hb⟩ := weber_bounded_radii_majorant (v := μ) (u := t) (b := r) hμ ht hr
  have hi : IntegrableOn (fun s => Real.exp (-t * s ^ 2) * modeRadial μ r s) (Ioi 0) := by
    refine hg.mono' ?_ ?_
    · exact ((Real.measurable_exp.comp (by fun_prop)).mul
        (measurable_modeRadial_uncurry hμ.le |>.comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), modeRadial,
        abs_mul, abs_of_pos hs0, abs_of_pos (mul_pos hs0 hr), abs_pow]
      simpa [abs_of_pos hs0, mul_comm, mul_left_comm, mul_assoc, pow_two] using
        hb r r s hr le_rfl hr le_rfl hs0
  have h3 : ∀ s ∈ Ioi (0 : ℝ), Real.exp (-t * s ^ 2) * besselJ μ (r * s) *
      besselJ μ (r * s) * s = Real.exp (-t * s ^ 2) * modeRadial μ r s := by
    intro s hs
    unfold modeRadial
    rw [abs_of_pos (mul_pos (mem_Ioi.mp hs) hr), mul_comm r s]
    ring
  refine ⟨hi, ?_⟩
  calc
    _ = ∫ s in Ioi (0 : ℝ), Real.exp (-t * s ^ 2) * besselJ μ (r * s) *
        besselJ μ (r * s) * s := setIntegral_congr_fun measurableSet_Ioi fun s hs => (h3 s hs).symm
    _ = _ := by
      rw [hW]
      have he : -(r ^ 2 + r ^ 2) / (4 * t) = -(r ^ 2 / (2 * t)) := by ring
      rw [he]
      unfold modifiedBesselIAmp
      ring_nf

/-- The Gaussian integral of the square density over both frequencies. -/
theorem gaussian_modeSquare {μ t r : ℝ} (hμ : 1 < μ) (ht : 0 < t) (hr : 0 < r) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-t * p.1 ^ 2) * modeRadial μ r p.1 *
        Real.exp (-t * p.2 ^ 2)) modeMeasure ∧
      ∫ p, Real.exp (-t * p.1 ^ 2) * modeRadial μ r p.1 * Real.exp (-t * p.2 ^ 2)
        ∂modeMeasure = Real.sqrt (Real.pi / t) / (2 * t) *
          modifiedBesselIAmp μ (r ^ 2 / (2 * t)) := by
  obtain ⟨h1, h2⟩ := weber_modeRadial (μ := μ) (by linarith) ht hr
  refine ⟨h1.mul_prod (integrable_exp_neg_mul_sq ht), ?_⟩
  rw [modeMeasure, integral_prod_mul (fun s => Real.exp (-t * s ^ 2) * modeRadial μ r s)
    (fun z : ℝ => Real.exp (-t * z ^ 2)), h2, integral_gaussian]
  ring

/-- An inverse cubic power as a superposition of exponentials. -/
theorem integral_sq_exp {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ => t ^ 2 / 2 * Real.exp (-t * y)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ 2 / 2 * Real.exp (-t * y) = 1 / y ^ 3 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 2) (b := y) one_pos (by norm_num) hy
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := y) (by norm_num)
    one_pos hy
  have h2 (t : ℝ) : t ^ (2 : ℝ) = t ^ 2 := by exact_mod_cast Real.rpow_natCast t 2
  have h1 (t : ℝ) : t ^ 2 / 2 * Real.exp (-t * y) =
      1 / 2 * (t ^ (2 : ℝ) * Real.exp (-y * t ^ (1 : ℝ))) := by
    rw [h2, Real.rpow_one, neg_mul, neg_mul, mul_comm t y]
    ring
  simp only [h1]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, h, show ((2 : ℝ) + 1) / 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial, show -((2 : ℝ) + 1) / 1 = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hy.le, Real.rpow_natCast]
  norm_num [Nat.factorial]
  rw [mul_comm, mul_assoc]
  norm_num

/-- The local radial mass at one spectral frequency. -/
def localRadial (μ R s : ℝ) : ℝ := ∫ r in Icc 0 R, modeRadial μ r s

/-- The local radial mass is measurable in the frequency. -/
theorem measurable_localRadial {μ R : ℝ} (hμ : 0 ≤ μ) :
    Measurable (localRadial μ R) := by
  unfold localRadial
  apply StronglyMeasurable.measurable
  exact StronglyMeasurable.integral_prod_left (μ := volume.restrict (Icc 0 R))
    (f := fun r s => modeRadial μ r s) (measurable_modeRadial_uncurry hμ).stronglyMeasurable

/-- The separated heat density for one spectral frequency and one spatial radius. -/
def heatDensity (μ : ℝ) (p : ℝ × ℝ) (t r : ℝ) : ℝ :=
  modeRadial μ r p.1 * (t ^ 2 / 2 * Real.exp (-t * (1 + p.1 ^ 2 + p.2 ^ 2)))

/-- The separated heat density is nonnegative at positive radial frequency and time. -/
theorem heatDensity_nonneg {μ : ℝ} {p : ℝ × ℝ} {t r : ℝ} (hp : 0 < p.1) (ht : 0 < t) :
    0 ≤ heatDensity μ p t r := by
  unfold heatDensity modeRadial
  positivity

/-- The separated heat density factors into the damped Gaussian square density. -/
theorem heatDensity_factor (μ : ℝ) (p : ℝ × ℝ) (t r : ℝ) :
    heatDensity μ p t r = t ^ 2 / 2 * Real.exp (-t) *
      (Real.exp (-t * p.1 ^ 2) * modeRadial μ r p.1 * Real.exp (-t * p.2 ^ 2)) := by
  have h : Real.exp (-t * (1 + p.1 ^ 2 + p.2 ^ 2)) =
      Real.exp (-t) * Real.exp (-t * p.1 ^ 2) * Real.exp (-t * p.2 ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [heatDensity, h]
  ring

/-- The separated heat density is product-integrable on positive time and a compact
interval of radii. -/
theorem heatDensity_integrable {μ R : ℝ} {p : ℝ × ℝ} (hμ : 0 ≤ μ)
    (hp : 0 < p.1) (hR : 0 ≤ R) :
    Integrable (Function.uncurry (heatDensity μ p))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Icc 0 R))) := by
  have hT := (integral_sq_exp (y := 1 + p.1 ^ 2 + p.2 ^ 2) (by positivity)).1
  have hR' := integrableOn_modeRadial hμ hp hR
  refine (hT.mul_prod hR').congr (.of_forall fun q => ?_)
  simp only [Function.uncurry, heatDensity]
  ring

/-- Integrating the separated heat density gives the local radial mass times the cubic
resolvent weight. -/
theorem integral_heatDensity {μ R : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    ∫ t in Ioi (0 : ℝ), ∫ r in Icc 0 R, heatDensity μ p t r =
      localRadial μ R p.1 * ((1 + p.1 ^ 2 + p.2 ^ 2) ^ 3)⁻¹ := by
  have hy : 0 < 1 + p.1 ^ 2 + p.2 ^ 2 := by positivity
  calc
    _ = ∫ t in Ioi (0 : ℝ), (t ^ 2 / 2 * Real.exp (-t * (1 + p.1 ^ 2 + p.2 ^ 2))) *
        localRadial μ R p.1 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [heatDensity, localRadial, integral_mul_const]
      ring
    _ = localRadial μ R p.1 *
        ∫ t in Ioi (0 : ℝ), t ^ 2 / 2 * Real.exp (-t * (1 + p.1 ^ 2 + p.2 ^ 2)) := by
      rw [integral_mul_const]
      ring
    _ = _ := by rw [(integral_sq_exp hy).2]; ring

/-- The heat density is jointly measurable in frequency, time and spatial radius. -/
theorem measurable_heatDensity {μ : ℝ} (hμ : 0 ≤ μ) :
    Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => heatDensity μ q.1 q.2.1 q.2.2 := by
  unfold heatDensity modeRadial
  exact ((measurable_fst.comp measurable_fst).mul
    (((measurable_besselJ_mul hμ).comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))).pow_const 2)).mul (by fun_prop)

/-- The local radial mass against the cubic weight is the heat integral in `ENNReal`. -/
theorem lintegral_localRadial_heat {μ R : ℝ} {p : ℝ × ℝ} (hμ : 0 ≤ μ)
    (hp : 0 < p.1) (hR : 0 ≤ R) :
    ENNReal.ofReal (localRadial μ R p.1 * ((1 + p.1 ^ 2 + p.2 ^ 2) ^ 3)⁻¹) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ r in Icc 0 R, ENNReal.ofReal (heatDensity μ p t r) := by
  have hi := heatDensity_integrable hμ hp hR
  have hi' : Integrable (fun z : ℝ × ℝ => heatDensity μ p z.1 z.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Icc 0 R))) := hi
  have hm : Measurable (Function.uncurry (heatDensity μ p)) :=
    (measurable_heatDensity hμ).comp (measurable_const.prodMk measurable_id)
  have hm' : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (heatDensity μ p z.1 z.2)) :=
    hm.ennreal_ofReal
  rw [← integral_heatDensity hp, integral_integral hi,
    ofReal_integral_eq_lintegral_ofReal hi',
    lintegral_prod (fun z : ℝ × ℝ => ENNReal.ofReal (heatDensity μ p z.1 z.2))
      hm'.aemeasurable]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioi)] with q ht
  exact heatDensity_nonneg hp ht

/-- The local radial trace of one angular order is bounded by the inverse `4 / 3`
power of the order. -/
theorem lintegral_localRadial_le {μ R : ℝ} (hμ : 1 < μ) (hR : 0 ≤ R) :
    ∫⁻ p, ENNReal.ofReal (localRadial μ R p.1 * ((1 + p.1 ^ 2 + p.2 ^ 2) ^ 3)⁻¹)
        ∂modeMeasure ≤
      ENNReal.ofReal (R * (∫ t in Ioi (0 : ℝ),
        traceTimeMajorant ((max 1 (R ^ 2 / 2)) ^ (4 / 3 : ℝ)) t) / μ ^ (4 / 3 : ℝ)) := by
  let A := max 1 (R ^ 2 / 2)
  let M : ℝ → ℝ := traceTimeMajorant (A ^ (4 / 3 : ℝ))
  have hA : 1 ≤ A := le_max_left _ _
  have hrA (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ R) : r ^ 2 / 2 ≤ A := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr0 hr 2) (by norm_num)).trans ?_
    exact le_max_right _ _
  have hM0 (t : ℝ) (ht : 0 < t) : 0 ≤ M t :=
    traceTimeMajorant_nonneg (Real.rpow_nonneg (by positivity) _) ht
  have hpos : ∀ᵐ p : ℝ × ℝ ∂modeMeasure, 0 < p.1 := by
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hm : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal (heatDensity μ q.1 q.2.1 q.2.2) :=
    (measurable_heatDensity (by linarith : 0 ≤ μ)).ennreal_ofReal
  have h1 : ∀ᵐ p : ℝ × ℝ ∂modeMeasure,
      ENNReal.ofReal (localRadial μ R p.1 * ((1 + p.1 ^ 2 + p.2 ^ 2) ^ 3)⁻¹) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ r in Icc 0 R, ENNReal.ofReal (heatDensity μ p t r) := by
    filter_upwards [hpos] with p hp
    exact lintegral_localRadial_heat (by linarith : 0 ≤ μ) hp hR
  calc
    _ = ∫⁻ p, ∫⁻ q : (ℝ × ℝ), ENNReal.ofReal (heatDensity μ p q.1 q.2)
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Icc 0 R))) ∂modeMeasure := by
      rw [lintegral_congr_ae h1]
      apply lintegral_congr
      intro p
      exact (lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
    _ = ∫⁻ q : (ℝ × ℝ), ∫⁻ p, ENNReal.ofReal (heatDensity μ p q.1 q.2) ∂modeMeasure
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Icc 0 R))) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ r in Icc 0 R, ∫⁻ p,
        ENNReal.ofReal (heatDensity μ p t r) ∂modeMeasure :=
      lintegral_prod _ hm.lintegral_prod_left'.aemeasurable
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (R * M t / μ ^ (4 / 3 : ℝ)) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := ht
      calc
        _ ≤ ∫⁻ r in Icc 0 R, ENNReal.ofReal (M t / μ ^ (4 / 3 : ℝ)) := by
          apply setLIntegral_mono' measurableSet_Icc
          intro r hr
          by_cases hr0 : r = 0
          · subst r
            simp [heatDensity, modeRadial, besselJ_zero (by linarith : 0 < μ)]
          have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
          obtain ⟨hgi, hgval⟩ := gaussian_modeSquare hμ ht0 hrpos
          simp_rw [heatDensity_factor]
          rw [← ofReal_integral_eq_lintegral_ofReal (hgi.const_mul _), integral_const_mul]
          · refine ENNReal.ofReal_le_ofReal ?_
            calc
              _ = Real.exp (-t) * (t ^ 2 / 2 * (Real.sqrt (Real.pi / t) / (2 * t) *
                  modifiedBesselIAmp μ (r ^ 2 / (2 * t)))) := by rw [hgval]; ring
              _ ≤ M t / μ ^ (4 / 3 : ℝ) := by
                simpa only [M] using heatTime_gaussian_le hμ hrpos ht0 hA (hrA r hr.1 hr.2)
          · filter_upwards [hpos] with p hp
            unfold modeRadial
            positivity
        _ = ENNReal.ofReal (R * M t / μ ^ (4 / 3 : ℝ)) := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero]
          rw [← ENNReal.ofReal_mul (div_nonneg (hM0 t ht0) (Real.rpow_nonneg (by positivity) _))]
          congr 1
          ring
    _ = _ := by
      have hMi : IntegrableOn (fun t => R * M t / μ ^ (4 / 3 : ℝ)) (Ioi 0) := by
        have hi := (integrableOn_traceTimeMajorant (A ^ (4 / 3 : ℝ))).const_mul
          (R / μ ^ (4 / 3 : ℝ))
        exact IntegrableOn.congr_fun hi (fun t ht => by simp only [M]; ring) measurableSet_Ioi
      rw [← ofReal_integral_eq_lintegral_ofReal hMi]
      · apply congrArg ENNReal.ofReal
        rw [integral_div, integral_const_mul]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact div_nonneg (mul_nonneg hR (hM0 t ht)) (Real.rpow_nonneg (by positivity) _)

end HearingTetrahedra.Wave.WedgeKernel
