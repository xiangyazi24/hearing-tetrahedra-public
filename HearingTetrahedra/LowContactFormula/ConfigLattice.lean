import Mathlib.MeasureTheory.Constructions.Polish.Basic
import HearingTetrahedra.LowContactFormula.ConfigGaussian
import HearingTetrahedra.LowContactFormula.LatticeLaw
import HearingTetrahedra.LowContactFormula.HolomorphicTaylor

/-!
# Full lattice sums for one configuration

For one configuration of short distances the sum over all positions of the long
gaps is the mean of a Gaussian of the transverse displacement, up to a relative
error which is exponentially small in the length.  The mean is a holomorphic
function of the inverse length.
-/

noncomputable section

open MeasureTheory Module
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I] {r : ℕ}

/-- The records of a configuration as a real weight. -/
def recordWeight (K : ℕ) (a : I → V) (S : I → ℕ) (θ : V) (ω : BridgeSpace V) : ℝ :=
  (shortRecord K a S θ ω).toReal

/-- The squared transverse displacement of a configuration. -/
def transverseSq (e : Fin r → V) (P : ℕ) (q : V) (ω : BridgeSpace V) : ℝ :=
  ‖transverse e (q - halfTotal P ω)‖ ^ 2

/-- The series of a configuration in the inverse length. -/
def configSeries (e : Fin r → V) (K P : ℕ) (a : I → V) (S : I → ℕ) (θ q : V) : ℂ → ℂ :=
  meanSeries (bridgeProb V) r P (transverseSq e P q) (recordWeight K a S θ)

theorem recordWeight_nonneg (K : ℕ) (a : I → V) (S : I → ℕ) (θ : V) (ω : BridgeSpace V) :
    0 ≤ recordWeight K a S θ ω := ENNReal.toReal_nonneg

theorem measurable_recordWeight (K : ℕ) (a : I → V) (S : I → ℕ) (θ : V) :
    Measurable (recordWeight K a S θ) := (measurable_shortRecord K a S θ).ennreal_toReal

theorem measurable_transverseSq (e : Fin r → V) (P : ℕ) (q : V) :
    Measurable (transverseSq e P q) := by
  borelize V
  unfold transverseSq
  simp only [norm_sq_transverse]
  exact Finset.measurable_fun_sum _ fun c _ =>
    (((continuous_const.inner continuous_id).measurable.comp
      (measurable_const.sub (measurable_halfTotal P))).pow_const 2)

/-- The mean of a Gaussian of the transverse displacement, for a real argument. -/
theorem configSeries_re (e : Fin r → V) (K : ℕ) {P N : ℕ} (hPN : P * mesh N ^ 2 ≤ 1 / 2)
    (a : I → V) (S : I → ℕ) (θ q : V) :
    configSeries e K P a S θ q ((mesh N ^ 2 : ℝ) : ℂ) =
      ((normFactor P N ^ r * ∫ ω, Real.exp (-(normFactor P N ^ 2 * mesh N ^ 2 *
        transverseSq e P q ω)) * recordWeight K a S θ ω ∂bridgeProb V : ℝ) : ℂ) := by
  have h1 : 0 < 1 - P * mesh N ^ 2 := by linarith
  have hs := normFactor_sq hPN
  have h2 : (1 : ℂ) - (P : ℝ) * ((mesh N ^ 2 : ℝ) : ℂ) = ((1 - P * mesh N ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [configSeries, meanSeries, h2, Complex.ofReal_mul]
  congr 1
  · rw [← Complex.ofReal_cpow h1.le]
    congr 1
    rw [normFactor]
    generalize 1 - P * mesh N ^ 2 = y at h1
    rw [Real.rpow_neg h1.le, Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul h1.le]
    congr 2
    ring
  · rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    have h3 : normFactor P N ^ 2 = 1 / (1 - P * mesh N ^ 2) := by
      rw [eq_div_iff h1.ne', hs]
    rw [h3]
    push_cast
    congr 2
    ring

/-- The weight is integrable. -/
theorem integrable_recordWeight (K : ℕ) {P : ℕ} (hP : 0 < P) (a : I → V) (S : I → ℕ) (θ : V) :
    Integrable (recordWeight K a S θ) (bridgeProb V) := by
  obtain ⟨C, -, h⟩ := exists_weightData a θ
  obtain ⟨-, W, -, hw⟩ := h K P S hP
  have h1 := W.integrable
  rw [hw] at h1
  refine h1.mono' (measurable_recordWeight K a S θ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (recordWeight_nonneg K a S θ ω)]
  refine le_mul_of_one_le_right ENNReal.toReal_nonneg (Real.one_le_exp ?_)
  exact Finset.sum_nonneg fun c _ => by positivity

/-- **The lattice sum of one configuration.** -/
theorem tsum_configValue {J : Type*} [Countable J] {p : J → V} {e : Fin r → V} {d : ℕ}
    {κ C c b₀ : ℝ} (hL : LatticeLaw p e d κ C c b₀) (hd : finrank ℝ V = d + r) {K P N : ℕ}
    (hP : 0 < P) (hN : 0 < N) (hPN : P * mesh N ^ 2 ≤ 1 / 2) (hb : 2 * mesh N ^ 2 ≤ b₀) (a : I → V)
    (S : I → ℕ) (θ q : V) :
    Summable (fun j => configValue K a S θ P N (mesh N • (p j + q))) ∧
      |∑' j, configValue K a S θ P N (mesh N • (p j + q)) - κ * (mesh N)⁻¹ ^ d *
        (configSeries e K P a S θ q ((mesh N ^ 2 : ℝ) : ℂ)).re| ≤
          κ * (mesh N)⁻¹ ^ d * (configSeries e K P a S θ q ((mesh N ^ 2 : ℝ) : ℂ)).re *
            (C * Real.exp (-(c / (2 * mesh N ^ 2)))) := by
  obtain ⟨C₀, -, hW⟩ := exists_weightData a θ
  have hfin := (hW K P S hP).1
  set x := mesh N with hx
  have hx0 : 0 < x := inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN))
  set φ := normFactor P N with hφ
  have h1 : 0 < 1 - P * x ^ 2 := by linarith
  have hφ0 : 0 < φ := inv_pos.mpr (Real.sqrt_pos.mpr h1)
  have hs : φ ^ 2 * (1 - P * x ^ 2) = 1 := normFactor_sq hPN
  have hφ2 : φ ^ 2 ≤ 2 := by nlinarith [sq_nonneg φ]
  set b := φ ^ 2 * x ^ 2 with hbdef
  have hb0 : 0 < b := by positivity
  have hb2 : b ≤ 2 * x ^ 2 := mul_le_mul_of_nonneg_right hφ2 (sq_nonneg x)
  have hroot : (√b)⁻¹ = φ⁻¹ * x⁻¹ := by
    rw [hbdef, ← mul_pow, Real.sqrt_sq (by positivity), mul_inv]
  let w := recordWeight K a S θ
  let v : BridgeSpace V → V := fun ω => q - halfTotal P ω
  have hw0 : ∀ ω, 0 ≤ w ω := recordWeight_nonneg K a S θ
  have hw : Integrable w (bridgeProb V) := integrable_recordWeight K hP a S θ
  let F : J → BridgeSpace V → ℝ := fun j ω => Real.exp (-(b * ‖p j + v ω‖ ^ 2)) * w ω
  let T : BridgeSpace V → ℝ := fun ω => Real.exp (-(b * transverseSq e P q ω)) * w ω
  let L : ℝ := κ * (√b)⁻¹ ^ d
  let ε : ℝ := C * Real.exp (-(c / b))
  have hκ := hL.density_pos
  have hC := hL.const_nonneg
  have hL0 : 0 < L := by positivity
  have hε0 : 0 ≤ ε := mul_nonneg hC (Real.exp_pos _).le
  have hval (j : J) : configValue K a S θ P N (x • (p j + q)) =
      φ ^ finrank ℝ V * ∫ ω, F j ω ∂bridgeProb V := by
    rw [configValue_gaussian a S θ hPN hfin]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [F, v, w, recordWeight]
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc, add_sub_assoc]
  borelize V
  have hFm (j : J) : Measurable fun ω => Real.exp (-(b * ‖p j + v ω‖ ^ 2)) := by
    have := measurable_halfTotal (V := V) P
    simp only [v]
    fun_prop
  have hFi (j : J) : Integrable (F j) (bridgeProb V) :=
    hw.bdd_mul (c := 1) (hFm j).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
      positivity)
  have hTi : Integrable T (bridgeProb V) :=
    hw.bdd_mul (c := 1) (((measurable_transverseSq e P q).const_mul b).neg.exp).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg hb0.le (sq_nonneg _))
  have hT0 (ω) : 0 ≤ T ω := mul_nonneg (Real.exp_pos _).le (hw0 ω)
  have hlaw (ω : BridgeSpace V) : Summable (fun j => F j ω) ∧
      |∑' j, F j ω - L * T ω| ≤ L * T ω * ε := by
    have h2 := hL.law b hb0 (hb2.trans hb) (v ω)
    refine ⟨(hL.summable b hb0 (v ω)).mul_right _, ?_⟩
    simp only [F]
    rw [tsum_mul_right, show L * T ω = κ * (√b)⁻¹ ^ d *
      Real.exp (-(b * ‖transverse e (v ω)‖ ^ 2)) * w ω by simp only [L, T, transverseSq, v]; ring,
      ← sub_mul, abs_mul, abs_of_nonneg (hw0 ω)]
    refine (mul_le_mul_of_nonneg_right h2 (hw0 ω)).trans (le_of_eq ?_)
    simp only [ε]
    ring
  have hF0 (j ω) : 0 ≤ F j ω := mul_nonneg (Real.exp_pos _).le (hw0 ω)
  have hsum : Summable fun j => ∫ ω, F j ω ∂bridgeProb V := by
    refine summable_of_sum_le (c := ∫ ω, L * T ω * (1 + ε) ∂bridgeProb V)
      (fun j => integral_nonneg (hF0 j)) fun s => ?_
    rw [← integral_finsetSum _ fun j _ => hFi j]
    refine integral_mono (integrable_finsetSum _ fun j _ => hFi j)
      ((hTi.const_mul L).mul_const _) fun ω => ?_
    have h3 := (hlaw ω).1.sum_le_tsum s fun j _ => hF0 j ω
    have h4 := (abs_le.mp (hlaw ω).2).2
    linarith
  have htsum : ∑' j, ∫ ω, F j ω ∂bridgeProb V = ∫ ω, ∑' j, F j ω ∂bridgeProb V :=
    integral_tsum_of_summable_integral_norm hFi (hsum.congr fun j =>
      integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        (Real.norm_of_nonneg (hF0 j ω)).symm))
  have hsumi : Integrable (fun ω => ∑' j, F j ω) (bridgeProb V) := by
    refine ((hTi.const_mul L).mul_const (1 + ε)).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · have h5 : (fun ω => ∑' j, F j ω) = fun ω => (∑' j, ENNReal.ofReal (F j ω)).toReal := by
        funext ω
        rw [ENNReal.tsum_toReal_eq fun j => ENNReal.ofReal_ne_top]
        exact tsum_congr fun j => (ENNReal.toReal_ofReal (hF0 j ω)).symm
      rw [h5]
      exact (Measurable.tsum fun j => ((hFm j).mul
        (measurable_recordWeight K a S θ)).ennreal_ofReal).ennreal_toReal.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (tsum_nonneg fun j => hF0 j ω)]
      have h4 := (abs_le.mp (hlaw ω).2).2
      linarith
  have hmain : |∑' j, ∫ ω, F j ω ∂bridgeProb V - L * ∫ ω, T ω ∂bridgeProb V| ≤
      L * (∫ ω, T ω ∂bridgeProb V) * ε := by
    rw [htsum, ← integral_const_mul, ← integral_sub hsumi (hTi.const_mul L), ← integral_mul_const]
    refine (abs_integral_le_integral_abs).trans (integral_mono
      ((hsumi.sub (hTi.const_mul L)).abs) ((hTi.const_mul L).mul_const ε) fun ω => (hlaw ω).2)
  have hre : (configSeries e K P a S θ q ((x ^ 2 : ℝ) : ℂ)).re = φ ^ r * ∫ ω, T ω ∂bridgeProb V :=
      by
    rw [configSeries_re e K hPN, Complex.ofReal_re]
  have hconst : φ ^ finrank ℝ V * L = κ * x⁻¹ ^ d * φ ^ r := by
    simp only [L]
    rw [hroot, hd, pow_add, mul_pow, inv_pow φ]
    field_simp
  have hT1 : 0 ≤ ∫ ω, T ω ∂bridgeProb V := integral_nonneg hT0
  simp only [hval, hre]
  refine ⟨hsum.mul_left _, ?_⟩
  rw [tsum_mul_left, show κ * x⁻¹ ^ d * (φ ^ r * ∫ ω, T ω ∂bridgeProb V) =
    φ ^ finrank ℝ V * (L * ∫ ω, T ω ∂bridgeProb V) by rw [← mul_assoc, ← mul_assoc, hconst],
    ← mul_sub, abs_mul, abs_of_pos (pow_pos hφ0 _)]
  refine (mul_le_mul_of_nonneg_left hmain (pow_pos hφ0 _).le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_left hL.rate_pos.le hb0 hb2))) hC) (by positivity)

end HearingTetrahedra.LowContactFormula
