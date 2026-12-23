import HearingTetrahedra.HeatTrace.GaussianKernel
import HearingTetrahedra.Dirichlet.FriedrichsEnergy
import Mathlib.Analysis.Convolution

/-!
# Averaging operators on square-integrable functions

A probability density `k` on Euclidean three-space acts on square-integrable functions by
`(A f) x = ∫ k (x - y) f y dy`. For a bounded continuous even density this is a self-adjoint
contraction. For the Gaussian heat kernel the operator at time `2 s` is the square of the operator
at time `s`.
-/

noncomputable section
namespace HearingTetrahedra.HeatTrace

open TetraGram hiding volume
open MeasureTheory Dirichlet
open scoped ENNReal

/-- A bounded continuous even probability density on Euclidean three-space. -/
structure IsAveragingDensity (k : Point → ℝ) : Prop where
  /-- The density is continuous. -/
  continuous : Continuous k
  /-- The density is nonnegative. -/
  nonneg : ∀ x, 0 ≤ k x
  /-- The density has integral one. -/
  integral_eq_one : ∫ x, k x = 1
  /-- The density is bounded. -/
  bounded : ∃ C, ∀ x, k x ≤ C
  /-- The density is even. -/
  even : ∀ x, k (-x) = k x

/-- The Gaussian heat kernel is an averaging density. -/
theorem isAveragingDensity_gaussian {s : ℝ} (hs : 0 < s) : IsAveragingDensity (gaussian s) :=
  ⟨continuous_gaussian s, fun x => (gaussian_pos hs x).le, integral_gaussian_eq_one hs,
    ⟨_, gaussian_le hs⟩, gaussian_neg s⟩

namespace IsAveragingDensity

variable {k : Point → ℝ}

/-- An averaging density is integrable. -/
theorem integrable (hk : IsAveragingDensity k) : Integrable k := by
  apply Integrable.of_integral_ne_zero
  rw [hk.integral_eq_one]
  exact one_ne_zero

/-- The lower integral of an averaging density, translated in the first variable, is one. -/
theorem lintegral_sub_right (hk : IsAveragingDensity k) (y : Point) :
    ∫⁻ x, ENNReal.ofReal (k (x - y)) = 1 := by
  rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (k x)) y,
    ← ofReal_integral_eq_lintegral_ofReal hk.integrable (Filter.Eventually.of_forall hk.nonneg),
    hk.integral_eq_one, ENNReal.ofReal_one]

/-- An averaging density is symmetric in its two space variables. -/
theorem sub_comm (hk : IsAveragingDensity k) (x y : Point) : k (x - y) = k (y - x) := by
  rw [← hk.even, neg_sub]

/-- An averaging density, translated in the first variable, is measurable. -/
theorem measurable_sub_right (hk : IsAveragingDensity k) (y : Point) :
    Measurable fun x : Point => ENNReal.ofReal (k (x - y)) := by
  have h : Continuous fun x : Point => k (x - y) :=
    hk.continuous.comp (continuous_id.sub continuous_const)
  exact ENNReal.measurable_ofReal.comp h.measurable

/-- An averaging density is square-integrable. -/
theorem memLp_two (hk : IsAveragingDensity k) : MemLp k 2 := by
  obtain ⟨C, hC⟩ := hk.bounded
  rw [memLp_two_iff_integrable_sq hk.continuous.aestronglyMeasurable]
  apply (hk.integrable.const_mul C).mono' (hk.continuous.pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hC x) (hk.nonneg x)

end IsAveragingDensity

/-- The average `∫ k (x - y) f y dy` of a function against a density. -/
def average (k : Point → ℝ) (f : Point → ℂ) (x : Point) : ℂ := ∫ y, (k (x - y) : ℂ) * f y

variable {k : Point → ℝ}

/-- The averages of functions that agree almost everywhere are equal. -/
theorem average_congr_ae {f g : Point → ℂ} (h : f =ᵐ[volume] g) : average k f = average k g := by
  funext x
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

/-- The integrand of an average of a square-integrable function is integrable at every point. -/
theorem integrable_average (hk : IsAveragingDensity k) {f : Point → ℂ} (hf : MemLp f 2)
    (x : Point) : Integrable fun y => (k (x - y) : ℂ) * f y := by
  have h1 : MemLp (fun y => (k (x - y) : ℂ)) 2 :=
    (hk.memLp_two.comp_measurePreserving
      (Measure.measurePreserving_sub_left (volume : Measure Point) x)).ofReal
  exact h1.integrable_mul hf

/-- The integrand of an average is measurable in both variables. -/
theorem aestronglyMeasurable_average_integrand (hk : IsAveragingDensity k) {f : Point → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun p : Point × Point => (k (p.1 - p.2) : ℂ) * f p.2)
      (volume.prod volume) :=
  (Complex.continuous_ofReal.comp (hk.continuous.comp
    (continuous_fst.sub continuous_snd))).aestronglyMeasurable.mul hf.comp_snd

/-- Jensen's inequality for the squared modulus of an average. -/
theorem enorm_average_sq_le (hk : IsAveragingDensity k) {f : Point → ℂ}
    (hf : AEStronglyMeasurable f volume) (x : Point) :
    ‖average k f x‖ₑ ^ 2 ≤ ∫⁻ y, ENNReal.ofReal (k (x - y)) * ‖f y‖ₑ ^ 2 := by
  have hd : Measurable fun y : Point => ENNReal.ofReal (k (x - y)) := by
    simp only [hk.sub_comm x]
    exact hk.measurable_sub_right x
  let ν : Measure Point := volume.withDensity fun y => ENNReal.ofReal (k (x - y))
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp only [hk.sub_comm x]
    exact hk.lintegral_sub_right x⟩
  have hfν : AEStronglyMeasurable f ν := hf.mono_ac (withDensity_absolutelyContinuous _ _)
  have h1 := eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (p := 1) (q := 2) one_le_two hfν
  have h2 : ‖average k f x‖ₑ ≤ eLpNorm f 1 ν := by
    rw [eLpNorm_one_eq_lintegral_enorm,
      lintegral_withDensity_eq_lintegral_mul₀ hd.aemeasurable hf.enorm]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_mul, Pi.mul_apply, ← ofReal_norm (k (x - y) : ℂ), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hk.nonneg _)]
  have h3 : eLpNorm f 2 ν ^ 2 = ∫⁻ y, ENNReal.ofReal (k (x - y)) * ‖f y‖ₑ ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := ν) (f := f) (p := 2) two_ne_zero
    norm_num at h
    rw [h, lintegral_withDensity_eq_lintegral_mul₀ hd.aemeasurable (hf.enorm.pow_const 2)]
    rfl
  rw [← h3]
  gcongr
  exact h2.trans h1

/-- The average of a measurable function is measurable. -/
theorem aestronglyMeasurable_average (hk : IsAveragingDensity k) {f : Point → ℂ}
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (average k f) volume :=
  (aestronglyMeasurable_average_integrand hk hf).integral_prod_right'

/-- Averaging does not increase the lower integral of the squared modulus. -/
theorem lintegral_enorm_average_sq_le (hk : IsAveragingDensity k) {f : Point → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, ‖average k f x‖ₑ ^ 2 ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  have hm : AEMeasurable (Function.uncurry fun x y : Point =>
      ENNReal.ofReal (k (x - y)) * ‖f y‖ₑ ^ 2) (volume.prod volume) :=
    (ENNReal.measurable_ofReal.comp (hk.continuous.comp
      (continuous_fst.sub continuous_snd)).measurable).aemeasurable.mul
      (hf.comp_snd.enorm.pow_const 2)
  calc _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (k (x - y)) * ‖f y‖ₑ ^ 2 :=
        lintegral_mono fun x => enorm_average_sq_le hk hf x
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (k (x - y)) * ‖f y‖ₑ ^ 2 := lintegral_lintegral_swap hm
    _ = _ := by
      refine lintegral_congr fun y => ?_
      rw [lintegral_mul_const _ (hk.measurable_sub_right y), hk.lintegral_sub_right, one_mul]

/-- Averaging does not increase the square-integral norm. -/
theorem eLpNorm_average_le (hk : IsAveragingDensity k) {f : Point → ℂ}
    (hf : AEStronglyMeasurable f volume) : eLpNorm (average k f) 2 ≤ eLpNorm f 2 := by
  have h (g : Point → ℂ) : eLpNorm g 2 volume ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure Point)) (f := g) (p := 2)
      two_ne_zero
    norm_num at h
    exact h
  have h1 := lintegral_enorm_average_sq_le hk hf
  rw [← h, ← h] at h1
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp h1

/-- The average of a square-integrable function is square-integrable. -/
theorem memLp_average (hk : IsAveragingDensity k) {f : Point → ℂ} (hf : MemLp f 2) :
    MemLp (average k f) 2 :=
  ⟨aestronglyMeasurable_average hk hf.1, (eLpNorm_average_le hk hf.1).trans_lt hf.2⟩

/-- Averaging against a density as a contraction of ambient L². -/
def averaging (k : Point → ℝ) (hk : IsAveragingDensity k) : Ambient ℂ →L[ℂ] Ambient ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_average hk (Lp.memLp f)).toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards with x
        rw [Pi.add_apply, average_congr_ae (Lp.coeFn_add f g)]
        simp only [average, Pi.add_apply, mul_add]
        exact integral_add (integrable_average hk (Lp.memLp f) x)
          (integrable_average hk (Lp.memLp g) x)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards with x
        rw [Pi.smul_apply, average_congr_ae (Lp.coeFn_smul c f)]
        simp only [average, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
        exact integral_const_mul _ _ } 1 (fun f => by
    rw [one_mul]
    change ‖(memLp_average hk (Lp.memLp f)).toLp‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_average_le hk (Lp.aestronglyMeasurable f)))

/-- An averaging operator is represented by the averaging integral. -/
theorem averaging_coeFn (hk : IsAveragingDensity k) (f : Ambient ℂ) :
    (averaging k hk f : Point → ℂ) =ᵐ[volume] average k f :=
  MemLp.coeFn_toLp (memLp_average hk (Lp.memLp f))

/-- An averaging operator is a contraction. -/
theorem norm_averaging_le (hk : IsAveragingDensity k) : ‖averaging k hk‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The weighted squared modulus is integrable in both variables. -/
theorem integrable_mul_norm_sq (hk : IsAveragingDensity k) {f : Point → ℂ} (hf : MemLp f 2) :
    Integrable (fun p : Point × Point => ‖f p.2‖ ^ 2 * k (p.1 - p.2)) (volume.prod volume) :=
  Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    ((memLp_two_iff_integrable_sq_norm hf.1).mp hf) hk.integrable

/-- An averaging operator is symmetric. -/
theorem averaging_inner_left (hk : IsAveragingDensity k) (f g : Ambient ℂ) :
    inner ℂ (averaging k hk f) g = inner ℂ f (averaging k hk g) := by
  let Φ : Point → Point → ℂ := fun x y => (k (x - y) : ℂ) * (starRingEnd ℂ (f y) * g x)
  have hΦ : Integrable (Function.uncurry Φ) (volume.prod volume) := by
    have h1 := integrable_mul_norm_sq hk (Lp.memLp f)
    have h2 := (integrable_mul_norm_sq hk (Lp.memLp g)).swap
    apply (h1.add h2).mono'
    · exact (Complex.continuous_ofReal.comp (hk.continuous.comp
        (continuous_fst.sub continuous_snd))).aestronglyMeasurable.mul
        ((Complex.continuous_conj.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable f).comp_snd).mul (Lp.aestronglyMeasurable g).comp_fst)
    · filter_upwards with p
      simp only [Function.uncurry, Φ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hk.nonneg _), RCLike.norm_conj, Pi.add_apply, Function.comp_apply,
        Prod.fst_swap, Prod.snd_swap]
      rw [hk.sub_comm p.2 p.1]
      nlinarith [hk.nonneg (p.1 - p.2), mul_nonneg (hk.nonneg (p.1 - p.2))
        (add_nonneg (sq_nonneg (‖f p.2‖ - ‖g p.1‖)) (mul_nonneg (norm_nonneg (f p.2))
          (norm_nonneg (g p.1)))),
        mul_nonneg (hk.nonneg (p.1 - p.2)) (mul_nonneg (norm_nonneg (f p.2)) (norm_nonneg (g p.1)))]
  have hL : inner ℂ (averaging k hk f) g = ∫ x, ∫ y, Φ x y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [averaging_coeFn hk f] with x hx
    rw [hx, RCLike.inner_apply', average, ← integral_conj, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Φ, map_mul, Complex.conj_ofReal]
    ring
  have hR : inner ℂ f (averaging k hk g) = ∫ y, ∫ x, Φ x y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [averaging_coeFn hk g] with y hy
    rw [hy, RCLike.inner_apply', average, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Φ, hk.sub_comm x y]
    ring
  rw [hL, hR]
  exact integral_integral_swap hΦ

/-- Averaging twice at Gaussian time `s` is averaging once at time `2 s`. -/
theorem average_gaussian_average {s : ℝ} (hs : 0 < s) {f : Point → ℂ} (hf : MemLp f 2) :
    average (gaussian s) (average (gaussian s) f) = average (gaussian (2 * s)) f := by
  have hk := isAveragingDensity_gaussian hs
  funext x
  let Φ : Point → Point → ℂ := fun z y =>
    ((gaussian s (x - z) * gaussian s (z - y) : ℝ) : ℂ) * f y
  have h1 : Integrable (fun p : Point × Point => gaussian s (x - p.1) * gaussian s (p.1 - p.2))
      (volume.prod volume) := by
    have h := (Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
      (hk.integrable.comp_sub_left x) hk.integrable (μ := (volume : Measure Point))).swap
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.mul_apply', Prod.fst_swap, Prod.snd_swap]
    rw [gaussian_sub_comm s p.2 p.1]
  have h2 := (integrable_mul_norm_sq hk hf).const_mul ((4 * Real.pi * s) ^ (-(3 / 2) : ℝ))
  have hΦ : Integrable (Function.uncurry Φ) (volume.prod volume) := by
    apply (h1.add h2).mono'
    · refine (Complex.continuous_ofReal.comp ?_).aestronglyMeasurable.mul hf.1.comp_snd
      exact ((continuous_gaussian s).comp (continuous_const.sub continuous_fst)).mul
        ((continuous_gaussian s).comp (continuous_fst.sub continuous_snd))
    · filter_upwards with p
      have ha := (gaussian_pos hs (x - p.1)).le
      have hb := (gaussian_pos hs (p.1 - p.2)).le
      have hc := gaussian_le hs (x - p.1)
      simp only [Function.uncurry, Φ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Pi.add_apply, abs_of_nonneg ha, abs_of_nonneg hb]
      have hf1 : ‖f p.2‖ ≤ 1 + ‖f p.2‖ ^ 2 := by nlinarith [sq_nonneg (‖f p.2‖ - 1)]
      calc _ ≤ gaussian s (x - p.1) * gaussian s (p.1 - p.2) * (1 + ‖f p.2‖ ^ 2) := by gcongr
        _ = gaussian s (x - p.1) * gaussian s (p.1 - p.2) +
            gaussian s (x - p.1) * (‖f p.2‖ ^ 2 * gaussian s (p.1 - p.2)) := by ring
        _ ≤ _ := by gcongr
  have hswap := integral_integral_swap hΦ
  calc _ = ∫ z, ∫ y, Φ z y := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        change _ * average (gaussian s) f z = _
        rw [average, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [Φ, Complex.ofReal_mul]
        ring
    _ = ∫ y, ∫ z, Φ z y := hswap
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [Φ]
        rw [integral_mul_const, integral_complex_ofReal, integral_gaussian_mul_gaussian hs]

/-- Convolution with the Gaussian heat kernel at time `s` on ambient L². -/
def freeHeat (s : ℝ) (hs : 0 < s) : Ambient ℂ →L[ℂ] Ambient ℂ :=
  averaging (gaussian s) (isAveragingDensity_gaussian hs)

/-- The free heat operator at time `2 s` is the square of the operator at time `s`. -/
theorem freeHeat_freeHeat {s : ℝ} (hs : 0 < s) (h2 : 0 < 2 * s) (f : Ambient ℂ) :
    freeHeat s hs (freeHeat s hs f) = freeHeat (2 * s) h2 f := by
  apply Lp.ext
  filter_upwards [averaging_coeFn (isAveragingDensity_gaussian hs) (freeHeat s hs f),
    averaging_coeFn (isAveragingDensity_gaussian h2) f] with x h1 h2
  have hc : (freeHeat s hs f : Point → ℂ) =ᵐ[volume] average (gaussian s) f :=
    averaging_coeFn (isAveragingDensity_gaussian hs) f
  change averaging _ _ _ x = averaging _ _ _ x
  rw [h1, h2, average_congr_ae hc, average_gaussian_average hs (Lp.memLp f)]

end HearingTetrahedra.HeatTrace
