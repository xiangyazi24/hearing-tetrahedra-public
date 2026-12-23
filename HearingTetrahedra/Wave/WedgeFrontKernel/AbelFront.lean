import HearingTetrahedra.Wave.WedgeFrontKernel.AngularMode
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The sum over the angular orders

The superpositions along the rays of the Schläfli integral are summed over the angular orders by
Abel's method. Where the circular part is not optical its Abel limit does not depend on the
azimuth and cancels in the signed difference. Only the hyperbolic part remains, with a rational
density in `cosh (ν u)`.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The denominator of the geometric sums. -/
def sumDenominator (q x : ℝ) : ℝ := 1 - 2 * q * Real.cos x + q ^ 2

/-- The cosine sum with ratio `q`. -/
def cosSum (q x : ℝ) : ℝ := (q * Real.cos x - q ^ 2) / sumDenominator q x

/-- The sine sum with ratio `q`. -/
def sinSum (q x : ℝ) : ℝ := q * Real.sin x / sumDenominator q x

/-- The denominator is bounded below away from the poles, uniformly in the ratio. -/
theorem sumDenominator_ge {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    (1 - Real.cos x) / 2 ≤ sumDenominator q x := by
  have h1 : 0 ≤ (1 + Real.cos x) / 2 * (1 - q) ^ 2 :=
    mul_nonneg (by linarith [Real.neg_one_le_cos x]) (sq_nonneg _)
  have h2 : 0 ≤ (1 - Real.cos x) / 2 * (2 * q + q ^ 2) :=
    mul_nonneg (by linarith [Real.cos_le_one x]) (by positivity)
  unfold sumDenominator
  nlinarith

/-- The denominator is positive for a ratio below one. -/
theorem sumDenominator_pos {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (x : ℝ) :
    0 < sumDenominator q x := by
  have h1 : 0 < (1 - q) ^ 2 := pow_pos (by linarith) 2
  have h2 : 0 ≤ q * (1 - Real.cos x) := mul_nonneg hq (by linarith [Real.cos_le_one x])
  unfold sumDenominator
  nlinarith

/-- The two trigonometric geometric sums. -/
theorem hasSum_trigonometric {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (x : ℝ) :
    HasSum (fun j : ℕ => q ^ (j + 1) * Real.cos (((j : ℝ) + 1) * x)) (cosSum q x) ∧
      HasSum (fun j : ℕ => q ^ (j + 1) * Real.sin (((j : ℝ) + 1) * x)) (sinSum q x) := by
  let w : ℂ := q * Complex.exp (x * Complex.I)
  have hw : ‖w‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hq]
    exact hq1
  have h1 : HasSum (fun j : ℕ => w ^ (j + 1)) (w * (1 - w)⁻¹) := by
    simpa only [pow_succ'] using (hasSum_geometric_of_norm_lt_one hw).mul_left w
  have h2 (j : ℕ) : w ^ (j + 1) = ((q ^ (j + 1) * Real.cos (((j : ℝ) + 1) * x) : ℝ) : ℂ) +
      ((q ^ (j + 1) * Real.sin (((j : ℝ) + 1) * x) : ℝ) : ℂ) * Complex.I := by
    have h3 : Complex.exp (x * Complex.I) ^ (j + 1) =
        Complex.exp ((((j : ℝ) + 1) * x : ℝ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [w]
    rw [mul_pow, h3, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hD := sumDenominator_pos hq hq1 x
  have h4 : w * (1 - w)⁻¹ = (cosSum q x : ℂ) + (sinSum q x : ℂ) * Complex.I := by
    have h5 : 1 - w ≠ 0 := by
      intro h
      have h6 : w = 1 := (sub_eq_zero.mp h).symm
      rw [h6, norm_one] at hw
      exact lt_irrefl _ hw
    rw [← div_eq_mul_inv, div_eq_iff h5]
    have h7 : (sumDenominator q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
    have h8 : (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq x
    have h9 : (sumDenominator q x : ℂ) = 1 - 2 * q * (Real.cos x : ℂ) + (q : ℂ) ^ 2 := by
      rw [sumDenominator]
      push_cast
      ring
    have h10 : (cosSum q x : ℂ) + (sinSum q x : ℂ) * Complex.I =
        ((q * (Real.cos x : ℂ) - (q : ℂ) ^ 2) + q * (Real.sin x : ℂ) * Complex.I) /
          (sumDenominator q x : ℂ) := by
      rw [cosSum, sinSum, Complex.ofReal_div, Complex.ofReal_div]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    rw [h10, div_mul_eq_mul_div, eq_div_iff h7]
    simp only [w]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h9]
    linear_combination ((q : ℂ) ^ 2 * (Real.sin x : ℂ) ^ 2) * Complex.I_sq - (q : ℂ) ^ 2 * h8
  rw [h4] at h1
  simp only [h2] at h1
  constructor
  · simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero] using
      Complex.hasSum_re h1
  · simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero] using
      Complex.hasSum_im h1

/-- The cosine sum is bounded away from the poles. -/
theorem abs_cosSum_le {q x c : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c)
    (hx : c ≤ 1 - Real.cos x) : |cosSum q x| ≤ 4 / c := by
  have hD : c / 2 ≤ sumDenominator q x := by linarith [sumDenominator_ge hq x]
  have hD0 : 0 < sumDenominator q x := by linarith
  have h1 : |q * Real.cos x - q ^ 2| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [Real.neg_one_le_cos x, Real.cos_le_one x]
  rw [cosSum, abs_div, abs_of_pos hD0, div_le_div_iff₀ hD0 hc]
  nlinarith

/-- The sine sum is bounded by its ratio away from the poles. -/
theorem abs_sinSum_le {q x c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) (hx : c ≤ 1 - Real.cos x) :
    |sinSum q x| ≤ 2 / c * q := by
  have hD : c / 2 ≤ sumDenominator q x := by linarith [sumDenominator_ge hq x]
  have hD0 : 0 < sumDenominator q x := by linarith
  have h1 : |q * Real.sin x| ≤ q := by
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_of_le_one_right hq (Real.abs_sin_le_one x)
  rw [sinSum, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
  refine h1.trans ?_
  calc q = 2 / c * q * (c / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- The Abel limit of the cosine sum away from the poles. -/
theorem tendsto_cosSum {x : ℝ} (hx : 0 < 1 - Real.cos x) :
    Tendsto (fun a => cosSum a x) (𝓝[<] 1) (𝓝 (-(1 / 2))) := by
  have h1 : ContinuousAt (fun a => cosSum a x) 1 := by
    unfold cosSum sumDenominator
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    have : 1 - 2 * 1 * Real.cos x + 1 ^ 2 = 2 * (1 - Real.cos x) := by ring
    rw [this]
    positivity
  have h2 : cosSum 1 x = -(1 / 2) := by
    unfold cosSum sumDenominator
    rw [div_eq_iff (by nlinarith)]
    ring
  rw [← h2]
  exact h1.tendsto.mono_left nhdsWithin_le_nhds

/-- The sine sum is continuous in its ratio away from the poles. -/
theorem continuousAt_sinSum {q x : ℝ} (hq : 0 ≤ q) (hx : 0 < 1 - Real.cos x) :
    ContinuousAt (fun q => sinSum q x) q := by
  unfold sinSum sumDenominator
  refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
  have h := sumDenominator_ge hq x
  unfold sumDenominator at h
  linarith

/-- The signed Abel density of the rays. -/
def abelWeight (ν s s' a p : ℝ) : ℝ :=
  if p ≤ 0 then
    ((cosSum a (ν * (s + p)) + cosSum a (ν * (s - p))) -
      (cosSum a (ν * (s' + p)) + cosSum a (ν * (s' - p)))) / 2
  else
    -(((sinSum (a * Real.exp (-ν * p)) (ν * (Real.pi + s)) +
        sinSum (a * Real.exp (-ν * p)) (ν * (Real.pi - s))) -
      (sinSum (a * Real.exp (-ν * p)) (ν * (Real.pi + s')) +
        sinSum (a * Real.exp (-ν * p)) (ν * (Real.pi - s')))) / 2)

/-- The signed Abel density is the sum of the weights over the angular orders. -/
theorem hasSum_abelWeight {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (ha1 : a < 1) (s s' p : ℝ) :
    HasSum (fun j : ℕ => a ^ (j + 1) * (Real.cos (((j : ℝ) + 1) * ν * s) -
      Real.cos (((j : ℝ) + 1) * ν * s')) * rayWeight (((j : ℝ) + 1) * ν) p)
      (abelWeight ν s s' a p) := by
  by_cases hp : p ≤ 0
  · rw [abelWeight, if_pos hp]
    have h (y : ℝ) := (hasSum_trigonometric ha.le ha1 y).1
    have h1 := (((h (ν * (s + p))).add (h (ν * (s - p)))).sub
      ((h (ν * (s' + p))).add (h (ν * (s' - p))))).div_const 2
    refine (congrArg (fun f => HasSum f _) (funext fun j => ?_)).mpr h1
    have h2 (y : ℝ) : Real.cos (((j : ℝ) + 1) * (ν * (y + p))) +
        Real.cos (((j : ℝ) + 1) * (ν * (y - p))) =
          2 * (Real.cos (((j : ℝ) + 1) * ν * y) * Real.cos (((j : ℝ) + 1) * ν * p)) := by
      rw [show ((j : ℝ) + 1) * (ν * (y + p)) = ((j : ℝ) + 1) * ν * y + ((j : ℝ) + 1) * ν * p by
        ring, show ((j : ℝ) + 1) * (ν * (y - p)) =
          ((j : ℝ) + 1) * ν * y - ((j : ℝ) + 1) * ν * p by ring, Real.cos_add, Real.cos_sub]
      ring
    rw [rayWeight, if_pos hp]
    linear_combination (-(a ^ (j + 1) / 2)) * h2 s + (a ^ (j + 1) / 2) * h2 s'
  · rw [abelWeight, if_neg hp]
    have hp0 : 0 < p := not_le.mp hp
    have he : Real.exp (-ν * p) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by nlinarith)
    have hq0 : 0 ≤ a * Real.exp (-ν * p) := by positivity
    have hq1 : a * Real.exp (-ν * p) < 1 := by
      calc a * Real.exp (-ν * p) < 1 * 1 :=
            mul_lt_mul ha1 he.le (Real.exp_pos _) zero_le_one
        _ = 1 := one_mul 1
    have h (y : ℝ) := (hasSum_trigonometric hq0 hq1 y).2
    have h1 := ((((h (ν * (Real.pi + s))).add (h (ν * (Real.pi - s)))).sub
      ((h (ν * (Real.pi + s'))).add (h (ν * (Real.pi - s'))))).div_const 2).neg
    refine (congrArg (fun f => HasSum f _) (funext fun j => ?_)).mpr h1
    have h2 (y : ℝ) : Real.sin (((j : ℝ) + 1) * (ν * (Real.pi + y))) +
        Real.sin (((j : ℝ) + 1) * (ν * (Real.pi - y))) =
          2 * (Real.sin (Real.pi * (((j : ℝ) + 1) * ν)) *
            Real.cos (((j : ℝ) + 1) * ν * y)) := by
      rw [show ((j : ℝ) + 1) * (ν * (Real.pi + y)) =
          Real.pi * (((j : ℝ) + 1) * ν) + ((j : ℝ) + 1) * ν * y by ring,
        show ((j : ℝ) + 1) * (ν * (Real.pi - y)) =
          Real.pi * (((j : ℝ) + 1) * ν) - ((j : ℝ) + 1) * ν * y by ring,
        Real.sin_add, Real.sin_sub]
      ring
    have h3 : (a * Real.exp (-ν * p)) ^ (j + 1) =
        a ^ (j + 1) * Real.exp (-(((j : ℝ) + 1) * ν) * p) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [rayWeight, if_neg hp, h3]
    linear_combination (a ^ (j + 1) * Real.exp (-(((j : ℝ) + 1) * ν) * p) / 2) * h2 s -
      (a ^ (j + 1) * Real.exp (-(((j : ℝ) + 1) * ν) * p) / 2) * h2 s'

/-- The integral of the absolute weight is bounded uniformly in the angular order. -/
theorem integral_abs_rayWeight_le {μ : ℝ} (hμ : 1 ≤ μ) :
    ∫ p in Ioi (-Real.pi), ‖rayWeight μ p‖ ≤ Real.pi + 1 := by
  have hμ0 : 0 < μ := by linarith
  have hi := (integrableOn_rayWeight hμ0).norm
  have hsub1 : Ioc (-Real.pi) 0 ⊆ Ioi (-Real.pi) := fun p hp => hp.1
  have hsub2 : Ioi (0 : ℝ) ⊆ Ioi (-Real.pi) := Ioi_subset_Ioi (neg_nonpos.mpr Real.pi_pos.le)
  have h0 : ∫ p in Ioi (-Real.pi), ‖rayWeight μ p‖ =
      (∫ p in Ioc (-Real.pi) 0, ‖rayWeight μ p‖) + ∫ p in Ioi (0 : ℝ), ‖rayWeight μ p‖ := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (IntegrableOn.mono_set hi hsub1) (IntegrableOn.mono_set hi hsub2),
      Ioc_union_Ioi_eq_Ioi (neg_nonpos.mpr Real.pi_pos.le)]
  rw [h0]
  refine add_le_add ?_ ?_
  · have h1 : ∫ p in Ioc (-Real.pi) 0, ‖rayWeight μ p‖ ≤ ∫ _p in Ioc (-Real.pi) 0, (1 : ℝ) := by
      refine setIntegral_mono_on (IntegrableOn.mono_set hi hsub1)
        (integrableOn_const (by simp)) measurableSet_Ioc fun p hp => ?_
      rw [rayWeight, if_pos hp.2]
      exact Real.abs_cos_le_one _
    refine h1.trans ?_
    simp [Real.pi_pos.le]
  · have h1 : ∫ p in Ioi (0 : ℝ), ‖rayWeight μ p‖ ≤ ∫ p in Ioi (0 : ℝ), Real.exp (-μ * p) := by
      refine setIntegral_mono_on (IntegrableOn.mono_set hi hsub2)
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ0) 0) measurableSet_Ioi fun p hp => ?_
      rw [rayWeight, if_neg (not_le.mpr hp), norm_neg, norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)
    refine h1.trans ?_
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hμ0)]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    exact (div_le_one hμ0).mpr hμ

end HearingTetrahedra.Wave.WedgeFrontKernel
