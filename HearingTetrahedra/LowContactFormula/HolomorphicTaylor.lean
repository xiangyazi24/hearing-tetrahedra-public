import HearingTetrahedra.LowContactGerm.HolomorphicIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Taylor remainders of bounded holomorphic functions

A holomorphic function with a bound on a disc has Taylor coefficients and
Taylor remainders bounded by powers of the inverse radius.  This is applied to
expectations of exponentials of a quadratic form with a variance factor.
-/

noncomputable section

open Metric MeasureTheory Finset

namespace HearingTetrahedra.LowContactFormula

/-- **Taylor remainder from a bound on a disc.** -/
theorem exists_taylor_of_bound {f : ℂ → ℂ} {ρ B : ℝ} (hρ : 0 < ρ) (hB0 : 0 ≤ B)
    (hf : DifferentiableOn ℂ f (ball 0 ρ)) (hB : ∀ t ∈ ball (0 : ℂ) ρ, ‖f t‖ ≤ B) :
    ∃ β : ℕ → ℂ, (∀ k, ‖β k‖ ≤ B * (2 / ρ) ^ k) ∧ ∀ (J : ℕ) (t : ℂ), ‖t‖ ≤ ρ / 4 →
      ‖f t - ∑ k ∈ range (J + 1), β k * t ^ k‖ ≤ 2 * B * (2 / ρ) ^ (J + 1) * ‖t‖ ^ (J + 1) := by
  let R : NNReal := ⟨ρ / 2, by positivity⟩
  have hR : (R : ℝ) = ρ / 2 := rfl
  have hR0 : 0 < R := by
    rw [← NNReal.coe_pos, hR]
    positivity
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 ρ := closedBall_subset_ball (by rw [hR]; linarith)
  have hp := (hf.mono hsub).hasFPowerSeriesOnBall hR0
  set p := cauchyPowerSeries f 0 R
  have hcoeff (k : ℕ) : ‖p.coeff k‖ ≤ B * (2 / ρ) ^ k := by
    have h1 : ‖p.coeff k‖ ≤ ‖p k‖ := by
      refine ((p k).le_opNorm 1).trans (le_of_eq ?_)
      simp
    refine h1.trans ((norm_cauchyPowerSeries_le f 0 R k).trans ?_)
    have h2 : |(R : ℝ)|⁻¹ = 2 / ρ := by
      rw [NNReal.abs_eq, hR, inv_div]
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hπ := Real.pi_pos
    have h3 : ‖∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap 0 R θ)‖‖ ≤ B * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      rw [norm_norm]
      exact hB _ (hsub (circleMap_mem_closedBall _ R.2 θ))
    rw [sub_zero, abs_of_pos (by positivity)] at h3
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (le_abs_self _).trans (h3.trans (le_of_eq (mul_comm _ _)))
  refine ⟨p.coeff, hcoeff, fun J t ht => ?_⟩
  have hmem : t ∈ eball (0 : ℂ) R := by
    rw [mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hR0), hR]
    linarith
  have hsum := hp.hasSum hmem
  simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] at hsum
  have htail := (hasSum_nat_add_iff' (J + 1)).mpr hsum
  have hrat : 2 / ρ * ‖t‖ ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ]
    linarith
  have hrat0 : 0 ≤ 2 / ρ * ‖t‖ := by positivity
  have hgeom := (hasSum_geometric_of_lt_one hrat0 (by linarith)).mul_left
    (B * (2 / ρ * ‖t‖) ^ (J + 1))
  have h := tsum_of_norm_bounded hgeom fun n => (by
    rw [norm_mul, norm_pow]
    calc ‖t‖ ^ (n + (J + 1)) * ‖p.coeff (n + (J + 1))‖ ≤
          ‖t‖ ^ (n + (J + 1)) * (B * (2 / ρ) ^ (n + (J + 1))) :=
            mul_le_mul_of_nonneg_left (hcoeff _) (by positivity)
      _ = B * (2 / ρ * ‖t‖) ^ (J + 1) * (2 / ρ * ‖t‖) ^ n := by
            rw [mul_pow, mul_pow]
            ring : ‖t ^ (n + (J + 1)) * p.coeff (n + (J + 1))‖ ≤
              B * (2 / ρ * ‖t‖) ^ (J + 1) * (2 / ρ * ‖t‖) ^ n)
  rw [htail.tsum_eq] at h
  have hcomm : ∑ k ∈ range (J + 1), p.coeff k * t ^ k = ∑ k ∈ range (J + 1), t ^ k * p.coeff k :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hcomm]
  refine h.trans ?_
  have hinv : (1 - 2 / ρ * ‖t‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  calc B * (2 / ρ * ‖t‖) ^ (J + 1) * (1 - 2 / ρ * ‖t‖)⁻¹ ≤ B * (2 / ρ * ‖t‖) ^ (J + 1) * 2 :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by
        rw [mul_pow]
        ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The mean of the exponential of a quadratic form with a variance factor. -/
def meanSeries (μ : Measure Ω) (r : ℕ) (P : ℝ) (Y w : Ω → ℝ) (t : ℂ) : ℂ :=
  (1 - P * t) ^ (((-(r / 2 : ℝ)) : ℝ) : ℂ) *
    ∫ ω, Complex.exp (-(t / (1 - P * t)) * Y ω) * w ω ∂μ

/-- **The mean is holomorphic and bounded on a disc.** -/
theorem meanSeries_holomorphic (r : ℕ) {P η ρ B : ℝ} (hP : 0 ≤ P) (hρ : 0 < ρ) (hPρ : P * ρ ≤ 1 / 2)
    (hηρ : 2 * ρ ≤ η) {Y w : Ω → ℝ} (hY : Measurable Y) (hw : Measurable w) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hw0 : ∀ ω, 0 ≤ w ω) (hint : Integrable (fun ω => w ω * Real.exp (η * Y ω)) μ)
    (hB : ∫ ω, w ω * Real.exp (η * Y ω) ∂μ ≤ B) :
    DifferentiableOn ℂ (meanSeries μ r P Y w) (ball 0 ρ) ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ‖meanSeries μ r P Y w t‖ ≤ 2 ^ r * B := by
  have hden {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) : 1 / 2 ≤ (1 - P * t).re ∧ 1 / 2 ≤ ‖1 - P * t‖ := by
    rw [mem_ball_zero_iff] at ht
    have h1 : ‖(P : ℂ) * t‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hP]
      exact (mul_le_mul_of_nonneg_left ht.le hP).trans hPρ
    have h2 : 1 / 2 ≤ (1 - P * t).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith [(Complex.re_le_norm ((P : ℂ) * t))]
    exact ⟨h2, h2.trans (Complex.re_le_norm _)⟩
  have hne {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) : 1 - P * t ≠ 0 := fun h => by
    have := (hden ht).2
    rw [h, norm_zero] at this
    linarith
  have hlin : Differentiable ℂ fun t : ℂ => 1 - P * t := by fun_prop
  have hquot : DifferentiableOn ℂ (fun t : ℂ => t / (1 - P * t)) (ball 0 ρ) := fun t ht =>
    (differentiableAt_id.div hlin.differentiableAt (hne ht)).differentiableWithinAt
  have hquotB {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) : ‖t / (1 - P * t)‖ ≤ η := by
    have h1 := (hden ht).2
    rw [mem_ball_zero_iff] at ht
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg t]
  -- the weight with its exponential factor is a finite measure
  let G : Ω → ℝ := fun ω => w ω * Real.exp (η * Y ω)
  have hG : Measurable G := hw.mul (by fun_prop)
  have hG0 (ω) : 0 ≤ G ω := mul_nonneg (hw0 ω) (Real.exp_pos _).le
  let ν := μ.withDensity fun ω => ENNReal.ofReal (G ω)
  have hν : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hint.2
  let F : ℂ → Ω → ℂ := fun t ω => Complex.exp (-(t / (1 - P * t)) * Y ω - η * Y ω)
  have hFle {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) (ω : Ω) : ‖F t ω‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have h1 : (-(t / (1 - P * t)) * Y ω - η * Y ω).re = -((t / (1 - P * t)).re + η) * Y ω := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rw [h1, neg_mul, neg_nonpos]
    refine mul_nonneg ?_ (hY0 ω)
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans (hquotB ht))).1]
  have hFm (t : ℂ) : Measurable (F t) := by fun_prop
  have hconv (t : ℂ) : ∫ ω, Complex.exp (-(t / (1 - P * t)) * Y ω) * w ω ∂μ = ∫ ω, F t ω ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul hG.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (hG0 ω), Complex.real_smul]
    simp only [F, G]
    rw [Complex.exp_sub]
    push_cast
    have := Complex.exp_ne_zero (η * Y ω)
    field_simp
  have hdiff : DifferentiableOn ℂ (fun t => ∫ ω, F t ω ∂ν) (ball 0 ρ) := by
    refine LowContactGerm.differentiableOn_integral (C := 1)
      (fun t _ => (hFm t).aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
      (Filter.Eventually.of_forall fun ω t ht => hFle ht ω)
    exact ((hquot.neg.mul_const _).sub_const _).cexp
  have hmass : ν.real Set.univ ≤ B := by
    refine le_trans (le_of_eq ?_) hB
    rw [Measure.real, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hG0)
        hG.aestronglyMeasurable]
  constructor
  · have h1 : DifferentiableOn ℂ (fun t : ℂ => (1 - P * t) ^ (((-(r / 2 : ℝ)) : ℝ) : ℂ))
        (ball 0 ρ) := fun t ht =>
      (DifferentiableAt.cpow hlin.differentiableAt (differentiableAt_const _)
        (Or.inl (by linarith [(hden ht).1]))).differentiableWithinAt
    exact (h1.mul hdiff).congr fun t _ => by
      rw [meanSeries, hconv]
      rfl
  · intro t ht
    rw [meanSeries, hconv, norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · have h1 := (hden ht).2
      rw [Complex.norm_cpow_real, Real.rpow_neg (norm_nonneg _), ← Real.inv_rpow (norm_nonneg _)]
      have h2 : ‖1 - (P : ℂ) * t‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) two_pos]
        linarith
      calc ‖1 - (P : ℂ) * t‖⁻¹ ^ (r / 2 : ℝ) ≤ 2 ^ (r / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2 (by positivity)
        _ ≤ 2 ^ (r : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two
            (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
        _ = 2 ^ r := Real.rpow_natCast _ _
    · refine (norm_integral_le_of_norm_le_const (C := 1)
        (Filter.Eventually.of_forall fun ω => hFle ht ω)).trans ?_
      rw [one_mul]
      exact hmass

end HearingTetrahedra.LowContactFormula
