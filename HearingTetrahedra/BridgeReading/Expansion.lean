import HearingTetrahedra.BridgeLaw.GridLaw
import HearingTetrahedra.BridgeLaw.Moments

/-!
# Area and edge readings of a cubic heat function

The second and third observations in `HeatReadings` are the first two moments of
the random variable in the truncated cube, up to explicit constants.  Bounded
convergence needs only a finite second moment.
-/

noncomputable section

open Filter MeasureTheory
open HearingTetrahedra.HeatReadings
open scoped Topology

namespace HearingTetrahedra.BridgeLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- First-order bound for the truncated cube. -/
theorem one_sub_cube_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - max (1 - x) 0 ^ 3 ∧ 1 - max (1 - x) 0 ^ 3 ≤ 3 * x := by
  rcases le_total x 1 with h | h
  · rw [max_eq_left (by linarith)]
    constructor
    · nlinarith [mul_nonneg hx (sq_nonneg (x - 3 / 2)), hx]
    · nlinarith [mul_nonneg (mul_nonneg hx hx) (by linarith : (0 : ℝ) ≤ 3 - x)]
  · rw [max_eq_right (by linarith)]
    constructor <;> norm_num
    linarith

/-- Second-order bound for the truncated cube. -/
theorem cube_second_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ max (1 - x) 0 ^ 3 - 1 + 3 * x ∧ max (1 - x) 0 ^ 3 - 1 + 3 * x ≤ 3 * x ^ 2 := by
  rcases le_total x 1 with h | h
  · rw [max_eq_left (by linarith)]
    constructor
    · nlinarith [mul_nonneg (mul_nonneg hx hx) (by linarith : (0 : ℝ) ≤ 3 - x)]
    · nlinarith [mul_nonneg (mul_nonneg hx hx) hx]
  · rw [max_eq_right (by linarith)]
    constructor
    · norm_num
      linarith
    · nlinarith

omit [IsProbabilityMeasure P] in
/-- The normalized heat function at the observation times. -/
theorem scaledHeat_eq {h : ℝ → ℝ} {A : ℝ} {X : Ω → ℝ} (hh : IsCubicHeat h A P X) (n : ℕ) :
    scaledHeat h n = A * ∫ ω, max (1 - (indexScale n)⁻¹ * X ω) 0 ^ 3 ∂P := by
  have hp := indexScale_pos n
  have ht : 0 < (indexScale n ^ 2)⁻¹ := by positivity
  simp only [scaledHeat]
  rw [hh _ ht, sqrt_inv_sq hp, ← mul_assoc, normalization_cancel ht, one_mul]

/-- The rescaled inverse index is eventually as small as needed. -/
theorem eventually_scaled_le_one (x : ℝ) : ∀ᶠ n in atTop, (indexScale n)⁻¹ * x < 1 := by
  have h := tendsto_indexScale_inv.mul_const x
  rw [zero_mul] at h
  exact h.eventually (gt_mem_nhds one_pos)

/-- The first-order limit is three times the scale times the mean. -/
theorem tendsto_first_order {h : ℝ → ℝ} {A : ℝ} {X : Ω → ℝ} (hX : Measurable X)
    (h0 : ∀ ω, 0 ≤ X ω) (hi : Integrable X P) (hh : IsCubicHeat h A P X) :
    Tendsto (fun n : ℕ => indexScale n * (A - scaledHeat h n)) atTop
      (𝓝 (3 * A * ∫ ω, X ω ∂P)) := by
  have hl : Tendsto (fun n : ℕ => ∫ ω, indexScale n *
      (1 - max (1 - (indexScale n)⁻¹ * X ω) 0 ^ 3) ∂P) atTop (𝓝 (∫ ω, 3 * X ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => 3 * X ω)
      (fun n => Measurable.aestronglyMeasurable (by fun_prop)) (hi.const_mul 3)
      (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · have hp := indexScale_pos n
      have hb := one_sub_cube_bounds (mul_nonneg (inv_nonneg.mpr hp.le) (h0 ω))
      rw [Real.norm_of_nonneg (mul_nonneg hp.le hb.1)]
      refine (mul_le_mul_of_nonneg_left hb.2 hp.le).trans (le_of_eq ?_)
      field_simp
    · have h1 : Tendsto (fun n => 3 * X ω - 3 * X ω ^ 2 * (indexScale n)⁻¹ +
          X ω ^ 3 * (indexScale n)⁻¹ ^ 2) atTop (𝓝 (3 * X ω)) := by
        have := (((tendsto_indexScale_inv.const_mul (3 * X ω ^ 2)).const_sub (3 * X ω)).add
          ((tendsto_indexScale_inv.pow 2).const_mul (X ω ^ 3)))
        simpa using this
      refine h1.congr' ?_
      filter_upwards [eventually_scaled_le_one (X ω)] with n hn
      have hp := (indexScale_pos n).ne'
      rw [max_eq_left (by linarith)]
      field_simp
      ring
  have he (n : ℕ) : indexScale n * (A - scaledHeat h n) =
      A * ∫ ω, indexScale n * (1 - max (1 - (indexScale n)⁻¹ * X ω) 0 ^ 3) ∂P := by
    have hq := integrable_truncated (P := P) hX h0 (inv_nonneg.mpr (indexScale_pos n).le) 3
    rw [scaledHeat_eq hh, integral_const_mul, integral_sub (integrable_const 1) hq,
      integral_const, probReal_univ, one_smul]
    ring
  have h2 := hl.const_mul A
  rw [integral_const_mul] at h2
  refine (h2.congr fun n => (he n).symm).trans_eq ?_
  congr 1
  ring

/-- The area reading is a multiple of the first moment. -/
theorem readArea_eq {h : ℝ → ℝ} {A : ℝ} {X : Ω → ℝ} (hX : Measurable X) (h0 : ∀ ω, 0 ≤ X ω)
    (hi : Integrable X P) (hh : IsCubicHeat h A P X) :
    readArea h = 6 / √Real.pi * (A * ∫ ω, X ω ∂P) := by
  rw [readArea, readVolume_eq hX h0 hh, (tendsto_first_order hX h0 hi hh).limUnder_eq]
  ring

/-- The second-order limit is three times the scale times the second moment. -/
theorem tendsto_second_order {h : ℝ → ℝ} {A : ℝ} {X : Ω → ℝ} (hX : Measurable X)
    (h0 : ∀ ω, 0 ≤ X ω) (hi : Integrable X P) (hi2 : Integrable (fun ω => X ω ^ 2) P)
    (hh : IsCubicHeat h A P X) :
    Tendsto (fun n : ℕ => indexScale n ^ 2 *
      (scaledHeat h n - A + 3 * A * (∫ ω, X ω ∂P) / indexScale n)) atTop
      (𝓝 (3 * A * ∫ ω, X ω ^ 2 ∂P)) := by
  have hl : Tendsto (fun n : ℕ => ∫ ω, indexScale n ^ 2 *
      (max (1 - (indexScale n)⁻¹ * X ω) 0 ^ 3 - 1 + 3 * ((indexScale n)⁻¹ * X ω)) ∂P) atTop
      (𝓝 (∫ ω, 3 * X ω ^ 2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => 3 * X ω ^ 2)
      (fun n => Measurable.aestronglyMeasurable (by fun_prop)) (hi2.const_mul 3)
      (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · have hp := indexScale_pos n
      have hb := cube_second_bounds (mul_nonneg (inv_nonneg.mpr hp.le) (h0 ω))
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hb.1)]
      refine (mul_le_mul_of_nonneg_left hb.2 (by positivity)).trans (le_of_eq ?_)
      field_simp
    · have h1 : Tendsto (fun n => 3 * X ω ^ 2 - X ω ^ 3 * (indexScale n)⁻¹) atTop
          (𝓝 (3 * X ω ^ 2)) := by
        have := (tendsto_indexScale_inv.const_mul (X ω ^ 3)).const_sub (3 * X ω ^ 2)
        simpa using this
      refine h1.congr' ?_
      filter_upwards [eventually_scaled_le_one (X ω)] with n hn
      have hp := (indexScale_pos n).ne'
      rw [max_eq_left (by linarith)]
      field_simp
      ring
  have he (n : ℕ) : indexScale n ^ 2 *
      (scaledHeat h n - A + 3 * A * (∫ ω, X ω ∂P) / indexScale n) =
      A * ∫ ω, indexScale n ^ 2 *
        (max (1 - (indexScale n)⁻¹ * X ω) 0 ^ 3 - 1 + 3 * ((indexScale n)⁻¹ * X ω)) ∂P := by
    have hq := integrable_truncated (P := P) hX h0 (inv_nonneg.mpr (indexScale_pos n).le) 3
    have hq1 : Integrable (fun ω => max (1 - (indexScale n)⁻¹ * X ω) 0 ^ 3 - 1) P :=
      hq.sub (integrable_const 1)
    rw [scaledHeat_eq hh, integral_const_mul, integral_add hq1 ((hi.const_mul _).const_mul 3),
      integral_sub hq (integrable_const 1), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul]
    ring
  have h2 := hl.const_mul A
  rw [integral_const_mul] at h2
  refine (h2.congr fun n => (he n).symm).trans_eq ?_
  congr 1
  ring

/-- The edge reading is a multiple of the second moment. -/
theorem readEdges_eq {h : ℝ → ℝ} {A : ℝ} {X : Ω → ℝ} (hX : Measurable X) (h0 : ∀ ω, 0 ≤ X ω)
    (hi : Integrable X P) (hi2 : Integrable (fun ω => X ω ^ 2) P) (hh : IsCubicHeat h A P X) :
    readEdges h = 18 * (A * ∫ ω, X ω ^ 2 ∂P) := by
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have he (n : ℕ) : √Real.pi * (6 / √Real.pi * (A * ∫ ω, X ω ∂P)) / (2 * indexScale n) =
      3 * A * (∫ ω, X ω ∂P) / indexScale n := by
    have := (indexScale_pos n).ne'
    field_simp
    ring
  rw [readEdges, readVolume_eq hX h0 hh, readArea_eq hX h0 hi hh]
  simp_rw [he]
  rw [(tendsto_second_order hX h0 hi hi2 hh).limUnder_eq]
  ring

/-- A sub-Gaussian tail gives finite first and second moments. -/
theorem integrable_moments_of_tail {X : Ω → ℝ} (hX : Measurable X) (h0 : ∀ ω, 0 ≤ X ω) {C c : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (htail : ∀ s : ℝ, 0 ≤ s → P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * s ^ 2)))) :
    Integrable X P ∧ Integrable (fun ω => X ω ^ 2) P := by
  have he := integrable_exp_of_tail hX h0 hc hC htail zero_le_one
  constructor
  · refine he.mono' hX.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (h0 ω), one_mul]
    linarith [Real.add_one_le_exp (X ω)]
  · refine (he.const_mul 2).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity), one_mul]
    linarith [Real.quadratic_le_exp_of_nonneg (h0 ω), h0 ω]

end HearingTetrahedra.BridgeLaw
