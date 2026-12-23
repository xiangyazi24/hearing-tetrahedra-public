import HearingTetrahedra.HeatTrace.Readings
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.CDF

/-!
# Reading the scale and the law from truncated cubic moments

Let `X` be a nonnegative random variable and let
`h(t) = (4 π t)^(-3/2) A E[(1 - √t X)_+³]` for positive `t`.  The limits in
`HeatReadings` recover `A`, the distribution function of `X` at every point, and
its exponential moments.  Third forward differences of the truncated cubic converge
pointwise, so the distribution function is obtained with its atoms.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open HearingTetrahedra.HeatReadings
open scoped ENNReal Topology

namespace HearingTetrahedra.BridgeLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The heat function attached to a scale and a nonnegative random variable. -/
def IsCubicHeat (h : ℝ → ℝ) (A : ℝ) (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → h t =
    (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * (A * ∫ ω, max (1 - √t * X ω) 0 ^ 3 ∂P)

/-- The index scale is positive. -/
theorem indexScale_pos (n : ℕ) : 0 < indexScale n := by
  unfold indexScale
  positivity

/-- The index scale tends to infinity. -/
theorem tendsto_indexScale : Tendsto indexScale atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- The inverse index scale tends to zero. -/
theorem tendsto_indexScale_inv : Tendsto (fun n => (indexScale n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_indexScale

/-- The square root of an inverse square. -/
theorem sqrt_inv_sq {u : ℝ} (hu : 0 < u) : √((u ^ 2)⁻¹) = u⁻¹ := by
  rw [Real.sqrt_inv, Real.sqrt_sq hu.le]

/-- The normalization of the heat function cancels its power prefactor. -/
theorem normalization_cancel {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi * t) ^ (3 / 2 : ℝ) * (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) = 1 := by
  rw [← Real.rpow_add (by positivity)]
  norm_num

/-- The volume reading recovers the scale. -/
theorem readVolume_eq {h : ℝ → ℝ} {A : ℝ} {X : Ω → ℝ} (hX : Measurable X) (h0 : ∀ ω, 0 ≤ X ω)
    (hh : IsCubicHeat h A P X) : readVolume h = A := by
  have he (n : ℕ) : scaledHeat h n =
      A * ∫ ω, max (1 - (indexScale n)⁻¹ * X ω) 0 ^ 3 ∂P := by
    have hp := indexScale_pos n
    have ht : 0 < (indexScale n ^ 2)⁻¹ := by positivity
    simp only [scaledHeat]
    rw [hh _ ht, sqrt_inv_sq hp, ← mul_assoc, normalization_cancel ht, one_mul]
  have hl : Tendsto (fun n : ℕ => ∫ ω, max (1 - (indexScale n)⁻¹ * X ω) 0 ^ 3 ∂P) atTop
      (𝓝 (∫ _ω, (1 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => Measurable.aestronglyMeasurable (by fun_prop)) (integrable_const 1)
      (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · have h1 := mul_nonneg (inv_nonneg.mpr (indexScale_pos n).le) (h0 ω)
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)
    · have h1 := (((tendsto_indexScale_inv.mul_const (X ω)).const_sub 1).max
        (tendsto_const_nhds (x := (0 : ℝ)))).pow 3
      simpa using h1
  rw [integral_const, probReal_univ, one_smul] at hl
  have h2 := hl.const_mul A
  rw [mul_one] at h2
  rw [readVolume, funext he]
  exact h2.limUnder_eq

/-- The stop-loss transform of the heat function is the mean truncated cube. -/
theorem truncatedCubic_eq {h : ℝ → ℝ} {A : ℝ} (hA : A ≠ 0) {X : Ω → ℝ} (hX : Measurable X)
    (h0 : ∀ ω, 0 ≤ X ω) (hh : IsCubicHeat h A P X) (u : ℝ) :
    truncatedCubic h u = ∫ ω, max (u - X ω) 0 ^ 3 ∂P := by
  rw [truncatedCubic, readVolume_eq hX h0 hh]
  split_ifs with hu
  · have ht : 0 < (u ^ 2)⁻¹ := by positivity
    have hpow : (4 * Real.pi) ^ (3 / 2 : ℝ) * (4 * Real.pi * (u ^ 2)⁻¹) ^ (-(3 : ℝ) / 2) =
        u ^ 3 := by
      have h1 : (4 * Real.pi) ^ (3 / 2 : ℝ) =
          (4 * Real.pi * (u ^ 2)⁻¹) ^ (3 / 2 : ℝ) * u ^ 3 := by
        rw [Real.mul_rpow (by positivity) ht.le, Real.inv_rpow (by positivity),
          ← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le, ← Real.rpow_natCast u 3]
        norm_num
        rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      rw [h1, mul_right_comm, normalization_cancel ht, one_mul]
    have hint : u ^ 3 * ∫ ω, max (1 - u⁻¹ * X ω) 0 ^ 3 ∂P = ∫ ω, max (u - X ω) 0 ^ 3 ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      beta_reduce
      rw [← mul_pow, mul_max_of_nonneg _ _ hu.le, mul_zero, mul_sub, mul_one,
        mul_inv_cancel_left₀ hu.ne']
    rw [hh _ ht, sqrt_inv_sq hu, ← hint, ← hpow]
    field_simp
  · refine ((integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans
      (integral_zero Ω ℝ)).symm
    rw [max_eq_right (by linarith [h0 ω, not_lt.mp hu]), zero_pow three_ne_zero]

/-- The normalized third difference of the truncated cube at a point. -/
def cubeDifference (x s : ℝ) : ℝ :=
  (max (x + 3 * s) 0 ^ 3 - 3 * max (x + 2 * s) 0 ^ 3 + 3 * max (x + s) 0 ^ 3 -
    max x 0 ^ 3) / s ^ 3

/-- On the nonnegative half-line the third difference is exact. -/
theorem cubeDifference_of_nonneg {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) : cubeDifference x s = 6 := by
  rw [cubeDifference, max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith), max_eq_left hx]
  field_simp
  ring

/-- Far on the negative half-line the third difference vanishes. -/
theorem cubeDifference_of_le {x s : ℝ} (hs : 0 < s) (hx : x + 3 * s ≤ 0) :
    cubeDifference x s = 0 := by
  rw [cubeDifference, max_eq_right hx, max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith)]
  simp

/-- The third difference is uniformly bounded. -/
theorem abs_cubeDifference_le {x s : ℝ} (hs : 0 < s) : |cubeDifference x s| ≤ 54 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [cubeDifference_of_nonneg hx hs]
    norm_num
  · have hs3 : 0 < s ^ 3 := by positivity
    have h1 : max (x + 3 * s) 0 ^ 3 ≤ (3 * s) ^ 3 :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by linarith)) 3
    have h2 : max (x + 2 * s) 0 ^ 3 ≤ (2 * s) ^ 3 :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by linarith)) 3
    have h3 : max (x + s) 0 ^ 3 ≤ s ^ 3 :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hs.le) 3
    have h4 : 0 ≤ max (x + 3 * s) 0 ^ 3 := by positivity
    have h5 : 0 ≤ max (x + 2 * s) 0 ^ 3 := by positivity
    have h6 : 0 ≤ max (x + s) 0 ^ 3 := by positivity
    rw [cubeDifference, max_eq_right hx.le, abs_div, abs_of_pos hs3, div_le_iff₀ hs3, abs_le]
    ring_nf at h1 h2 h3 h4 h5 h6 ⊢
    constructor <;> linarith

/-- The third difference converges to six times the closed half-line indicator. -/
theorem tendsto_cubeDifference (x : ℝ) :
    Tendsto (fun n => cubeDifference x (indexScale n)⁻¹) atTop
      (𝓝 ((Set.Ici (0 : ℝ)).indicator (fun _ => 6) x)) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx)]
    refine tendsto_const_nhds.congr fun n => ?_
    exact (cubeDifference_of_nonneg hx (inv_pos.mpr (indexScale_pos n))).symm
  · rw [Set.indicator_of_notMem (by simpa using hx)]
    refine tendsto_const_nhds.congr' ?_
    have h1 := tendsto_indexScale_inv.eventually (gt_mem_nhds (show (0 : ℝ) < -x / 3 by linarith))
    filter_upwards [h1] with n hn
    exact (cubeDifference_of_le (inv_pos.mpr (indexScale_pos n)) (by linarith)).symm

/-- The mean truncated cube is finite. -/
theorem integrable_cube {X : Ω → ℝ} (hX : Measurable X) (h0 : ∀ ω, 0 ≤ X ω) (u : ℝ) :
    Integrable (fun ω => max (u - X ω) 0 ^ 3) P := by
  refine Integrable.of_bound (C := max u 0 ^ 3) (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (by linarith [h0 ω])) 3

/-- The distribution function is recovered at every point, including atoms. -/
theorem readCdf_eq {h : ℝ → ℝ} {A : ℝ} (hA : A ≠ 0) {X : Ω → ℝ} (hX : Measurable X)
    (h0 : ∀ ω, 0 ≤ X ω) (hh : IsCubicHeat h A P X) (u : ℝ) :
    readCdf h u = P.real {ω | X ω ≤ u} := by
  have hd (s : ℝ) : differenceThree (truncatedCubic h) u s =
      ∫ ω, cubeDifference (u - X ω) s ∂P := by
    have hi := integrable_cube (P := P) hX h0
    simp only [differenceThree, truncatedCubic_eq hA hX h0 hh, cubeDifference]
    rw [integral_div]
    congr 1
    have he (ω : Ω) (r : ℝ) : u - X ω + r = u + r - X ω := by ring
    simp_rw [he]
    have h1 : Integrable (fun ω => max (u + 3 * s - X ω) 0 ^ 3 -
        3 * max (u + 2 * s - X ω) 0 ^ 3) P := (hi _).sub ((hi _).const_mul 3)
    have h2 : Integrable (fun ω => max (u + 3 * s - X ω) 0 ^ 3 -
        3 * max (u + 2 * s - X ω) 0 ^ 3 + 3 * max (u + s - X ω) 0 ^ 3) P :=
      h1.add ((hi _).const_mul 3)
    rw [integral_sub h2 (hi u), integral_add h1 ((hi _).const_mul 3),
      integral_sub (hi _) ((hi _).const_mul 3), integral_const_mul, integral_const_mul]
  have hl : Tendsto (fun n => ∫ ω, cubeDifference (u - X ω) (indexScale n)⁻¹ ∂P) atTop
      (𝓝 (∫ ω, (Set.Ici (0 : ℝ)).indicator (fun _ => 6) (u - X ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 54) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => tendsto_cubeDifference _)
    · refine Measurable.aestronglyMeasurable ?_
      unfold cubeDifference
      fun_prop
    · exact abs_cubeDifference_le (inv_pos.mpr (indexScale_pos n))
  have hs : MeasurableSet {ω | X ω ≤ u} := measurableSet_le hX measurable_const
  have hv : ∫ ω, (Set.Ici (0 : ℝ)).indicator (fun _ => (6 : ℝ)) (u - X ω) ∂P =
      P.real {ω | X ω ≤ u} * 6 := by
    have he : (fun ω => (Set.Ici (0 : ℝ)).indicator (fun _ => (6 : ℝ)) (u - X ω)) =
        {ω | X ω ≤ u}.indicator fun _ => 6 := by
      funext ω
      by_cases hω : X ω ≤ u
      · rw [Set.indicator_of_mem (show u - X ω ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr hω),
          Set.indicator_of_mem (show ω ∈ {ω | X ω ≤ u} from hω)]
      · rw [Set.indicator_of_notMem (show u - X ω ∉ Set.Ici (0 : ℝ) from fun h =>
            hω (sub_nonneg.mp h)),
          Set.indicator_of_notMem (show ω ∉ {ω | X ω ≤ u} from hω)]
    rw [he, integral_indicator_const _ hs, smul_eq_mul]
  rw [hv] at hl
  rw [readCdf]
  simp_rw [hd]
  rw [hl.limUnder_eq, mul_div_cancel_right₀ _ (by norm_num)]

end HearingTetrahedra.BridgeLaw
