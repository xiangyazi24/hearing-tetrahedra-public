import HearingTetrahedra.HeatPairs.CurvatureIntegral
import HearingTetrahedra.HeatPairs.PairSingleton
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The edge heat profile as a Stieltjes transform

Two integrations of the curvature formula give

`z (g(z) - 3π/2) = 5 z² + ∫₀^∞ ρ(s) z³ / (cosh s + z) ds`

on `0 ≤ z < 1` with a positive density `ρ`.  The rational comparison of the two
cubic transforms then yields the strict inequality between the partition sum and
the singleton sum.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open Real Set Filter MeasureTheory
open scoped BigOperators Topology

/-- The primitive of `(z-y)/(t+y)^3`. -/
private def kernelPrimitive (z t y : ℝ) : ℝ := -((z + t) / 2) * ((t + y) ^ 2)⁻¹ + (t + y)⁻¹

/-- Integrating the Taylor remainder weight against the cubic kernel. -/
theorem integral_cubic_kernel {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) :
    (∫ y in (0 : ℝ)..z, (z - y) / (t + y) ^ 3) = z ^ 2 / (2 * t ^ 2 * (t + z)) := by
  have hne : ∀ y ∈ uIcc (0 : ℝ) z, t + y ≠ 0 := by
    intro y hy
    rw [uIcc_of_le hz] at hy
    have : 0 ≤ y := hy.1
    positivity
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) z,
      HasDerivAt (kernelPrimitive z t) ((z - y) / (t + y) ^ 3) y := by
    intro y hy
    have h0 := hne y hy
    have hid : HasDerivAt (fun y : ℝ => t + y) 1 y := (hasDerivAt_id' y).const_add t
    have h1 := ((hid.fun_pow 2).fun_inv (pow_ne_zero 2 h0)).const_mul (-((z + t) / 2))
    have h2 := hid.fun_inv h0
    refine (h1.fun_add h2).congr_deriv ?_
    norm_num only [Nat.cast_ofNat, pow_one]
    field_simp
    ring
  have hcont : ContinuousOn (fun y : ℝ => (z - y) / (t + y) ^ 3) (uIcc (0 : ℝ) z) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) (fun y hy => pow_ne_zero 3 (hne y hy))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  unfold kernelPrimitive
  have h1 : t + z ≠ 0 := by positivity
  rw [add_zero]
  field_simp
  ring

/-- The Taylor remainder of the edge heat profile at a right angle. -/
theorem edgeProfile_taylor {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∫ y in (0 : ℝ)..z, (z - y) * PairedAreas.edgeCurvature y) =
      PairedAreas.edgeProfile z - PairedAreas.edgeProfile 0 - 5 * z := by
  have hmem : ∀ y ∈ uIcc (0 : ℝ) z, y ∈ Ioo (-1 : ℝ) 1 := by
    intro y hy
    rw [uIcc_of_le hz0] at hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hint : IntervalIntegrable PairedAreas.edgeCurvature volume 0 z := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz0]
    apply intervalIntegral.integrableOn_deriv_of_nonneg (g := PairedAreas.edgeSlope)
    · intro y hy
      rw [← uIcc_of_le hz0] at hy
      exact (PairedAreas.edgeSlope_deriv (hmem y hy)).continuousAt.continuousWithinAt
    · intro y hy
      exact PairedAreas.edgeSlope_deriv (hmem y (by rw [uIcc_of_le hz0]; exact Ioo_subset_Icc_self hy))
    · intro y hy
      exact (EdgeHeat.edgeCurvature_pos
        (hmem y (by rw [uIcc_of_le hz0]; exact Ioo_subset_Icc_self hy))).le
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) z,
      HasDerivAt (fun y => (z - y) * PairedAreas.edgeSlope y + PairedAreas.edgeProfile y)
        ((z - y) * PairedAreas.edgeCurvature y) y := by
    intro y hy
    have h1 := ((hasDerivAt_id' y).const_sub z).fun_mul (PairedAreas.edgeSlope_deriv (hmem y hy))
    refine (h1.fun_add (PairedAreas.edgeProfile_deriv (hmem y hy))).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hint.continuousOn_mul (by fun_prop)), pairSlope_zero]
  ring

/-- The positive density of the profile transform in the hyperbolic parameter. -/
def profileDensity (s : ℝ) : ℝ := hyperbolicWeight s / cosh s ^ 2

/-- The profile density is nonnegative. -/
theorem profileDensity_nonneg (s : ℝ) : 0 ≤ profileDensity s :=
  div_nonneg (hyperbolicWeight_nonneg s) (sq_nonneg _)

/-- The profile density is positive on the open half-line. -/
theorem profileDensity_pos {s : ℝ} (hs : 0 < s) : 0 < profileDensity s :=
  div_pos (hyperbolicWeight_pos hs) (pow_pos (Real.cosh_pos s) 2)

/-- The profile density is at most one. -/
theorem profileDensity_le_one (s : ℝ) : profileDensity s ≤ 1 := by
  unfold profileDensity
  rw [div_le_one (pow_pos (Real.cosh_pos s) 2)]
  exact hyperbolicWeight_le s

/-- The profile density is continuous. -/
theorem continuous_profileDensity : Continuous profileDensity :=
  continuous_hyperbolicWeight.div (Real.continuous_cosh.pow 2)
    (fun s => pow_ne_zero 2 (Real.cosh_pos s).ne')

/-- The two-variable remainder kernel is integrable. -/
private theorem integrable_remainder {z : ℝ} (hz0 : 0 ≤ z) :
    Integrable (Function.uncurry fun y s : ℝ =>
      (z - y) * (hyperbolicWeight s / (cosh s + y) ^ 3))
      ((volume.restrict (Ioc 0 z)).prod (volume.restrict (Ioi 0))) := by
  have hmajor : Integrable (fun p : ℝ × ℝ => (fun _ : ℝ => z) p.1 * (cosh p.2)⁻¹)
      ((volume.restrict (Ioc 0 z)).prod (volume.restrict (Ioi 0))) :=
    (integrable_const z).mul_prod integrableOn_inv_cosh
  have hmeas : Measurable (Function.uncurry fun y s : ℝ =>
      (z - y) * (hyperbolicWeight s / (cosh s + y) ^ 3)) :=
    (measurable_const.sub measurable_fst).mul
      ((continuous_hyperbolicWeight.measurable.comp measurable_snd).div
        (((Real.continuous_cosh.measurable.comp measurable_snd).add measurable_fst).pow_const 3))
  refine Integrable.mono' hmajor hmeas.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  apply ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioi)
  rintro ⟨y, s⟩ ⟨hy, _⟩
  have hy0 : 0 ≤ y := hy.1.le
  have hy1 : 0 ≤ z - y := sub_nonneg.mpr hy.2
  have hc := Real.cosh_pos s
  have hk : 0 ≤ hyperbolicWeight s / (cosh s + y) ^ 3 :=
    div_nonneg (hyperbolicWeight_nonneg s) (by positivity)
  change ‖(z - y) * (hyperbolicWeight s / (cosh s + y) ^ 3)‖ ≤ z * (cosh s)⁻¹
  rw [Real.norm_of_nonneg (mul_nonneg hy1 hk)]
  exact mul_le_mul (by linarith) (cubic_kernel_le hy0 s) hk hz0

/-- The edge heat profile is its tangent at a right angle plus a positive transform. -/
theorem edgeProfile_eq_integral {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    PairedAreas.edgeProfile z = PairedAreas.edgeProfile 0 + 5 * z +
      ∫ s in Ioi (0 : ℝ), profileDensity s * (z ^ 2 / (cosh s + z)) := by
  have hswap := integral_integral_swap (integrable_remainder hz0)
  have hleft : (∫ y in Ioc 0 z, ∫ s in Ioi (0 : ℝ),
      (z - y) * (hyperbolicWeight s / (cosh s + y) ^ 3)) =
      (PairedAreas.edgeProfile z - PairedAreas.edgeProfile 0 - 5 * z) / 2 := by
    rw [← edgeProfile_taylor hz0 hz1, intervalIntegral.integral_of_le hz0, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
    rw [integral_const_mul, edgeCurvature_eq_integral hy.1.le (lt_of_le_of_lt hy.2 hz1)]
    ring
  have hright : (∫ s in Ioi (0 : ℝ), ∫ y in Ioc 0 z,
      (z - y) * (hyperbolicWeight s / (cosh s + y) ^ 3)) =
      (∫ s in Ioi (0 : ℝ), profileDensity s * (z ^ 2 / (cosh s + z))) / 2 := by
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
    dsimp only
    have hc := Real.cosh_pos s
    have he : (fun y : ℝ => (z - y) * (hyperbolicWeight s / (cosh s + y) ^ 3)) =
        fun y => hyperbolicWeight s * ((z - y) / (cosh s + y) ^ 3) := by
      funext y
      ring
    rw [he, integral_const_mul, ← intervalIntegral.integral_of_le hz0,
      integral_cubic_kernel hz0 hc]
    unfold profileDensity
    have hcz : cosh s + z ≠ 0 := by positivity
    field_simp
  rw [hleft, hright] at hswap
  linarith

/-- Each summand of the profile transform is integrable. -/
theorem integrableOn_shape_term {z : ℝ} (hz0 : 0 ≤ z) :
    IntegrableOn (fun s : ℝ => profileDensity s * (z ^ 3 / (cosh s + z))) (Ioi 0) := by
  have hcont : Continuous (fun s : ℝ => profileDensity s * (z ^ 3 / (cosh s + z))) := by
    refine continuous_profileDensity.mul (continuous_const.div
      (Real.continuous_cosh.add continuous_const) (fun s => ?_))
    have := Real.cosh_pos s
    positivity
  refine Integrable.mono' (integrableOn_inv_cosh.const_mul (z ^ 3)) hcont.aestronglyMeasurable
    (Eventually.of_forall (fun s => ?_))
  have hc := Real.cosh_pos s
  have hq : 0 ≤ z ^ 3 / (cosh s + z) := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (profileDensity_nonneg s) hq)]
  calc
    profileDensity s * (z ^ 3 / (cosh s + z)) ≤ 1 * (z ^ 3 / cosh s) :=
      mul_le_mul (profileDensity_le_one s)
        (div_le_div_of_nonneg_left (by positivity) hc (by linarith)) hq zero_le_one
    _ = z ^ 3 * (cosh s)⁻¹ := by rw [one_mul, div_eq_mul_inv]

/-- The angular heat profile is the profile used in the edge coefficient. -/
theorem pairFunction_eq_edgeProfile (z : ℝ) : pairFunction z = PairedAreas.edgeProfile z := by
  rw [pairFunction, EdgeHeat.edgeFunction_eq_edgeProfile, neg_neg]

/-- The shape function is a quadratic plus a positive cubic transform. -/
theorem pairShape_eq_integral {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    pairShape z = 5 * z ^ 2 +
      ∫ s in Ioi (0 : ℝ), profileDensity s * (z ^ 3 / (cosh s + z)) := by
  have h0 : PairedAreas.edgeProfile 0 = 3 * π / 2 := by
    rw [← pairFunction_eq_edgeProfile, pairFunction_zero]
  have hI : (∫ s in Ioi (0 : ℝ), profileDensity s * (z ^ 3 / (cosh s + z))) =
      z * ∫ s in Ioi (0 : ℝ), profileDensity s * (z ^ 2 / (cosh s + z)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
    dsimp only
    ring
  rw [pairShape, pairFunction_eq_edgeProfile, edgeProfile_eq_integral hz0 hz1, h0, hI]
  ring

/-- The sum of four shape values is the weighted integral of their cubic transform. -/
theorem sum_pairShape {z : Fin 4 → ℝ} (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i < 1) :
    ∑ i, pairShape (z i) = 5 * ∑ i, z i ^ 2 +
      ∫ s in Ioi (0 : ℝ), profileDensity s * transformSum z (cosh s) := by
  have hsum : (∫ s in Ioi (0 : ℝ), profileDensity s * transformSum z (cosh s)) =
      ∑ i, ∫ s in Ioi (0 : ℝ), profileDensity s * (z i ^ 3 / (cosh s + z i)) := by
    rw [← integral_finsetSum _ (fun i _ => integrableOn_shape_term (hz0 i))]
    refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
    simp only [transformSum, Finset.mul_sum]
  rw [hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => pairShape_eq_integral (hz0 i) (hz1 i))

/-- The weighted cubic transform is integrable. -/
theorem integrableOn_transform {z : Fin 4 → ℝ} (hz0 : ∀ i, 0 ≤ z i) :
    IntegrableOn (fun s : ℝ => profileDensity s * transformSum z (cosh s)) (Ioi 0) := by
  have h := integrable_finsetSum (μ := volume.restrict (Ioi (0 : ℝ))) Finset.univ
    (fun i _ => integrableOn_shape_term (hz0 i))
  refine h.congr (Eventually.of_forall (fun s => ?_))
  simp only [transformSum, Finset.mul_sum]

/-- If the sums of squares agree and one cubic transform strictly exceeds the
other on `[1,∞)`, then its sum of shape values is strictly larger. -/
theorem sum_pairShape_lt {z u : Fin 4 → ℝ} (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i < 1)
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i < 1) (hsq : ∑ i, z i ^ 2 = ∑ i, u i ^ 2)
    (h : ∀ t, 1 ≤ t → 0 < transformSum z t - transformSum u t) :
    ∑ i, pairShape (u i) < ∑ i, pairShape (z i) := by
  have hdiff : ∀ s, 0 < s → 0 < profileDensity s * transformSum z (cosh s) -
      profileDensity s * transformSum u (cosh s) := by
    intro s hs
    rw [← mul_sub]
    exact mul_pos (profileDensity_pos hs) (h _ (Real.one_le_cosh s))
  have hint := (integrableOn_transform hz0).sub (integrableOn_transform hu0)
  have hpos : 0 < ∫ s in Ioi (0 : ℝ), (profileDensity s * transformSum z (cosh s) -
      profileDensity s * transformSum u (cosh s)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => (hdiff s hs).le)) hint]
    refine lt_of_lt_of_le ?_ (measure_mono (fun s (hs : s ∈ Ioi (0 : ℝ)) =>
      ⟨(hdiff s hs).ne', hs⟩))
    rw [Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [integral_sub (integrableOn_transform hz0) (integrableOn_transform hu0)] at hpos
  rw [sum_pairShape hz0 hz1, sum_pairShape hu0 hu1, hsq]
  linarith

end HearingTetrahedra.HeatPairs
