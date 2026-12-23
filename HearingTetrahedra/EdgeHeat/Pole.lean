import HearingTetrahedra.EdgeHeat.Rectangle
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Cubic expansions by derivative slopes

The pole calculation for the angle-contour edge heat function uses the exact
cubic expansion of a function at a point. Iterated `dslope` factors provide the
coefficients and the entire remainder without a power-series limit.
-/

noncomputable section

namespace HearingTetrahedra.EdgeHeat

/-- The second derivative slope of `f` at `a`. -/
def secondSlope (f : ℂ → ℂ) (a : ℂ) : ℂ := dslope (dslope f a) a a

/-- The entire cubic remainder in the second-slope expansion. -/
def cubicRemainder (f : ℂ → ℂ) (a : ℂ) (z : ℂ) : ℂ := dslope (dslope (dslope f a) a) a z

/-- Every function has an exact cubic expansion with three derivative-slope factors. -/
theorem cubic_expansion (f : ℂ → ℂ) (a z : ℂ) :
    f z = f a + (z - a) * dslope f a a + (z - a) ^ 2 * secondSlope f a +
      (z - a) ^ 3 * cubicRemainder f a z := by
  by_cases h : z = a
  · subst z
    simp [secondSlope, cubicRemainder]
  · simp only [cubicRemainder, secondSlope, dslope_of_ne _ h, slope, smul_eq_mul, vsub_eq_sub]
    field_simp [sub_ne_zero.mpr h]
    ring

/-- The second slope is half the second iterated derivative. -/
theorem secondSlope_eq_half_iteratedDeriv_two {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    secondSlope f a = iteratedDeriv 2 f a / 2 := by
  rw [secondSlope, dslope_same]
  have hds : DifferentiableOn ℂ (dslope f a) Set.univ :=
    (Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ a))).mpr hf.differentiableOn
  have h1 := Complex.differentiable_on_off_countable_deriv_eq_smul_circleIntegral
    (R := 1) (c := a) (f := dslope f a) (s := (∅ : Set ℂ)) (by norm_num)
    Set.countable_empty (hds.continuousOn.mono (Set.subset_univ _))
    (fun z _ => hds.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z)))
  have h2 := Complex.circleIntegral_one_div_sub_center_pow_smul_of_differentiable_on_off_countable
    (R := 1) (c := a) (f := f) (by norm_num) 2 Set.countable_empty
    (hf.continuous.continuousOn.mono (Set.subset_univ _)) (fun z _ => hf z)
  have heq : (∮ z in C(a, 1), (1 / (z - a) ^ 2) • dslope f a z) =
      ∮ z in C(a, 1), (1 / (z - a) ^ 3) • (f z - f a) := by
    apply circleIntegral.integral_congr (by norm_num)
    intro z hz
    have hzne : z ≠ a :=
      Metric.sphere_disjoint_ball.ne_of_mem hz (Metric.mem_ball_self (by norm_num))
    dsimp only
    rw [dslope_of_ne _ hzne, slope, vsub_eq_sub, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    congr 1
    rw [one_div, one_div, ← mul_inv, ← pow_succ]
  have hsub : (∮ z in C(a, 1), (1 / (z - a) ^ 3) • (f z - f a)) =
      ∮ z in C(a, 1), (1 / (z - a) ^ 3) • f z := by
    have hpow3 : ContinuousOn (fun z : ℂ => 1 / (z - a) ^ 3) (Metric.sphere a 1) := by
      refine ContinuousOn.div continuousOn_const ((continuousOn_id.sub continuousOn_const).pow 3) ?_
      intro z hz
      exact pow_ne_zero 3 (sub_ne_zero.mpr
        (Metric.sphere_disjoint_ball.ne_of_mem hz (Metric.mem_ball_self (by norm_num))))
    have hF : CircleIntegrable (fun z : ℂ => (1 / (z - a) ^ 3) • f z) a 1 := by
      exact (hpow3.smul (hf.continuous.continuousOn.mono (Set.subset_univ _))).circleIntegrable
        (by norm_num)
    have hFA : CircleIntegrable (fun z : ℂ => (1 / (z - a) ^ 3) • f a) a 1 := by
      exact (hpow3.smul continuousOn_const).circleIntegrable (by norm_num)
    have hcongr : (∮ z in C(a, 1), (1 / (z - a) ^ 3) • (f z - f a)) =
        ∮ z in C(a, 1), ((1 / (z - a) ^ 3) • f z - (1 / (z - a) ^ 3) • f a) := by
      apply circleIntegral.integral_congr (by norm_num)
      intro z _
      exact smul_sub _ _ _
    have hA : (∮ z in C(a, 1), (1 / (z - a) ^ 3) • f a) = 0 := by
      have hpow : (∮ z in C(a, 1), (1 / (z - a) ^ 3) • f a) =
          ∮ z in C(a, 1), f a * (z - a) ^ (-3 : ℤ) := by
        apply circleIntegral.integral_congr (by norm_num)
        intro z _
        change 1 / (z - a) ^ 3 * f a = f a * (z - a) ^ (-3 : ℤ)
        rw [zpow_neg, zpow_ofNat, one_div, mul_comm]
      rw [hpow, circleIntegral.integral_const_mul,
        circleIntegral.integral_sub_zpow_of_ne (by decide : (-3 : ℤ) ≠ -1) a a 1]
      simp
    rw [hcongr, circleIntegral.integral_sub hF hFA, hA]
    simp
  rw [heq, hsub, h2] at h1
  simp only [smul_eq_mul] at h1
  norm_num [Nat.factorial] at h1
  field_simp [Complex.two_pi_I_ne_zero] at h1
  linear_combination -h1 / 2

end HearingTetrahedra.EdgeHeat
