/-
The proof of `rectangleBoundary_congr` is adapted from the Arda development of Peter W. Murphy,
https://github.com/DrMurphyIsIn/Arda, files RHInBoxAnalytic.lean and DiffractionCore.lean in
telperion/examples/zeta_zero_localization/lean.
It is licensed under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
Changes: the argument that the sides avoid the pole is stated for two functions that agree
away from it.
-/
import HearingTetrahedra.EdgeHeat.NegativePowers
import HearingTetrahedra.EdgeHeat.Pole

/-!
# The cubic pole formula on a rectangle

The angle-contour calculation evaluates the boundary integral of `f(z)/(z-c)³`
from the exact cubic expansion. Negative powers telescope, the inverse term is
`2πi` times the second slope, and the entire remainder has zero boundary integral.
-/

noncomputable section

namespace HearingTetrahedra.EdgeHeat

open Complex MeasureTheory Real
open scoped Topology Interval

/-- A rectangle boundary integral depends only on values away from its pole. -/
theorem rectangleBoundary_congr (sigma0 sigma1 T0 T1 : ℝ) (rho : ℂ)
    (hre0 : sigma0 < rho.re) (hre1 : rho.re < sigma1)
    (him0 : T0 < rho.im) (him1 : rho.im < T1) {f g : ℂ → ℂ}
    (h : ∀ z, z - rho ≠ 0 → f z = g z) :
    rectangleBoundary sigma0 sigma1 T0 T1 f = rectangleBoundary sigma0 sigma1 T0 T1 g := by
  have hne_h : ∀ (c : ℝ), c ≠ rho.im → ∀ x : ℝ, (x : ℂ) + c * I - rho ≠ 0 := by
    intro c hc x hz
    apply hc
    have hi := congrArg Complex.im hz
    simpa [sub_eq_zero] using hi
  have hne_v : ∀ (c : ℝ), c ≠ rho.re → ∀ y : ℝ, (c : ℂ) + y * I - rho ≠ 0 := by
    intro c hc y hz
    apply hc
    have hr := congrArg Complex.re hz
    simpa [sub_eq_zero] using hr
  have hbot : (∫ x in sigma0..sigma1, f (x + (T0 : ℂ) * I)) =
      ∫ x in sigma0..sigma1, g (x + (T0 : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact h _ (hne_h T0 (ne_of_lt him0) x)
  have htop : (∫ x in sigma0..sigma1, f (x + (T1 : ℂ) * I)) =
      ∫ x in sigma0..sigma1, g (x + (T1 : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact h _ (hne_h T1 (ne_of_gt him1) x)
  have hright : (∫ y in T0..T1, f ((sigma1 : ℂ) + y * I)) =
      ∫ y in T0..T1, g ((sigma1 : ℂ) + y * I) := by
    apply intervalIntegral.integral_congr
    intro y _
    exact h _ (hne_v sigma1 (ne_of_gt hre1) y)
  have hleft : (∫ y in T0..T1, f ((sigma0 : ℂ) + y * I)) =
      ∫ y in T0..T1, g ((sigma0 : ℂ) + y * I) := by
    apply intervalIntegral.integral_congr
    intro y _
    exact h _ (hne_v sigma0 (ne_of_lt hre0) y)
  unfold rectangleBoundary
  rw [hbot, htop, hright, hleft]

/-- The cubic remainder is holomorphic wherever the original function is holomorphic. -/
theorem differentiableOn_cubicRemainder {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} {a : ℂ}
    (ha : a ∈ U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (cubicRemainder f a) U := by
  exact differentiableOn_dslope_of_isOpen hU ha
    (differentiableOn_dslope_of_isOpen hU ha (differentiableOn_dslope_of_isOpen hU ha hf))

/-- The cubic remainder has zero boundary integral on a rectangle in its holomorphic domain. -/
theorem rectangleBoundary_cubicRemainder_on {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} {a : ℂ}
    (ha : a ∈ U) (hf : DifferentiableOn ℂ f U) (sigma0 sigma1 T0 T1 : ℝ)
    (hsig : sigma0 ≤ sigma1) (hT : T0 ≤ T1)
    (hsub : (Set.Icc sigma0 sigma1 ×ℂ Set.Icc T0 T1) ⊆ U) :
    rectangleBoundary sigma0 sigma1 T0 T1 (cubicRemainder f a) = 0 :=
  rectangleBoundary_eq_zero_of_differentiableOn sigma0 sigma1 T0 T1 hsig hT _
    ((differentiableOn_cubicRemainder hU ha hf).mono hsub)

/-- The cubic pole formula on a rectangle. -/
theorem rectangleBoundary_cubic (sigma0 sigma1 T0 T1 : ℝ) (rho : ℂ) {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hrho : rho ∈ U) (hf : DifferentiableOn ℂ f U)
    (hsub : (Set.Icc sigma0 sigma1 ×ℂ Set.Icc T0 T1) ⊆ U)
    (hre0 : sigma0 < rho.re) (hre1 : rho.re < sigma1)
    (him0 : T0 < rho.im) (him1 : rho.im < T1) :
    rectangleBoundary sigma0 sigma1 T0 T1 (fun z => f z / (z - rho) ^ 3) =
      2 * π * I * secondSlope f rho := by
  have hσ : sigma0 ≤ sigma1 := le_of_lt (lt_trans hre0 hre1)
  have hT : T0 ≤ T1 := le_of_lt (lt_trans him0 him1)
  have he : ∀ z, z - rho ≠ 0 → f z / (z - rho) ^ 3 =
      f rho * (z - rho) ^ (-3 : ℤ) + dslope f rho rho * (z - rho) ^ (-2 : ℤ) +
        secondSlope f rho * (z - rho)⁻¹ + cubicRemainder f rho z := by
    intro z hz
    rw [cubic_expansion f rho z]
    simp only [zpow_neg]
    field_simp [hz]
  rw [rectangleBoundary_congr sigma0 sigma1 T0 T1 rho hre0 hre1 him0 him1 he]
  have h3 := rectangleBoundary_zpow_neg sigma0 sigma1 T0 T1 rho 3 hre0 hre1 him0 him1 (by norm_num)
  have h2 := rectangleBoundary_zpow_neg sigma0 sigma1 T0 T1 rho 2 hre0 hre1 him0 him1 (by norm_num)
  have hi := rectangleBoundary_inv sigma0 sigma1 T0 T1 rho hre0 hre1 him0 him1
  have hr0 := rectangleBoundary_cubicRemainder_on hU hrho hf sigma0 sigma1 T0 T1 hσ hT hsub
  have hi3 := (rectangleBoundaryIntegrable_zpow sigma0 sigma1 T0 T1 rho (-3 : ℤ)
    hre0 hre1 him0 him1).const_mul (f rho)
  have hi2 := (rectangleBoundaryIntegrable_zpow sigma0 sigma1 T0 T1 rho (-2 : ℤ)
    hre0 hre1 him0 him1).const_mul (dslope f rho rho)
  have hi1 : RectangleBoundaryIntegrable sigma0 sigma1 T0 T1
      (fun z => secondSlope f rho * (z - rho)⁻¹) := by
    simpa only [zpow_neg_one] using (rectangleBoundaryIntegrable_zpow sigma0 sigma1 T0 T1 rho
      (-1 : ℤ) hre0 hre1 him0 him1).const_mul (secondSlope f rho)
  have hir := RectangleBoundaryIntegrable.of_continuousOn (sigma0 := sigma0) (sigma1 := sigma1)
    (T0 := T0) (T1 := T1) hσ hT (differentiableOn_cubicRemainder hU hrho hf).continuousOn hsub
  rw [rectangleBoundary_add sigma0 sigma1 T0 T1 ((hi3.add hi2).add hi1) hir,
    rectangleBoundary_add sigma0 sigma1 T0 T1 (hi3.add hi2) hi1,
    rectangleBoundary_add sigma0 sigma1 T0 T1 hi3 hi2,
    rectangleBoundary_const_mul, rectangleBoundary_const_mul, rectangleBoundary_const_mul,
    h3, h2, hi, hr0]
  ring

end HearingTetrahedra.EdgeHeat
