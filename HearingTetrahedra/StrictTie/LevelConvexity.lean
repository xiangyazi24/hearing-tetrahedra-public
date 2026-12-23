import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convex.Deriv

/-!
# The inverse for the type `interior 2`: the second derivative of the level function

`R₀''(x) = -2 + 2U/x³ + 2B/(1-x)³` on (0,1); for `U, B > 0` it is strictly convex (its own
second derivative `24U/x⁵ + 24B/(1-x)⁵` is positive).
-/

namespace HearingTetrahedra.StrictTie

open Filter
open scoped Topology

/-- Pointwise first derivative of `R₀''(x) = -2 + 2U/x³ + 2B/(1-x)³`. -/
private lemma aux_hasDerivAt (U B y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => -2 + 2 * U / y ^ 3 + 2 * B / (1 - y) ^ 3)
      (-6 * U / y ^ 4 + 6 * B / (1 - y) ^ 4) y := by
  have hy0 : y ≠ 0 := ne_of_gt hy.1
  have hy1 : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_of_lt hy.2))
  have h1 : HasDerivAt (fun y : ℝ => 2 * U / y ^ 3) (-6 * U / y ^ 4) y := by
    have h := HasDerivAt.div (hasDerivAt_const (x := y) (c := 2 * U)) (hasDerivAt_pow 3 y) (pow_ne_zero 3 hy0)
    refine HasDerivAt.congr_deriv h ?_
    field_simp
    ring
  have h2 : HasDerivAt (fun y : ℝ => 2 * B / (1 - y) ^ 3) (6 * B / (1 - y) ^ 4) y := by
    have hinner : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := by
      exact HasDerivAt.const_sub 1 (hasDerivAt_id' (x := y))
    have hcube : HasDerivAt (fun y : ℝ => (1 - y) ^ 3) (-3 * (1 - y) ^ 2) y := by
      have h := HasDerivAt.pow hinner 3
      refine HasDerivAt.congr_deriv h ?_
      ring
    have h := HasDerivAt.div (hasDerivAt_const (x := y) (c := 2 * B)) hcube (pow_ne_zero 3 hy1)
    refine HasDerivAt.congr_deriv h ?_
    field_simp
    ring
  have hsum : HasDerivAt (fun y : ℝ => -2 + 2 * U / y ^ 3 + 2 * B / (1 - y) ^ 3)
      (0 + (-6 * U / y ^ 4) + 6 * B / (1 - y) ^ 4) y :=
    HasDerivAt.add (HasDerivAt.add (hasDerivAt_const (x := y) (c := (-2 : ℝ))) h1) h2
  refine HasDerivAt.congr_deriv hsum ?_
  ring

/-- The second derivative of `R₀''(x) = -2 + 2U/x³ + 2B/(1-x)³` on (0,1). -/
private lemma aux_deriv2 (U B x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv^[2] (fun y : ℝ => -2 + 2 * U / y ^ 3 + 2 * B / (1 - y) ^ 3) x
      = 24 * U / x ^ 5 + 24 * B / (1 - x) ^ 5 := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_of_lt hx.2))
  have hderiv : ∀ᶠ y in 𝓝 x, HasDerivAt (fun y : ℝ => -2 + 2 * U / y ^ 3 + 2 * B / (1 - y) ^ 3)
      (-6 * U / y ^ 4 + 6 * B / (1 - y) ^ 4) y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact aux_hasDerivAt U B y hy
  have heq : deriv (fun y : ℝ => -2 + 2 * U / y ^ 3 + 2 * B / (1 - y) ^ 3) =ᶠ[𝓝 x]
      (fun y : ℝ => -6 * U / y ^ 4 + 6 * B / (1 - y) ^ 4) := by
    filter_upwards [hderiv] with y hy
    exact hy.deriv
  change deriv (deriv (fun y : ℝ => -2 + 2 * U / y ^ 3 + 2 * B / (1 - y) ^ 3)) x = _
  rw [heq.deriv_eq]
  have hg : HasDerivAt (fun y : ℝ => -6 * U / y ^ 4 + 6 * B / (1 - y) ^ 4)
      (24 * U / x ^ 5 + 24 * B / (1 - x) ^ 5) x := by
    have h1 : HasDerivAt (fun y : ℝ => -6 * U / y ^ 4) (24 * U / x ^ 5) x := by
      have h := HasDerivAt.div (hasDerivAt_const (x := x) (c := -6 * U)) (hasDerivAt_pow 4 x) (pow_ne_zero 4 hx0)
      refine HasDerivAt.congr_deriv h ?_
      field_simp
      ring
    have h2 : HasDerivAt (fun y : ℝ => 6 * B / (1 - y) ^ 4) (24 * B / (1 - x) ^ 5) x := by
      have hinner : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        exact HasDerivAt.const_sub 1 (hasDerivAt_id' (x := x))
      have h4 : HasDerivAt (fun y : ℝ => (1 - y) ^ 4) (-4 * (1 - x) ^ 3) x := by
        have h := HasDerivAt.pow hinner 4
        refine HasDerivAt.congr_deriv h ?_
        ring
      have h := HasDerivAt.div (hasDerivAt_const (x := x) (c := 6 * B)) h4 (pow_ne_zero 4 hx1)
      refine HasDerivAt.congr_deriv h ?_
      field_simp
      ring
    exact HasDerivAt.add h1 h2
  exact hg.deriv

/-- `R₀''` is strictly convex on (0,1) when `U, B > 0`. -/
theorem level_deriv2_strictConvex (U B : ℝ) (hU : 0 < U) (hB : 0 < B) :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun x : ℝ => -2 + 2 * U / x ^ 3 + 2 * B / (1 - x) ^ 3) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 1) ?_ ?_
  · have hdiff : DifferentiableOn ℝ (fun x : ℝ => -2 + 2 * U / x ^ 3 + 2 * B / (1 - x) ^ 3)
        (Set.Ioo (0 : ℝ) 1) :=
      fun x hx => (aux_hasDerivAt U B x hx).differentiableAt.differentiableWithinAt
    exact hdiff.continuousOn
  · intro x hx
    rw [interior_Ioo] at hx
    rw [aux_deriv2 U B x hx]
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    positivity

end HearingTetrahedra.StrictTie
