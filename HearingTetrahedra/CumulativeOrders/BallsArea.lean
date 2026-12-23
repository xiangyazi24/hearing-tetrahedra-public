import HearingTetrahedra.CumulativeOrders.BallsPhysical
import HearingTetrahedra.CumulativeOrders.NormalsScale
import HearingTetrahedra.FourFacePaths.Split
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import HearingTetrahedra.TetraGram
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Finset.Sort
import HearingTetrahedra.FourFacePaths.Contacts
import Mathlib.Data.List.Induction
import HearingTetrahedra.FourFacePaths.Perpendicular
import HearingTetrahedra.FourFacePaths.Billiards
import HearingTetrahedra.CumulativeOrders.BallsOrder
import HearingTetrahedra.AreaNormals.OpenFeet

/-!
# The area-normal and gradient-normal cumulative orders

The strict maximizing order is defined by the outward area normals. The comparison of openings uses the
positively scaled outward gradients.
-/

noncomputable section

namespace HearingTetrahedra.CumulativeOrders

open TetraGram FourFacePaths SkewLines Matrix WithLp Real
open scoped BigOperators

/-- An outward gradient is its physical outward area vector divided by
three times the positive volume. -/
theorem outwardGradient_eq_outwardArea (v : Face → Point) (hv : AffineIndependent ℝ v)
    (i : Face) :
    outwardGradient v i = (3 * volume v)⁻¹ • AreaNormals.outwardAreaVector v i := by
  have hd := signedContent_ne_zero v hv
  rw [outwardGradient_eq_areaVector, AreaNormals.outwardAreaVector, volume]
  rcases lt_or_gt_of_ne hd with hn | hp
  · rw [if_neg hn.not_gt, abs_of_neg hn]
    congr 1
    field_simp [hd]
    ring
  · rw [if_pos hp, abs_of_pos hp, smul_neg, ← neg_smul]
    congr 1
    field_simp [hd]
    ring

/-- A positive dilation multiplies the minimum enclosing radius by its scale. -/
theorem MinimumRadius.smul_pos {ι : Type*} {P : ι → Point} {r c : ℝ}
    (h : MinimumRadius P r) (hc : 0 < c) :
    MinimumRadius (fun i => c • P i) (c * r) := by
  obtain ⟨O, hO⟩ := h.1
  refine ⟨⟨c • O, fun i => ?_⟩, fun C s hC => ?_⟩
  · change ‖c • P i - c • O‖ ≤ c * r
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hO i) hc.le
  · rw [mul_comm c r]
    apply (le_div_iff₀ hc).mp
    apply h.2 (c⁻¹ • C) (s / c)
    intro i
    have hi := hC i
    have hE : c • (P i - c⁻¹ • C) = c • P i - C := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    change ‖c • P i - C‖ ≤ s at hi
    rw [← hE, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at hi
    exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hi)

end HearingTetrahedra.CumulativeOrders
