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
import HearingTetrahedra.FourFacePaths.Split
import HearingTetrahedra.FourFacePaths.Perpendicular
import HearingTetrahedra.FourFacePaths.Billiards
import Mathlib.Analysis.Real.Sqrt
import HearingTetrahedra.SkewLines
import HearingTetrahedra.FourFacePaths.VertexExclusion
import HearingTetrahedra.CumulativeOrders.NormalsScale

/-!
# Positive dilation to comparison half-length one

A dilation is a common positive change of length units. It preserves the face openings and the
strict sector. It scales the widths, unfolded chord lengths, and common scale by the same
factor.
-/

noncomputable section

namespace HearingTetrahedra.CumulativeOrders

open TetraGram FourFacePaths Matrix WithLp SkewLines InnerProductGeometry
open scoped RealInnerProductSpace

variable {v : Face → Point} {c : ℝ}

/-- Dilate the vertices about the origin by the common length factor. -/
def dilate (c : ℝ) (v : Face → Point) : Face → Point := fun i => c • v i

/-- The based Cartesian side vectors inherit the length factor. -/
private theorem side_dilate (c : ℝ) (v : Face → Point) (i : Face) :
    side (dilate c v) i = c • side v i := by
  change ofLp (c • v i - c • v 0) = c • ofLp (v i - v 0)
  rw [← smul_sub, ofLp_smul]

/-- A cross product of two dilated vectors scales quadratically. -/
private theorem cross_dilate (c : ℝ) (a b : Fin 3 → ℝ) :
    (c • a) ⨯₃ (c • b) = c ^ 2 • (a ⨯₃ b) := by
  rw [LinearMap.map_smul₂, map_smul, smul_smul, sq]

/-- The cofactor normals scale quadratically. -/
theorem normal_dilate (c : ℝ) (v : Face → Point) (i : Face) :
    normal (dilate c v) i = c ^ 2 • normal v i := by
  rw [normal, normal, ← toLp_smul]
  congr 1
  fin_cases i
  · change faceCross (dilate c v) 0 = c ^ 2 • faceCross v 0
    rw [faceCross_zero, faceCross_zero]
    change -(ofLp (c • v 2 - c • v 1) ⨯₃ ofLp (c • v 3 - c • v 1)) = _
    rw [← smul_sub, ← smul_sub, ofLp_smul, ofLp_smul, cross_dilate, smul_neg]
  · change side (dilate c v) 2 ⨯₃ side (dilate c v) 3 = c ^ 2 • (side v 2 ⨯₃ side v 3)
    rw [side_dilate, side_dilate, cross_dilate]
  · change side (dilate c v) 3 ⨯₃ side (dilate c v) 1 = c ^ 2 • (side v 3 ⨯₃ side v 1)
    rw [side_dilate, side_dilate, cross_dilate]
  · change side (dilate c v) 1 ⨯₃ side (dilate c v) 2 = c ^ 2 • (side v 1 ⨯₃ side v 2)
    rw [side_dilate, side_dilate, cross_dilate]

/-- The oriented volume changes by the cube of the length factor. -/
theorem signedContent_dilate (c : ℝ) (v : Face → Point) :
    signedContent (dilate c v) = c ^ 3 * signedContent v := by
  simp only [signedContent, side_dilate, tripleProduct_smul]

/-- A positive dilation preserves affine independence. -/
theorem dilate_independent (hc : 0 < c) (hv : AffineIndependent ℝ v) :
    AffineIndependent ℝ (dilate c v) := by
  rw [← signedContent_ne_zero_iff, signedContent_dilate]
  exact mul_ne_zero (pow_ne_zero _ hc.ne') (signedContent_ne_zero v hv)

/-- A positive dilation preserves the dihedral angles. -/
theorem dihedral_dilate (hc : 0 < c) (i j : Face) :
    dihedral (dilate c v) i j = dihedral v i j := by
  rw [dihedral, dihedral, normal_dilate, normal_dilate,
    angle_smul_left_of_pos _ _ (sq_pos_of_pos hc), angle_smul_right_of_pos _ _ (sq_pos_of_pos hc)]

/-- Barycentric gradients change by the inverse of the length factor. -/
theorem grad_dilate (hc : 0 < c) (i : Face) : grad (dilate c v) i = c⁻¹ • grad v i := by
  rw [grad, grad, signedContent_dilate, normal_dilate, smul_smul, smul_smul, mul_inv]
  congr 1
  field_simp [hc.ne']

/-- The surface area of each face scales quadratically. -/
theorem faceArea_dilate (c : ℝ) (i : Face) : faceArea (dilate c v) i = c ^ 2 * faceArea v i := by
  rw [faceArea, faceArea, normal_dilate, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c),
    mul_div_assoc]

/-- The product of the four face areas scales by the eighth power. -/
theorem faceAreaProduct_dilate (c : ℝ) : faceAreaProduct (dilate c v) = c ^ 8 * faceAreaProduct v := by
  simp only [faceAreaProduct, Fin.prod_univ_four, faceArea_dilate c]
  ring

/-- The volume of the tetrahedron scales by the cube of the length factor. -/
theorem volume_dilate (hc : 0 < c) : volume (dilate c v) = c ^ 3 * volume v := by
  rw [volume, volume, signedContent_dilate, abs_mul, abs_of_pos (pow_pos hc _), mul_div_assoc]

/-- The common scale from the volume and area product scales as a length. -/
theorem heatScale_dilate (hc : 0 < c) : heatScale (dilate c v) = c * heatScale v := by
  rw [heatScale, heatScale, volume_dilate hc, faceAreaProduct_dilate c]
  rw [show (3 * (c ^ 3 * volume v)) ^ 4 = c ^ 11 * (c * (3 * volume v) ^ 4) by ring,
    show 6 * (c ^ 3 * volume v) * (c ^ 8 * faceAreaProduct v) =
      c ^ 11 * (6 * volume v * faceAreaProduct v) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hc.ne'), mul_div_assoc]

namespace ExcursionChord

variable {h i j k : Face}

end ExcursionChord
end HearingTetrahedra.CumulativeOrders
