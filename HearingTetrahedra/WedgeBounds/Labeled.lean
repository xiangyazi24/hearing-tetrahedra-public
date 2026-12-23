import HearingTetrahedra.FourFacePaths.Contacts
import HearingTetrahedra.WedgeBounds.Dihedral
import HearingTetrahedra.WedgeBounds.FaceSection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Real.Basic

/-!
# Wedge inequalities for labeled tetrahedra

The angle at an edge is usually denoted by its endpoints. The arguments of `TetraGram.dihedral`
are the indices of the two faces meeting there, hence the opposite labels.
-/

noncomputable section

namespace HearingTetrahedra.WedgeBounds

open TetraGram Real

/-- Two ordered edges use all four labels of the tetrahedron. -/
abbrev OppositeEdges (i k h j : Face) : Prop := FourFacePaths.Four i k h j

variable {i k h j : Face} {v : Face → Point} {x y P : Point}

/-- The normal section at an edge of a tetrahedron has independent boundary rays. -/
theorem OppositeEdges.regular (e : OppositeEdges i k h j) (hv : AffineIndependent ℝ v) :
    RegularSection (v i) (v k) (v h) (v j) :=
  section_regular v hv i k h j e.ac e.ad e.bc e.bd e.cd

/-- Opposite edges have nonparallel directions. -/
theorem OppositeEdges.nonparallel (e : OppositeEdges i k h j) (hv : AffineIndependent ℝ v) :
    transverse (v k - v i) (v j - v h) ≠ 0 := by
  rw [show v j - v h = (v j - v i) - (v h - v i) by abel, map_sub, sub_ne_zero]
  simpa only [sectionPoint, one_smul] using (e.regular hv).2 1

end HearingTetrahedra.WedgeBounds
