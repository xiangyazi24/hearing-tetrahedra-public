import HearingTetrahedra.Wave.ImageEvaluation.ContactGroup
import HearingTetrahedra.Wave.ImageEvaluation.GroupGap
import HearingTetrahedra.Wave.RowEvaluation.GapOperator

/-!
# Reflection groups at the points of a ray

A chart at a point is a finite reflection group that fixes the point and whose placed chamber agrees
with the tetrahedron near the point.
-/

noncomputable section

open Set TopologicalSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.LocalModel HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

/-- The group `I` with the chamber `U`, placed by `e`, describes the tetrahedron near the point `x`:
its elements fix the point, and the placed chamber agrees with the tetrahedron off all faces that
do not contain the point. -/
structure ChartAt (v : Fin 4 → Point) (x : Point) (I : ImageGroup) (U : Opens Point)
    (e : Point ≃ᵃⁱ[ℝ] Point) : Prop where
  /-- The chamber is a fundamental domain whose walls are mirrors. -/
  isChamber : IsChamber I U
  /-- The placed chamber agrees with the tetrahedron. -/
  agree : (tetrahedronInterior v : Set Point) ∩ offFaces v (contactFaces v x) =
    e ⁻¹' I.chamber ∩ offFaces v (contactFaces v x)
  /-- The group fixes the point. -/
  fixes : ∀ g, I.action g (e x) = e x
  /-- The placed motions are the products of the mirrors of the faces that contain the point. -/
  motions : ∀ M, M ∈ contactGroup v (contactFaces v x) ↔ ∃ g, imageMotion I e g = M

/-- Near the point `x` the tetrahedron is described by a reflection group. -/
def HasChart (v : Fin 4 → Point) (x : Point) : Prop := ∃ I U e, ChartAt v x I U e

end HearingTetrahedra.Wave.ImageEvaluation
