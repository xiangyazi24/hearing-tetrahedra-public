import HearingTetrahedra.FourFacePaths.Polygon

/-!
# Boundary contacts of a closed generalized billiard

Contact with all faces and the adjacency rules follow from the behavior of the flights at their
endpoints.
-/

noncomputable section

namespace HearingTetrahedra.FourFacePaths

open TetraGram
open scoped RealInnerProductSpace

/-- The unit velocity on a nonzero flight from `x` to `y`. -/
def unitFlight (x y : Point) : Point := NormedSpace.normalize (y - x)

/-- A flight between distinct contacts has unit velocity. -/
theorem norm_unitFlight {x y : Point} (hxy : x ≠ y) : ‖unitFlight x y‖ = 1 :=
  NormedSpace.norm_normalize (sub_ne_zero.mpr hxy.symm)

/-- A cyclic list of boundary contacts with nonzero legs satisfies the generalized billiard law
when every open-face contact is transverse and every turn preserves tangential velocity along
its contact stratum. The predecessor of the first contact in a rotation is its last contact. -/
structure ClosedBrokenRay (v : Face → Point) (p : List Point) : Prop where
  /-- There are at least two contacts. -/
  length_ge_two : 2 ≤ p.length
  /-- All contacts lie in the closed tetrahedron. -/
  inside : ∀ x ∈ p, Inside v x
  /-- Each contact is contained in at least one face. -/
  boundary : ∀ x ∈ p, (faces v x).Nonempty
  /-- The consecutive contacts at the start of any rotation are distinct. -/
  leg_ne : ∀ {x y : Point} {l : List Point}, p.IsRotated (x :: y :: l) → x ≠ y
  /-- Both flights at an open-face contact are transverse to its face. -/
  transverse : ∀ {x y : Point} {l : List Point}, p.IsRotated (x :: y :: l) →
    ∀ i, faces v x = {i} →
      ⟪grad v i, unitFlight ((y :: l).getLast (by simp)) x⟫ ≠ 0 ∧
      ⟪grad v i, unitFlight x y⟫ ≠ 0
  /-- The projections of the incoming and outgoing velocities agree on every tangent vector. -/
  stationary : ∀ {x y : Point} {l : List Point}, p.IsRotated (x :: y :: l) →
    ∀ w : Point, (∀ i ∈ faces v x, ⟪grad v i, w⟫ = 0) →
      ⟪w, unitFlight ((y :: l).getLast (by simp)) x⟫ = ⟪w, unitFlight x y⟫

variable {v : Face → Point} {p : List Point}

end HearingTetrahedra.FourFacePaths
