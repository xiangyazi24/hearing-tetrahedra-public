import HearingTetrahedra.FourFacePaths.Perpendicular
import HearingTetrahedra.FourFacePaths.Billiards
import HearingTetrahedra.FourFacePaths.Contacts
import HearingTetrahedra.FourFacePaths.Path
import HearingTetrahedra.FourFacePaths.Segments

/-!
# Rigidity at twice the width

The four-face bound is applied on both sides of a cut. Straightness is a statement about both
entire traces. For lists of boundary contacts with nonzero flights, equality also determines the
list itself, up to cyclic order.
-/

noncomputable section

namespace HearingTetrahedra.FourFacePaths

open TetraGram

variable {v : Face → Point} {p : List Point} {x y : Point} {l r : List Point}

/-- At equality in the four-face inequality the feet are on opposite
open edges, the trace is their common perpendicular, and its interior
has strictly positive barycentric coordinates. -/
theorem fourFacePath_rigid (hv : AffineIndependent ℝ v) (hs : Sector v)
    (hall : Visits v x l y) (heq : chainLen x l y = width v) :
    OppositeFeet v x y ∧ trace x l y = segment ℝ x y ∧
      ∀ z ∈ openSegment ℝ x y, ∀ i : Face, 0 < bary v i z := by
  obtain ⟨hp, ho, hd, _⟩ := fourFacePath_eq hv hs hall heq
  have hf := opposite_feet hv hs hp ho hd
  exact ⟨hf, fourFacePath_straight hv hs hf.inside_left hf.inside_right hall heq⟩

end HearingTetrahedra.FourFacePaths
