import Mathlib.Data.List.Rotate
import HearingTetrahedra.FourFacePaths.Width

/-!
# Polygonal arcs and cyclic length

An arc is specified by its endpoints and its ordered list of intermediate points. A closed
polygon lists each contact once per occurrence, without repeating the initial point at the end.
Cuts include their endpoints in both arcs.
-/

noncomputable section

namespace HearingTetrahedra.FourFacePaths

open TetraGram

/-- Membership in the closed tetrahedron in barycentric coordinates. -/
def Inside (v : Face → Point) (x : Point) : Prop := ∀ i, 0 ≤ bary v i x

/-- The faces incident to a point of the tetrahedron, with an empty set
for an interior point. -/
def faces (v : Face → Point) (x : Point) : Finset Face := by
  classical
  exact Finset.univ.filter fun i => bary v i x = 0

/-- Face incidence is the vanishing of the opposite coordinate. -/
@[simp] theorem mem_faces {v : Face → Point} {x : Point} {i : Face} :
    i ∈ faces v x ↔ bary v i x = 0 := by
  classical
  simp only [faces, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every face contains at least one of the marked points, endpoints included.
A straight leg inside the tetrahedron can only meet a face at an endpoint
or by lying in that face. -/
def Visits (v : Face → Point) (x : Point) (l : List Point) (y : Point) : Prop :=
  ∀ i : Face, i ∈ faces v x ∨ (∃ z ∈ l, i ∈ faces v z) ∨ i ∈ faces v y

/-- The length from the first endpoint through the intermediate points
to the last endpoint, with all subdivisions retained. -/
def chainLen (x : Point) : List Point → Point → ℝ
  | [], y => dist x y
  | z :: l, y => dist x z + chainLen z l y

/-- Length adds at a marked point. -/
theorem chainLen_append (x : Point) (l : List Point) (z : Point) (r : List Point) (y : Point) :
    chainLen x (l ++ z :: r) y = chainLen x l z + chainLen z r y := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, chainLen, ih, chainLen, add_assoc]

/-- Reading a polygonal arc backwards preserves its length. -/
theorem chainLen_reverse (x : Point) (l : List Point) (y : Point) :
    chainLen y l.reverse x = chainLen x l y := by
  induction l generalizing x with
  | nil => exact dist_comm _ _
  | cons a l ih =>
    rw [List.reverse_cons, chainLen_append, ih, chainLen, chainLen, dist_comm a x, add_comm]

/-- The endpoint distance is bounded by the length of the whole chain. -/
theorem dist_le_chainLen (x : Point) (l : List Point) (y : Point) :
    dist x y ≤ chainLen x l y := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons a l ih =>
    exact (dist_triangle x a y).trans (add_le_add (le_refl (dist x a)) (ih a))

end HearingTetrahedra.FourFacePaths
