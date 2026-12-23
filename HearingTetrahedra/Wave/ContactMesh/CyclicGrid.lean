import HearingTetrahedra.Wave.ForbiddenArc.GridToRay
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Cyclic grids and forbidden tuples

A physical grid construction carries the compact grid, periodic position paths, retained
tuples, and variable-radius local readings.  Once this construction is built, absence of
normalized covariant rays on the retained compact set directly supplies a deleted depth and a
positive margin.
-/

noncomputable section

namespace HearingTetrahedra.Wave.ContactMesh

open CompressedRays TetraGram FourFacePaths
open ForbiddenArc
open Set
open scoped BigOperators

/-- The cumulative retained time at one position in cyclic order. -/
def retainedTime {m : ℕ} (t : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j < i), t j

end HearingTetrahedra.Wave.ContactMesh
