import Mathlib.Data.List.Rotate
import HearingTetrahedra.TetraGram.Areas
import Mathlib.Data.Fintype.Card

/-!
# Contact words of a tetrahedron

Each visit to an edge is counted separately. A letter lists the faces through the contact. The
adjacency conditions are cyclic, including the closing leg.
-/

namespace HearingTetrahedra.FourFacePaths

open TetraGram

/-- A mark records exactly the faces incident to one contact. -/
abbrev Mark := Finset Face

/-- Four distinct face labels for naming the two exceptional shapes. -/
structure Four (a b c d : Face) : Prop where
  /-- The first and second labels differ. -/
  ab : a ≠ b
  /-- The first and third labels differ. -/
  ac : a ≠ c
  /-- The first and fourth labels differ. -/
  ad : a ≠ d
  /-- The second and third labels differ. -/
  bc : b ≠ c
  /-- The second and fourth labels differ. -/
  bd : b ≠ d
  /-- The third and fourth labels differ. -/
  cd : c ≠ d

variable {x y : Mark} {i a b c d : Face}

/-- Four distinct labels exhaust the faces of a tetrahedron. -/
theorem Four.cases (f : Four a b c d) (i : Face) : i = a ∨ i = b ∨ i = c ∨ i = d := by
  have ha : a ∉ ({b, c, d} : Mark) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨f.ab, f.ac, f.ad⟩
  have hb : b ∉ ({c, d} : Mark) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨f.bc, f.bd⟩
  have he : ({a, b, c, d} : Mark) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem ha,
      Finset.card_insert_of_notMem hb, Finset.card_pair f.cd]
  have hi : i ∈ ({a, b, c, d} : Mark) := he.symm ▸ Finset.mem_univ i
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hi

end HearingTetrahedra.FourFacePaths
