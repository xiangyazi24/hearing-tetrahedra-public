import HearingTetrahedra.FirstActive.Homothety

/-!
# The opposite-edge exclusion for a second corner

An already active edge and the opposite edge give a doubled chord through every face.  If the
second corner lies on that opposite edge, a noncollinear triangle makes a strictly longer cycle
and therefore cannot be a global minimum.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram

/-- A second edge-contact corner cannot lie on the opposite edge of a
nondegenerate minimizing triangle. -/
theorem no_second_corner_on_opposite_edge {v : Face → Point} {X Y Z : Point}
    (hmin : CycleMinimizer v (X, Y, Z)) (hnd : Nondegenerate (X, Y, Z))
    {a b c d : Face} (hfour : Four a b c d) (hact : ActiveEdge v a b)
    (hxa : a ∈ faces v X) (hxb : b ∈ faces v X)
    (hyc : c ∈ faces v Y) (hyd : d ∈ faces v Y) : False := by
  have hx : Inside v X := by simpa [corner] using hmin.1.1 0
  have hy : Inside v Y := by simpa [corner] using hmin.1.1 1
  have hcd : Four c d a b :=
    ⟨hfour.cd, hfour.ac.symm, hfour.bc.symm, hfour.ad.symm, hfour.bd.symm, hfour.ab⟩
  have hfeas : CycleFeasible v (Y, X, Y) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [corner] using hy
      · simpa [corner] using hx
      · simpa [corner] using hy
    · intro f
      rcases four_label_cases hcd f with rfl | rfl | rfl | rfl
      · exact ⟨0, by simpa [corner] using hyc⟩
      · exact ⟨0, by simpa [corner] using hyd⟩
      · exact ⟨1, by simpa [corner] using hxa⟩
      · exact ⟨1, by simpa [corner] using hxb⟩
    · exact ⟨1, by simpa [corner] using show ActiveContact v X from ⟨a, b, hact, hxa, hxb⟩⟩
  have hle : trianglePerimeter (X, Y, Z) ≤ trianglePerimeter (Y, X, Y) := hmin.2 _ hfeas
  have hstrict : trianglePerimeter (Y, X, Y) < trianglePerimeter (X, Y, Z) := by
    have hsum : trianglePerimeter (Y, X, Y) = 2 * dist X Y := by
      dsimp only [trianglePerimeter]
      rw [dist_self, dist_comm X Y]
      ring
    rw [hsum]
    dsimp only [trianglePerimeter]
    have hlt := hnd.2 0 2 1 (by decide) (by decide) (by decide)
    change dist X Y < dist X Z + dist Z Y at hlt
    rw [dist_comm Z Y, dist_comm X Z] at hlt
    linarith
  exact hstrict.not_ge hle

end HearingTetrahedra.FirstActive
