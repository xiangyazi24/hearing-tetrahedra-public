import HearingTetrahedra.FourFacePaths.LengthBound
import HearingTetrahedra.FirstActive.Uniform
import HearingTetrahedra.FirstActive.Collinear
import HearingTetrahedra.Wave.FirstArrival.ShortTriangleAltitude

/-! # The width sector of a short collinear contact triangle

The extreme segment already visits all four faces. The lower length
bound without a sector hypothesis therefore applies before invoking
the common-perpendicular equality case.
-/

noncomputable section

open HearingTetrahedra.FourFacePaths HearingTetrahedra.TetraGram

namespace HearingTetrahedra.FirstActive

/-- Every corner is contained between the two extremes of a collinear triple. -/
private theorem collinear_all_corners_between {t : Triple} {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hseg : corner t j ∈ segment ℝ (corner t i) (corner t k)) :
    ∀ m : Fin 3, corner t m ∈ segment ℝ (corner t i) (corner t k) := by
  intro m
  have hm : m = i ∨ m = j ∨ m = k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all
  rcases hm with rfl | rfl | rfl
  · exact left_mem_segment ℝ _ _
  · exact hseg
  · exact right_mem_segment ℝ _ _

/-- A collinear feasible triangle shorter than every doubled altitude
forces the width sector, without any minimizing assumption. -/
theorem short_collinear_width_sector {v : Face → Point}
    (hv : AffineIndependent ℝ v) {t : Triple}
    (hfeas : FeasibleTriangle v t) (hcol : CollinearTriple t)
    (hshort : trianglePerimeter t < 2 * minAltitude v) :
    width v ≤ trianglePerimeter t / 2 ∧ Sector v := by
  obtain ⟨i,j,k,hij,hjk,hik,hseg⟩ := hcol
  have hcycle := feasibleTriangle_cycleFeasible hfeas
  have hsegAll := collinear_all_corners_between hij hjk hik hseg
  have hall : ∀ a : Face, ∃ p ∈ FourFacePaths.trace (corner t i) [] (corner t k),
      a ∈ faces v p := by
    intro a
    obtain ⟨m,hm⟩ := hcycle.2.1 a
    exact ⟨corner t m, hsegAll m, hm⟩
  have hbound := HearingTetrahedra.FourFacePaths.fourFacePath_min hv (hcycle.1 i)
    (l := []) (by simp) (hcycle.1 k) hall
  change min (width v) (minAltitude v) ≤ dist (corner t i) (corner t k) at hbound
  have hdist : dist (corner t i) (corner t k) ≤ trianglePerimeter t / 2 := by
    linarith only [twice_distance_corners_le_perimeter t i k]
  have hs : width v < minAltitude v := by
    by_contra! hn
    rw [min_eq_right hn] at hbound
    linarith only [hbound, hdist, hshort]
  rw [min_eq_left hs.le] at hbound
  refine ⟨hbound.trans hdist, fun a => hs.trans_le ?_⟩
  exact Finset.inf'_le _ (Finset.mem_univ a)

/-- A short collinear first-active triangle on a nondiametral shape has the common-perpendicular
endpoints, its active mark at an endpoint, and the exact twice-width clock. -/
theorem short_firstActive_collinear_endpoints {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hn : NonDiametral v) {t : Triple}
    (hfeas : FeasibleTriangle v t) (hcol : CollinearTriple t)
    (hshort : trianglePerimeter t < 2 * minAltitude v)
    (hclock : firstActive v = ((trianglePerimeter t : ℝ) : WithTop ℝ)) :
    ∃ i k : Fin 3, i ≠ k ∧ OppositeFeet v (corner t i) (corner t k) ∧
      trianglePerimeter t = 2 * width v ∧
      (∀ m : Fin 3, corner t m ∈ segment ℝ (corner t i) (corner t k)) ∧
      (ActiveContact v (corner t i) ∨ ActiveContact v (corner t k)) := by
  obtain ⟨_,hs⟩ := short_collinear_width_sector hv hfeas hcol hshort
  have hbound := firstActive_le_two_mul_width_of_nonDiametral hv hn hs
  rw [hclock] at hbound
  exact feasible_collinear_endpoints_oppositeFeet hv hs hfeas hcol
    (WithTop.coe_le_coe.mp hbound)

end HearingTetrahedra.FirstActive
