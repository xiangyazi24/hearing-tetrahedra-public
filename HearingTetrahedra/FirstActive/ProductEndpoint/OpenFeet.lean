import HearingTetrahedra.FirstActive.ProductEndpoint.Catalog

/-!
# Opposite common feet at the product width ties

The two explicit tied points minimize the distance between their closed
opposite-edge lines.  Their common perpendicular is unique on those lines.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive.ProductEndpoint

open FirstActive
open FourFacePaths TetraGram WedgeBounds
open InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace

/-- A point with two zero barycentric coordinates lies on the complementary
edge, with the second remaining coordinate as its line parameter. -/
theorem point_eq_two_vertices_line {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (f : Four a b c d) {P : Point}
    (ha : a ∈ faces v P) (hb : b ∈ faces v P) :
    P = v c + bary v d P • (v d - v c) := by
  have hP := point_eq_two_vertices hv f ha hb
  have hsum : bary v c P + bary v d P = 1 := by
    have hs := bary_sum v P
    rw [sum_four_eq f (fun i => bary v i P), mem_faces.mp ha, mem_faces.mp hb] at hs
    linarith
  have hc : bary v c P = 1 - bary v d P := by linarith
  calc
    P = bary v c P • v c + bary v d P • v d := hP
    _ = (1 - bary v d P) • v c + bary v d P • v d := by rw [hc]
    _ = v c + bary v d P • (v d - v c) := by module

/-- A sum over `Fin 3`, enumerated in any chosen distinct order. -/
theorem sum_fin3_of_distinct {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (f : Fin 3 → Point) : ∑ l, f l = f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [Fin.sum_univ_three] <;> module

end HearingTetrahedra.FirstActive.ProductEndpoint
