import HearingTetrahedra.FirstActive.Homothety
import Mathlib.Tactic

/-! # Altitude clearance for a feasible contact triangle

The argument applies directly to the variational triangles; it does not
require any reflection law or a closed generalized billiard. -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.FirstActive

/-- Either arc round the triangle bounds the distance between its two
selected corners, including when one of the legs is collapsed. -/
theorem twice_distance_corners_le_perimeter (t : Triple) (i j : Fin 3) :
    2 * dist (corner t i) (corner t j) ≤ trianglePerimeter t := by
  rcases t with ⟨X,Y,Z⟩
  have hxy := dist_triangle X Z Y
  have hyz := dist_triangle Y X Z
  have hzx := dist_triangle Z Y X
  have nxy : 0 ≤ dist X Y := dist_nonneg
  have nyz : 0 ≤ dist Y Z := dist_nonneg
  have nzx : 0 ≤ dist X Z := dist_nonneg
  simp only [dist_comm Y X, dist_comm Z X, dist_comm Z Y] at hxy hyz hzx
  fin_cases i <;> fin_cases j <;>
    simp [corner, trianglePerimeter, dist_comm Y X, dist_comm Z X, dist_comm Z Y] <;>
    linarith only [hxy, hyz, hzx, nxy, nyz, nzx]

/-- Every corner of an admissible triangle lies in the truncated body
at half its perimeter. -/
theorem feasibleTriangle_corner_mem_truncatedBody {v : Face → Point}
    (hv : AffineIndependent ℝ v) {t : Triple} (ht : FeasibleTriangle v t) (i : Fin 3) :
    corner t i ∈ truncatedBody v (trianglePerimeter t / 2) := by
  rcases ht with ⟨h0,h1,h2,_,hf⟩
  have hin (j : Fin 3) : Inside v (corner t j) := by
    fin_cases j
    · simpa [corner] using h0
    · simpa [corner] using h1
    · simpa [corner] using h2
  refine ⟨hin i, fun a => ?_⟩
  have he : ∃ j : Fin 3, a ∈ faces v (corner t j) := by
    rcases hf a with h|h|h
    · exact ⟨0,by simpa [corner] using h⟩
    · exact ⟨1,by simpa [corner] using h⟩
    · exact ⟨2,by simpa [corner] using h⟩
  obtain ⟨j,hj⟩ := he
  rw [facePlane_eq_span hv]
  calc
    _ ≤ dist (corner t i) (corner t j) :=
      Metric.infDist_le_dist_of_mem (Affine.Simplex.closedInterior_subset_affineSpan
        ((mem_closed_face_iff hv a).mpr ⟨hin j,hj⟩))
    _ ≤ trianglePerimeter t / 2 := by
      linarith only [twice_distance_corners_le_perimeter t i j]

/-- A feasible triangle shorter than the shortest vertex retrace has no
vertex among its corners. -/
theorem feasibleTriangle_corner_ne_vertex_of_belowAltitude {v : Face → Point}
    (hv : AffineIndependent ℝ v) {t : Triple} (ht : FeasibleTriangle v t)
    (hshort : trianglePerimeter t < 2 * minAltitude v) (i : Fin 3) (a : Face) :
    corner t i ≠ v a := by
  intro e
  have hbody : Inside v (corner t i) ∧
      ∀ j : Face, Metric.infDist (corner t i) (facePlane v j) ≤ trianglePerimeter t / 2 :=
    feasibleTriangle_corner_mem_truncatedBody hv ht i
  have hc := hbody.2 a
  rw [e, ← altitude_eq_infDist hv a] at hc
  have hm : minAltitude v ≤ altitude v a := Finset.inf'_le _ (Finset.mem_univ a)
  linarith only [hc, hm, hshort]

/-- Any point incident to at least three face planes is their common
tetrahedral vertex. This uses only the reconstruction of affine
coordinates, not an interior hypothesis. -/
theorem exists_vertex_of_three_incident_faces {v : Face → Point}
    (hv : AffineIndependent ℝ v) {x : Point} (hx : 3 ≤ (faces v x).card) :
    ∃ i : Face, x = v i := by
  classical
  have hne : ∃ i : Face, bary v i x ≠ 0 := by
    by_contra! h
    have hs := bary_sum v x
    simp [h] at hs
  obtain ⟨i,hi⟩ := hne
  have hsub : faces v x ⊆ Finset.univ.erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    exact hi (mem_faces.mp hj)
  have hc : (Finset.univ.erase i).card ≤ (faces v x).card := by
    calc
      _ = 3 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      _ ≤ _ := hx
  have he := Finset.eq_of_subset_of_card_le hsub hc
  have hz (j : Face) (hj : j ≠ i) : bary v j x = 0 := by
    apply mem_faces.mp
    rw [he]
    exact Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
  have hone : bary v i x = 1 := by
    rw [← bary_sum (v := v) x]
    exact (Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)).symm
  have hcoord : (fun j => bary v j x) = fun j => bary v j (v i) := by
    funext j
    rw [bary_vertex v hv]
    by_cases hj : j = i
    · subst j
      simp [hone]
    · simp [hj, hz j hj]
  refine ⟨i,?_⟩
  rw [← bary_reconstruct hv x, hcoord, bary_reconstruct hv (v i)]

/-- The face count required in the planar-hinge criterion follows
for every admissible triangle below the shortest vertex retrace. -/
theorem feasibleTriangle_corner_face_card_le_two {v : Face → Point}
    (hv : AffineIndependent ℝ v) {t : Triple} (ht : FeasibleTriangle v t)
    (hshort : trianglePerimeter t < 2 * minAltitude v) :
    ∀ i : Fin 3, (faces v (corner t i)).card ≤ 2 := by
  intro i
  by_contra! hn
  obtain ⟨a,h⟩ := exists_vertex_of_three_incident_faces hv (show 3 ≤ _ from hn)
  exact feasibleTriangle_corner_ne_vertex_of_belowAltitude hv ht hshort i a h

end HearingTetrahedra.FirstActive
