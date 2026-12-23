import HearingTetrahedra.Wave.ImageEvaluation.CapImages
import HearingTetrahedra.Wave.ImageEvaluation.RayCharts
import HearingTetrahedra.Wave.RowEvaluation.BandMarks

/-!
# The image chart at a product vertex

At a vertex whose face `i` is orthogonal to the faces `k` and `l`, with `k` and `l` at dihedral
angle `π / (n + 1)`, the tetrahedron is near the vertex the wedge of that opening times a half
line. Its group of images is the dihedral group of order `2 (n + 1)` times the reflection in the
cap, and the sign of an element is the determinant of its isometry. The cap angle `π / 3` is the
case `n = 2`, a group of twelve elements.
-/

noncomputable section

open Set TopologicalSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.LocalModel HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point}

/-- The determinant of the reflection in the plane orthogonal to the third axis is the sign that
names it. -/
theorem det_axialFlip (u : ℤˣ) :
    LinearMap.det (axialFlip u).toLinearEquiv.toLinearMap = ((u : ℤ) : ℝ) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · have h : (axialFlip 1).toLinearEquiv.toLinearMap = LinearMap.id := by
      rw [map_one]
      rfl
    rw [h, LinearMap.det_id]
    simp
  · have h (x : Point) : (axialFlip (-1)).toLinearEquiv.toLinearMap x =
        !₂[x 0, x 1, (((-1 : ℤˣ) : ℤ) : ℝ) * x 2] := rfl
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, h]

/-- The sign of an element of the group of a product cap is the determinant of its isometry. -/
theorem productImages_sign_eq_det (n : ℕ) (g : (productImages n).Element) :
    ((((productImages n).sign g : ℤˣ) : ℤ) : ℝ) =
      LinearMap.det ((productImages n).action g).toLinearEquiv.toLinearMap := by
  obtain ⟨d, u⟩ := g
  have h : ((productImages n).action (d, u)).toLinearEquiv.toLinearMap =
      ((WaveModel.image n).images.action d).toLinearEquiv.toLinearMap ∘ₗ
        (axialFlip u).toLinearEquiv.toLinearMap := rfl
  have h2 : (productImages n).sign (d, u) = (WaveModel.image n).images.sign d * u := rfl
  rw [h, h2, LinearMap.det_comp, det_axialFlip, ← images_sign_eq_det (W := .image n) trivial d,
    Units.val_mul, Int.cast_mul]

/-- **The chart at a product vertex.** If the face `i` is orthogonal to the faces `k` and `l`,
and these two meet at angle `π / (n + 1)`, then the vertex opposite the fourth face `j` has the
image chart of the cut wedge, and its contact faces are `i`, `k` and `l`. -/
theorem exists_vertex_chartAt (hv : AffineIndependent ℝ v) {i j k l : Fin 4} (hij : i ≠ j)
    (hkj : k ≠ j) (hlj : l ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) {n : ℕ} (hn : 1 ≤ n)
    (h1 : TetraGram.dihedral v i k = Real.pi / 2) (h2 : TetraGram.dihedral v i l = Real.pi / 2)
    (h3 : TetraGram.dihedral v k l = Real.pi / (n + 1)) :
    contactFaces v (v j) = {i, k, l} ∧
      ∃ e : Point ≃ᵃⁱ[ℝ] Point, ChartAt v (v j) (productImages n) (imageEdgeProduct n) e := by
  have hfaces : ∀ i j k l : Fin 4, i ≠ j → k ≠ j → l ≠ j → i ≠ k → i ≠ l → k ≠ l →
      ∀ m, m ≠ j ↔ m = i ∨ m = k ∨ m = l := by decide
  have hmem (m : Fin 4) : m ≠ j ↔ m ∈ ({i, k, l} : Finset (Fin 4)) := by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    exact hfaces i j k l hij hkj hlj hik hil hkl m
  have hJ : contactFaces v (v j) = {i, k, l} := by
    ext m
    rw [← hmem m]
    simp only [contactFaces, Finset.mem_filter, Finset.mem_univ, true_and, bary_vertex v hv]
    by_cases h : m = j <;> simp [h]
  have hoff : offFaces v (contactFaces v (v j)) = {w | 0 < bary v j w} := by
    rw [hJ]
    ext w
    change (∀ m, m ∉ ({i, k, l} : Finset (Fin 4)) → 0 < bary v m w) ↔ 0 < bary v j w
    refine ⟨fun h => h j fun hj => (hmem j).mpr hj rfl, fun h m hm => ?_⟩
    have hmj : m = j := by_contra fun hne => hm ((hmem m).mp hne)
    rwa [hmj]
  obtain ⟨e, h4, h5, h6⟩ := exists_cap_chart hv hij hkj hlj hik hil hkl hn h1 h2 h3
  refine ⟨hJ, e, isChamber_product n, ?_, h5, hJ ▸ h6⟩
  rw [hoff]
  exact h4

end HearingTetrahedra.Wave.RowEvaluation
