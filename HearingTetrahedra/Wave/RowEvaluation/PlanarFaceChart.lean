import HearingTetrahedra.Wave.ImageEvaluation.CapImages
import HearingTetrahedra.Wave.RowEvaluation.EdgePlacement

/-!
# The local models at the points of a ray that lies in a face

In a ball that meets no further face the tetrahedron is the placed local model: the wedge of the
dihedral angle at the active edge, the half space at an interior point of a face, and the
right-angle image model at an edge with a right opening.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Face → Point}

/-- A barycentric coordinate is positive on a ball whose radius is small for its value at the
centre. -/
theorem bary_pos_on_ball (hv : AffineIndependent ℝ v) (m : Face) {p : Point} {R : ℝ}
    (h : R * ‖grad v m‖ ≤ FourFacePaths.bary v m p) :
    ∀ x ∈ Metric.ball p R, 0 < FourFacePaths.bary v m x := by
  intro x hx
  have hg : 0 < ‖grad v m‖ := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv m)
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h1 := bary_sub v m x p
  have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (grad v m) (x - p))
  have h3 := mul_lt_mul_of_pos_left hx hg
  rw [mul_comm ‖grad v m‖ R] at h3
  linarith

/-- At a point of the edge of the faces `i` and `j`, in a ball that meets neither of the two
other faces, the tetrahedron is the placed wedge of the dihedral angle. -/
theorem planarFace_edge_model (hv : AffineIndependent ℝ v) {i j k l : Face} (hij : i ≠ j)
    (hcover : ∀ m : Face, m = i ∨ m = j ∨ m = k ∨ m = l) {p : Point} {e : Point ≃ᵃⁱ[ℝ] Point}
    (h : EdgePlacement v i j p e) (hi : FourFacePaths.bary v i p = 0) (hj : FourFacePaths.bary v j p = 0)
    {R : ℝ} (hk : ∀ x ∈ Metric.ball p R, 0 < FourFacePaths.bary v k x)
    (hl : ∀ x ∈ Metric.ball p R, 0 < FourFacePaths.bary v l x) :
    (tetrahedronInterior v : Set Point) ∩ Metric.ball p R =
      (WaveModel.wedge (dihedral v i j)).placedDomain e ∩ Metric.ball p R := by
  refine Set.ext fun x => and_congr_left fun hx => ?_
  exact h.interior hv hcover hi hj (dihedral_mem_Ioo v hv i j hij) (hk x hx) (hl x hx)

/-- At a point of the face `k`, in a ball that meets no other face, the tetrahedron is the placed
half space. -/
theorem planarFace_face_model (hv : AffineIndependent ℝ v) (k : Face) {p : Point} {R : ℝ}
    (hm : ∀ m ≠ k, ∀ x ∈ Metric.ball p R, 0 < FourFacePaths.bary v m x) :
    ∃ e : Point ≃ᵃⁱ[ℝ] Point,
      (tetrahedronInterior v : Set Point) ∩ Metric.ball p R =
        (WaveModel.image 0).placedDomain e ∩ Metric.ball p R ∧
      (∀ x, FourFacePaths.bary v k x = 0 → ∀ g, (WaveModel.image 0).images.action g (e x) = e x) ∧
      ∀ M : Point ≃ᵃⁱ[ℝ] Point, M ∈ contactGroup v {k} ↔
        ∃ g, imageMotion (WaveModel.image 0).images e g = M := by
  obtain ⟨e, he, hfix, hmot⟩ := exists_face_chart hv k
  refine ⟨e, Set.ext fun x => and_congr_left fun hx => ?_, hfix, hmot⟩
  have hpos : x ∈ {x | ∀ m ≠ k, 0 < FourFacePaths.bary v m x} := fun m h => hm m h x hx
  have h1 := Set.ext_iff.mp he x
  exact (and_iff_left hpos).symm.trans (h1.trans (and_iff_left hpos))

end HearingTetrahedra.Wave.RowEvaluation
