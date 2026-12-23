import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.LocalModel.WedgeGeometry
import HearingTetrahedra.Wave.OrbitCover.EdgeCoordinates
import HearingTetrahedra.Wave.RowEvaluation.FrontKernel

/-!
# The placement of a wedge at an edge of a tetrahedron

An isometry takes a point of an edge to the origin, the edge to the third axis and the first
face through the edge to the azimuth zero. Near the edge the tetrahedron is the wedge whose
opening is the dihedral angle.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.LocalModel HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A wedge of opening below `π` is the intersection of two half planes. -/
theorem mem_wedgeSet {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) (x : Point) :
    x ∈ wedgeSet β ↔ 0 < x 1 ∧ 0 < Real.sin β * x 0 - Real.cos β * x 1 := by
  have h1 := arg_mem_Ioo_iff hβ.1 hβ.2.le (planePart x)
  have h2 : (planePart x).re = x 0 := by simp [planePart]
  have h3 : (planePart x).im = x 1 := by simp [planePart]
  rw [sideForm, h2, h3] at h1
  change Complex.arg (planePart x) ∈ Ioo 0 β ↔ _
  rw [h1]
  constructor
  · rintro ⟨h4, h5⟩
    exact ⟨h4, by linarith⟩
  · rintro ⟨h4, h5⟩
    exact ⟨h4, by linarith⟩

/-- The placement `e` takes the point `p` of the common edge of the faces `i` and `j` to the
origin, the edge to the third axis, and the face `i` to the azimuth zero. -/
structure EdgePlacement (v : Face → Point) (i j : Face) (p : Point) (e : Point ≃ᵃⁱ[ℝ] Point) :
    Prop where
  /-- The point of the edge goes to the origin. -/
  foot : e p = 0
  /-- The first gradient is not zero. -/
  pos_i : 0 < ‖grad v i‖
  /-- The second gradient is not zero. -/
  pos_j : 0 < ‖grad v j‖
  /-- The first gradient in coordinates. -/
  grad_i : ∀ w, ⟪grad v i, w⟫ = ‖grad v i‖ * e.linearIsometryEquiv w 1
  /-- The second gradient in coordinates. -/
  grad_j : ∀ w, ⟪grad v j, w⟫ = ‖grad v j‖ * (Real.sin (dihedral v i j) *
    e.linearIsometryEquiv w 0 - Real.cos (dihedral v i j) * e.linearIsometryEquiv w 1)

/-- The coordinates of a point are the coordinates of the vector from the point of the edge. -/
theorem EdgePlacement.apply {v : Face → Point} {i j : Face} {p : Point} {e : Point ≃ᵃⁱ[ℝ] Point}
    (h : EdgePlacement v i j p e) (x : Point) : e x = e.linearIsometryEquiv (x - p) := by
  have h1 := e.map_vsub x p
  rwa [h.foot, vsub_eq_sub, vsub_eq_sub, sub_zero, eq_comm] at h1

/-- The barycentric coordinates of the two faces. -/
theorem EdgePlacement.coords {v : Face → Point} {i j : Face} {p : Point} {e : Point ≃ᵃⁱ[ℝ] Point}
    (h : EdgePlacement v i j p e) (hi : bary v i p = 0) (hj : bary v j p = 0) (x : Point) :
    FourFacePaths.bary v i x = ‖grad v i‖ * e x 1 ∧ FourFacePaths.bary v j x = ‖grad v j‖ *
      (Real.sin (dihedral v i j) * e x 0 - Real.cos (dihedral v i j) * e x 1) := by
  have h1 := bary_sub v i x p
  have h2 := bary_sub v j x p
  rw [hi, sub_zero, h.grad_i] at h1
  rw [hj, sub_zero, h.grad_j] at h2
  rw [h.apply]
  exact ⟨h1, h2⟩

/-- A vector orthogonal to both gradients is parallel to the third axis. -/
theorem EdgePlacement.axis {v : Face → Point} {i j : Face} {p : Point} {e : Point ≃ᵃⁱ[ℝ] Point}
    (h : EdgePlacement v i j p e) (hs : Real.sin (dihedral v i j) ≠ 0) {w : Point}
    (hi : ⟪grad v i, w⟫ = 0) (hj : ⟪grad v j, w⟫ = 0) :
    e.linearIsometryEquiv w 0 = 0 ∧ e.linearIsometryEquiv w 1 = 0 := by
  rw [h.grad_i] at hi
  rw [h.grad_j] at hj
  have h1 := (mul_eq_zero.mp hi).resolve_left h.pos_i.ne'
  have h2 := (mul_eq_zero.mp hj).resolve_left h.pos_j.ne'
  rw [h1, mul_zero, sub_zero] at h2
  exact ⟨(mul_eq_zero.mp h2).resolve_left hs, h1⟩

/-- Edges have placements. -/
theorem exists_edgePlacement {v : Face → Point} (hv : AffineIndependent ℝ v) {i j : Face}
    (hij : i ≠ j) {p : Point} (hi : bary v i p = 0) (hj : bary v j p = 0) :
    ∃ e, EdgePlacement v i j p e := by
  obtain ⟨D, -, -, hgi, hgj, hi0, hj0, -, haa, hbb, hab, hae, hbe, hee⟩ :=
    exists_edgeWedge hv hij hi hj
  have hon : Orthonormal ℝ ![D.a, D.b, D.e] := by
    rw [orthonormal_iff_ite]
    have hba : ⟪D.b, D.a⟫ = 0 := (real_inner_comm _ _).trans hab
    have hea : ⟪D.e, D.a⟫ = 0 := (real_inner_comm _ _).trans hae
    have heb : ⟪D.e, D.b⟫ = 0 := (real_inner_comm _ _).trans hbe
    intro m n
    fin_cases m <;> fin_cases n
    exacts [haa, hab, hae, hba, hbb, hbe, hea, heb, hee]
  let b := basisOfOrthonormalOfCardEqFinrank hon (by simp)
  have hb : ⇑b = ![D.a, D.b, D.e] := coe_basisOfOrthonormalOfCardEqFinrank hon (by simp)
  let B := b.toOrthonormalBasis (by rw [hb]; exact hon)
  have hB (m : Fin 3) (w : Point) : B.repr w m = ⟪(![D.a, D.b, D.e] : Fin 3 → Point) m, w⟫ := by
    have h1 : B m = (![D.a, D.b, D.e] : Fin 3 → Point) m := by
      rw [← hb]
      exact congrFun (b.coe_toOrthonormalBasis _) m
    rw [B.repr_apply_apply, h1]
  let e : Point ≃ᵃⁱ[ℝ] Point :=
    (AffineIsometryEquiv.vaddConst ℝ p).symm.trans B.repr.toAffineIsometryEquiv
  have he (x : Point) : e x = B.repr (x - p) := rfl
  have hl (w : Point) : e.linearIsometryEquiv w = B.repr w := by
    have h1 := e.map_vsub (w + p) p
    rw [he, he, vsub_eq_sub, add_sub_cancel_right, sub_self, map_zero, vsub_eq_sub, sub_zero] at h1
    exact h1
  refine ⟨e, ?_, hi0, hj0, fun w => ?_, fun w => ?_⟩
  · rw [he, sub_self, map_zero]
  · rw [hl, hB]
    nth_rewrite 1 [hgi]
    rw [real_inner_smul_left]
    rfl
  · rw [hl, hB, hB]
    nth_rewrite 1 [hgj]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    rfl

/-- Where the two other barycentric coordinates are positive, the tetrahedron is the wedge. -/
theorem EdgePlacement.interior {v : Face → Point} (hv : AffineIndependent ℝ v) {i j k l : Face}
    (hcover : ∀ m : Face, m = i ∨ m = j ∨ m = k ∨ m = l) {p : Point} {e : Point ≃ᵃⁱ[ℝ] Point}
    (h : EdgePlacement v i j p e) (hi : FourFacePaths.bary v i p = 0) (hj : FourFacePaths.bary v j p = 0)
    (hα : dihedral v i j ∈ Ioo 0 Real.pi) {x : Point} (hk : 0 < FourFacePaths.bary v k x)
    (hl : 0 < FourFacePaths.bary v l x) :
    x ∈ (tetrahedronInterior v : Set Point) ↔ e x ∈ wedgeSet (dihedral v i j) := by
  obtain ⟨h1, h2⟩ := h.coords hi hj x
  rw [SetLike.mem_coe, ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv, mem_wedgeSet hα]
  constructor
  · intro h3
    have h4 := h3 i
    have h5 := h3 j
    rw [h1] at h4
    rw [h2] at h5
    exact ⟨pos_of_mul_pos_right h4 h.pos_i.le, pos_of_mul_pos_right h5 h.pos_j.le⟩
  · rintro ⟨h3, h4⟩ m
    rcases hcover m with rfl | rfl | rfl | rfl
    · rw [h1]
      exact mul_pos h.pos_i h3
    · rw [h2]
      exact mul_pos h.pos_j h4
    · exact hk
    · exact hl

end HearingTetrahedra.Wave.RowEvaluation
