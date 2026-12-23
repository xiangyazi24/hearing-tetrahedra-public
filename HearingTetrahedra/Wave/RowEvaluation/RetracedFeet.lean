import HearingTetrahedra.Wave.OrbitCover.OpenContacts
import HearingTetrahedra.Wave.OrbitCover.RowPerpendicular
import HearingTetrahedra.Wave.RowEvaluation.EdgePlacement
import HearingTetrahedra.Wave.RowEvaluation.KeySkew
import HearingTetrahedra.Wave.RowEvaluation.RetracedRay

/-!
# The coordinates of a retraced perpendicular

The perpendicular leaves the active edge at the frozen angle and is orthogonal to both edges.
The angle between the edges gives the skew.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Inverse Geometry HearingTetrahedra.AreaNormals
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The direction of the edge, as a vector in coordinates. -/
def edgeAxis : Point := EuclideanSpace.single 2 1

/-- The third component. -/
theorem inner_edgeAxis (w : Point) : ⟪edgeAxis, w⟫ = w 2 := by
  simp [edgeAxis, EuclideanSpace.inner_single_left]

/-- The axis is a unit vector. -/
theorem norm_edgeAxis : ‖edgeAxis‖ = 1 := by simp [edgeAxis]

/-- The third axis of a placement is orthogonal to the gradients. -/
theorem EdgePlacement.grad_axis {v : Face → Point} {i j : Face} {p : Point}
    {e : Point ≃ᵃⁱ[ℝ] Point} (h : EdgePlacement v i j p e) :
    ⟪grad v i, e.linearIsometryEquiv.symm edgeAxis⟫ = 0 ∧
      ⟪grad v j, e.linearIsometryEquiv.symm edgeAxis⟫ = 0 := by
  rw [h.grad_i, h.grad_j, LinearIsometryEquiv.apply_symm_apply]
  simp [edgeAxis]

/-- The coordinates of the gradients. -/
theorem EdgePlacement.grad_coords {v : Face → Point} {i j : Face} {p : Point}
    {e : Point ≃ᵃⁱ[ℝ] Point} (h : EdgePlacement v i j p e) :
    e.linearIsometryEquiv (grad v i + grad v j) 2 = 0 ∧
      e.linearIsometryEquiv (grad v i + grad v j) 0 =
        ‖grad v j‖ * Real.sin (dihedral v i j) := by
  have h1 (w : Point) (y : Point) : ⟪e.linearIsometryEquiv w, y⟫ =
      ⟪w, e.linearIsometryEquiv.symm y⟫ := by
    rw [← e.linearIsometryEquiv.inner_map_map w, LinearIsometryEquiv.apply_symm_apply]
  constructor
  · rw [← inner_edgeAxis, real_inner_comm, h1, inner_add_left, h.grad_axis.1, h.grad_axis.2,
      add_zero]
  · have h2 : ⟪e.linearIsometryEquiv (grad v i + grad v j), (EuclideanSpace.single 0 1 : Point)⟫ =
        e.linearIsometryEquiv (grad v i + grad v j) 0 := by
      simp [EuclideanSpace.inner_single_right]
    rw [← h2, h1, inner_add_left, h.grad_i, h.grad_j, LinearIsometryEquiv.apply_symm_apply]
    simp

/-- The coordinates of the perpendicular `A B` with direction `d`: placements `e` at the active edge
and `e'` at the mirror edge, the azimuth `φ` and the direction `ε` of the mirror edge, whose
components in the active wedge are given by the skew and the number `c`. -/
structure RetracedFeet (v : Face → Point) (i j k l : Face) (A B d : Point) (row : Row) (L : ℝ)
    (e e' : Point ≃ᵃⁱ[ℝ] Point) (φ c : ℝ) (ε : Point) : Prop where
  /-- The perpendicular. -/
  perpendicular : Perpendicular v i j k l A B L
  /-- The opening of the active wedge. -/
  opening : dihedral v i j = row.key.angle
  /-- The mirror faces are orthogonal. -/
  mirror : dihedral v k l = Real.pi / 2
  /-- The placement at the active edge. -/
  active : EdgePlacement v i j A e
  /-- The placement at the mirror edge. -/
  passive : EdgePlacement v k l B e'
  /-- The direction of the perpendicular. -/
  direction : B = A + (L / 2) • d
  /-- The direction in the active wedge. -/
  ray : e.linearIsometryEquiv d = azimuthVector φ
  /-- The azimuth lies in the wedge. -/
  azimuth_mem : φ ∈ Ioo 0 row.key.angle
  /-- The azimuth is acute. -/
  azimuth_lt : |φ| < Real.pi / 2
  /-- The frozen angle is no pole. -/
  regular : row.key.den (Real.tan φ) ≠ 0
  /-- The frozen number. -/
  value : row.fixed.value = row.key.wedge (Real.tan φ)
  /-- The angle between the edges. -/
  angle : c ^ 2 + row.key.skew ^ 2 = 1
  /-- The direction of the mirror edge in the coordinates of the mirror edge. -/
  edge : e'.linearIsometryEquiv ε = edgeAxis ∨ e'.linearIsometryEquiv ε = -edgeAxis
  /-- The direction of the mirror edge in the coordinates of the active edge. -/
  skew : radialPart φ (e.linearIsometryEquiv ε) = 0 ∧
    angularPart φ (e.linearIsometryEquiv ε) = -row.key.skew ∧ e.linearIsometryEquiv ε 2 = c

/-- The components of a vector along the ray, across it and along the edge. -/
theorem parts_norm_sq (φ : ℝ) (w : Point) :
    ‖w‖ ^ 2 = radialPart φ w ^ 2 + angularPart φ w ^ 2 + w 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, radialPart, angularPart]
  linear_combination -(w 0 ^ 2 + w 1 ^ 2) * Real.sin_sq_add_cos_sq φ

/-- The component along the ray. -/
theorem inner_azimuthVector (φ : ℝ) (w : Point) : ⟪azimuthVector φ, w⟫ = radialPart φ w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [azimuthVector, radialPart]

variable {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}

/-- The sine of the frozen angle is the component of the perpendicular across the face. -/
theorem frozen_sin (P : PhysicalRow v hv L hL) (h : RetracedPerpendicular P.row) :
    ⟪activeFoot v P.ρ P.t - mirrorFoot v P.ρ P.s, grad v (P.ρ 0)⟫ =
      L / 2 * ‖grad v (P.ρ 0)‖ * Real.sin (areaFrozenAngle v L hL P.ρ P.row.key) := by
  have hP := perpendicular_of_row P h
  have hwi := affineIndependent_periodVertices hv L hL
  have h2 (n : Face) : rowArea P n = L / 2 * ‖grad v (P.ρ n)‖ := by
    have h3 : grad (periodVertices v L hL) (P.ρ n) = (2 / L)⁻¹ • grad v (P.ρ n) :=
      HearingTetrahedra.FirstActive.grad_smul v hv (by positivity) _
    rw [rowArea, Wave.FirstArrival.len_baryNormal_norm _ hwi, h3, inv_div, norm_smul,
      Real.norm_of_nonneg (by positivity)]
  have h3 := cos_dihedral hv (P.ρ 0) (P.ρ 1)
  rw [← row_key_angle_eq_dihedral P] at h3
  rw [row_frozen_sin, h.1, div_one, h2, h2, hP.ray, real_inner_smul_left, inner_add_left,
    real_inner_self_eq_norm_sq, real_inner_comm (grad v (P.ρ 0)), h3]
  ring

/-- **The coordinates of a retraced perpendicular row.** -/
theorem exists_retracedFeet (P : PhysicalRow v hv L hL) (h : RetracedPerpendicular P.row) :
    ∃ (d : Point) (e e' : Point ≃ᵃⁱ[ℝ] Point) (φ c : ℝ) (ε : Point),
      RetracedFeet v (P.ρ 0) (P.ρ 1) (P.ρ 2) (P.ρ 3) (mirrorFoot v P.ρ P.s)
        (activeFoot v P.ρ P.t) d P.row L e e' φ c ε := by
  have hP := perpendicular_of_row P h
  have hsin := frozen_sin P h
  have hskew := fun a b => row_skew_sq P (a := a) (b := b)
  have hangle := row_key_angle_eq_dihedral P
  have hne : P.ρ 2 ≠ P.ρ 3 := P.ρ.injective.ne (by decide)
  set φ := areaFrozenAngle v L hL P.ρ P.row.key with hφ
  set A := mirrorFoot v P.ρ P.s
  set B := activeFoot v P.ρ P.t
  clear_value A B
  generalize P.ρ 0 = i at *
  generalize P.ρ 1 = j at *
  generalize P.ρ 2 = k at *
  generalize P.ρ 3 = l at *
  obtain ⟨e, he⟩ := exists_edgePlacement hv hP.ne hP.A_i hP.A_j
  obtain ⟨e', he'⟩ := exists_edgePlacement hv hne hP.B_k hP.B_l
  have hH : 0 < L / 2 := half_pos hL
  have hα : dihedral v i j ∈ Ioo 0 Real.pi := dihedral_mem_Ioo v hv _ _ hP.ne
  have hs : 0 < Real.sin (dihedral v i j) := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hchart : |φ| < Real.pi / 2 := P.frozen_chart
  have hb := abs_lt.mp hchart
  let d : Point := (L / 2)⁻¹ • (B - A)
  have hd : (L / 2) • d = B - A := smul_inv_smul₀ hH.ne' _
  have hdn : ‖d‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hH.le, ← dist_eq_norm, dist_comm, hP.length,
      inv_mul_cancel₀ hH.ne']
  have hdg : d = (L / 2) • (grad v i + grad v j) := by
    rw [← smul_right_injective Point hH.ne' |>.eq_iff]
    change (L / 2) • d = (L / 2) • (L / 2) • (grad v i + grad v j)
    rw [hd, hP.ray, smul_smul, sq]
  let w := e.linearIsometryEquiv d
  have hw1 : w 1 = Real.sin φ := by
    have h1 : ‖grad v i‖ * (L / 2 * w 1) = ‖grad v i‖ * (L / 2 * Real.sin φ) := by
      have h2 := he.grad_i ((L / 2) • d)
      rw [hd, real_inner_comm, hsin, ← hd, map_smul] at h2
      simp only [PiLp.smul_apply, smul_eq_mul] at h2
      linarith
    exact mul_left_cancel₀ hH.ne' (mul_left_cancel₀ he.pos_i.ne' h1)
  have hw2 : w 2 = 0 := by
    simp only [w]
    rw [hdg, map_smul, PiLp.smul_apply, he.grad_coords.1, smul_zero]
  have hw0 : 0 < w 0 := by
    simp only [w]
    rw [hdg, map_smul, PiLp.smul_apply, he.grad_coords.2, smul_eq_mul]
    exact mul_pos hH (mul_pos he.pos_j hs)
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hb
  have hw0' : w 0 = Real.cos φ := by
    have h1 : ‖w‖ ^ 2 = 1 := by rw [LinearIsometryEquiv.norm_map, hdn, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hw1, hw2] at h1
    have h2 := Real.sin_sq_add_cos_sq φ
    exact (sq_eq_sq₀ hw0.le hcos.le).mp (by linarith)
  have hw : w = azimuthVector φ := by
    ext m
    fin_cases m
    · exact hw0'
    · exact hw1
    · exact hw2
  have hφ0 : 0 < φ := by
    have h1 := bary_sub v i B A
    rw [hP.A_i, sub_zero, real_inner_comm, hsin] at h1
    have h2 : 0 < Real.sin φ := by
      have h3 := hP.B_i
      rw [h1] at h3
      exact pos_of_mul_pos_right h3 (by positivity)
    by_contra h3
    exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp h3)
      (by linarith [Real.pi_pos])).not_gt h2
  have hφα : φ < dihedral v i j := by
    have h1 := bary_sub v j B A
    rw [hP.A_j, sub_zero, he.grad_j, ← hd, map_smul] at h1
    have h2 : 0 < Real.sin (dihedral v i j - φ) := by
      have h3 := hP.B_j
      rw [h1] at h3
      have h4 := pos_of_mul_pos_right h3 he.pos_j.le
      change 0 < Real.sin (dihedral v i j) * (L / 2 * w 0) -
        Real.cos (dihedral v i j) * (L / 2 * w 1) at h4
      rw [hw0', hw1] at h4
      rw [Real.sin_sub]
      refine pos_of_mul_pos_right (a := L / 2) (by linarith) hH.le
    by_contra h3
    exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [not_lt.mp h3])
      (by linarith [hα.1, Real.pi_pos])).not_gt h2
  let u := e'.linearIsometryEquiv.symm edgeAxis
  let a := e.linearIsometryEquiv.symm edgeAxis
  let y := e.linearIsometryEquiv u
  have hu : ‖u‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_edgeAxis]
  have ha : ‖a‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_edgeAxis]
  have hau : ⟪a, u⟫ = y 2 := by
    rw [← inner_edgeAxis, ← e.linearIsometryEquiv.inner_map_map a u,
      LinearIsometryEquiv.apply_symm_apply]
  have hsk : P.row.key.skew ^ 2 = 1 - y 2 ^ 2 := by
    rw [← hau]
    exact hskew a u ha hu he.grad_axis.1 he.grad_axis.2 he'.grad_axis.1 he'.grad_axis.2
  have hy0 : radialPart φ y = 0 := by
    rw [← inner_azimuthVector, ← hw, LinearIsometryEquiv.inner_map_map, hdg,
      eq_neg_of_add_eq_zero_left hP.balance, smul_neg, inner_neg_left, real_inner_smul_left,
      inner_add_left, he'.grad_axis.1, he'.grad_axis.2]
    simp
  have hy1 : angularPart φ y ^ 2 = P.row.key.skew ^ 2 := by
    have h1 := parts_norm_sq φ y
    rw [LinearIsometryEquiv.norm_map, hu, hy0] at h1
    linarith
  have hmirror : dihedral v k l = Real.pi / 2 := by
    have h1 := cos_dihedral hv k l
    rw [hP.orthogonal, eq_comm, neg_eq_zero, mul_eq_zero, or_iff_right
      (mul_pos he'.pos_i he'.pos_j).ne'] at h1
    have h2 := dihedral_mem_Ioo v hv _ _ hne
    apply Real.injOn_cos ⟨h2.1.le, h2.2.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [h1, Real.cos_pi_div_two]
  have hden : P.row.key.den (Real.tan φ) ≠ 0 := by
    intro h0
    have h1 := h.2
    rw [P.frozen_computed, areaFrozen, frozenOfAngle, dif_pos h0] at h1
    exact h1
  have hvalue : P.row.fixed.value = P.row.key.wedge (Real.tan φ) := by
    have h1 : P.row.fixed.value = (areaFrozen v L hL P.ρ P.row.key P.frozen_chart).value :=
      congrArg Frozen.value P.frozen_computed
    rw [h1, areaFrozen, frozenOfAngle, dif_neg hden]
    rfl
  have hBA : B = A + (L / 2) • d := by rw [hd, add_sub_cancel]
  have hmem : φ ∈ Ioo 0 P.row.key.angle := ⟨hφ0, by rwa [hangle]⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy1 with h1 | h1
  · refine ⟨d, e, e', φ, -y 2, -u, ⟨hP, hangle.symm, hmirror, he, he', hBA, hw, hmem, hchart, hden,
      hvalue, by linarith, Or.inr ?_, ?_⟩⟩
    · rw [map_neg, LinearIsometryEquiv.apply_symm_apply]
    · have h2 : e.linearIsometryEquiv (-u) = -y := map_neg _ _
      rw [h2]
      have h3 : radialPart φ (-y) = -radialPart φ y := by
        simp only [radialPart, PiLp.neg_apply]
        ring
      have h4 : angularPart φ (-y) = -angularPart φ y := by
        simp only [angularPart, PiLp.neg_apply]
        ring
      rw [h3, h4, hy0, h1]
      exact ⟨neg_zero, rfl, rfl⟩
  · exact ⟨d, e, e', φ, y 2, u, ⟨hP, hangle.symm, hmirror, he, he', hBA, hw, hmem, hchart, hden,
      hvalue, by linarith, Or.inl (LinearIsometryEquiv.apply_symm_apply _ _), hy0, h1, rfl⟩⟩

end HearingTetrahedra.Wave.RowEvaluation
