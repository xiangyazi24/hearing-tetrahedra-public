import HearingTetrahedra.Wave.RowEvaluation.RetracedGeometry

/-!
# The coordinates of the perpendicular at a width tie

At a width tie the last member of the altitude band is the common perpendicular of the active
edge and of an edge with a right angle. The frozen angle of the tied row is optical: it is
`π / 2` minus the opening of the active edge.
-/

noncomputable section

open Filter Set Matrix WithLp
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Inverse Geometry HearingTetrahedra.AreaNormals
open HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.FirstArrival
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The coordinates of the common perpendicular `A B` of a tied end, with direction `d`:
placements `e` at the active edge and `e'` at the edge with the right angle, the azimuth `φ` and
the direction `ε` of the second edge. The angle between the perpendicular and the face `i` is
optical. -/
structure TiedFeet (v : Face → Point) (i j k l : Face) (A B d : Point) (row : Row) (L : ℝ)
    (e e' : Point ≃ᵃⁱ[ℝ] Point) (φ c : ℝ) (ε : Point) : Prop where
  /-- The tetrahedron is not degenerate. -/
  independent : AffineIndependent ℝ v
  /-- The four labels are all faces. -/
  cover : ∀ m : Face, m = i ∨ m = j ∨ m = k ∨ m = l
  /-- The first two faces are different. -/
  ne : i ≠ j
  /-- The length is positive. -/
  pos : 0 < L
  /-- The first foot lies on the face `i`. -/
  A_i : bary v i A = 0
  /-- The first foot lies on the face `j`. -/
  A_j : bary v j A = 0
  /-- The first foot is off the face `k`. -/
  A_k : 0 < bary v k A
  /-- The first foot is off the face `l`. -/
  A_l : 0 < bary v l A
  /-- The second foot is off the face `i`. -/
  B_i : 0 < bary v i B
  /-- The second foot is off the face `j`. -/
  B_j : 0 < bary v j B
  /-- The second foot lies on the face `k`. -/
  B_k : bary v k B = 0
  /-- The second foot lies on the face `l`. -/
  B_l : bary v l B = 0
  /-- The opening of the active wedge. -/
  opening : dihedral v i j = row.key.angle
  /-- The faces of the second edge are orthogonal. -/
  mirror : dihedral v k l = Real.pi / 2
  /-- The placement at the active edge. -/
  active : EdgePlacement v i j A e
  /-- The placement at the second edge. -/
  passive : EdgePlacement v k l B e'
  /-- The direction of the perpendicular. -/
  direction : B = A + (L / 2) • d
  /-- The direction in the active wedge. -/
  ray : e.linearIsometryEquiv d = azimuthVector φ
  /-- The azimuth is optical. -/
  azimuth_eq : φ = Real.pi / 2 - row.key.angle
  /-- The opening is larger than `π / 3`. -/
  angle_gt : Real.pi / 3 < row.key.angle
  /-- The opening is acute. -/
  angle_lt : row.key.angle < Real.pi / 2
  /-- The angle between the edges. -/
  angle : c ^ 2 + row.key.skew ^ 2 = 1
  /-- The direction of the second edge in its own coordinates. -/
  edge : e'.linearIsometryEquiv ε = edgeAxis ∨ e'.linearIsometryEquiv ε = -edgeAxis
  /-- The direction of the second edge in the coordinates of the active edge. -/
  skew : radialPart φ (e.linearIsometryEquiv ε) = 0 ∧
    angularPart φ (e.linearIsometryEquiv ε) = -row.key.skew ∧ e.linearIsometryEquiv ε 2 = c

variable {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}

/-- A row with unit resultant has open opposite feet, and its opening lies between `π / 3`
and `π / 2`. -/
theorem tied_opening (P : PhysicalRow v hv L hL) (hQ : P.row.key.Q = 1) :
    OpenRowSlot P.row.owner ∧ Real.pi / 3 < P.row.key.angle ∧ P.row.key.angle < Real.pi / 2 := by
  have hshape := P.row.shape
  have hopen : OpenRowSlot P.row.owner := by
    cases ho : P.row.owner <;> simp only [ho] at hshape <;> simp only [OpenRowSlot]
    · exact absurd hQ hshape.1.ne
    · exact absurd hQ hshape.1.ne
    · exact absurd hQ hshape.1.ne
  have hβ : Real.pi / 3 < P.row.key.angle ∧ P.row.key.angle < Real.pi / 2 := by
    cases ho : P.row.owner <;> simp only [ho] at hshape
    · exact absurd hQ hshape.ne
    · exact absurd hQ hshape.1.ne
    · exact ⟨hshape.2.1, hshape.2.2.1⟩
    · exact absurd hQ hshape.1.ne
    · exact absurd hQ hshape.1.ne
    · exact ⟨hshape.2.1, hshape.2.2.1⟩
    · exact ⟨hshape.2.1, hshape.2.2.1⟩
  exact ⟨hopen, hβ⟩

/-- **The frozen angle of a tied row is optical.** -/
theorem tied_frozen_angle (P : PhysicalRow v hv L hL) (hQ : P.row.key.Q = 1)
    (hp : P.row.fixed.isPole) :
    areaFrozenAngle v L hL P.ρ P.row.key = Real.pi / 2 - P.row.key.angle := by
  obtain ⟨-, hβ⟩ := tied_opening P hQ
  set β := P.row.key.angle with hβdef
  set φ := areaFrozenAngle v L hL P.ρ P.row.key with hφdef
  have hchart := abs_lt.mp P.frozen_chart
  rw [← hφdef] at hchart
  have hden : P.row.key.den (Real.tan φ) = 0 := by
    by_contra h0
    rw [P.frozen_computed, areaFrozen, frozenOfAngle, dif_neg h0] at hp
    exact hp
  have hβ0 : 0 < β := P.row.key.anglePos
  rw [Key.den, Real.arctan_tan hchart.1 hchart.2, Key.nu, ← hβdef, sub_eq_zero,
    ← Real.cos_sub_two_pi (Real.pi * (Real.pi / β))] at hden
  have hhalf : φ ≤ β / 2 := P.frozen_le_half
  have hφ0 : 0 ≤ φ := row_frozen_angle_nonneg_of_openFeet P (tied_opening P hQ).1
  have hπ := Real.pi_pos
  have e1 : 2 * (Real.pi / β) * φ = 2 * Real.pi * φ / β := by ring
  have e2 : Real.pi * (Real.pi / β) - 2 * Real.pi = Real.pi * (Real.pi - 2 * β) / β := by
    field_simp
  rw [e1, e2] at hden
  have h1 := Real.injOn_cos ⟨by positivity, by
    rw [div_le_iff₀ hβ0]
    nlinarith⟩ ⟨div_nonneg (mul_nonneg hπ.le (by linarith [hβ.2])) hβ0.le, by
    rw [div_le_iff₀ hβ0]
    nlinarith [hβ.1]⟩ hden
  rw [div_left_inj' hβ0.ne'] at h1
  have h2 : Real.pi * (2 * φ - (Real.pi - 2 * β)) = 0 := by linear_combination h1
  have := (mul_eq_zero.mp h2).resolve_left hπ.ne'
  linarith

/-- The second edge of a row with unit resultant has a right angle, and the segment between the
two feet is the sum of the active gradients. -/
theorem tied_perpendicular (P : PhysicalRow v hv L hL) (hQ : P.row.key.Q = 1) :
    activeFoot v P.ρ P.t - mirrorFoot v P.ρ P.s =
        (L / 2) ^ 2 • (grad v (P.ρ 0) + grad v (P.ρ 1)) ∧
      grad v (P.ρ 0) + grad v (P.ρ 1) + (grad v (P.ρ 2) + grad v (P.ρ 3)) = 0 ∧
      dist (mirrorFoot v P.ρ P.s) (activeFoot v P.ρ P.t) = L / 2 ∧
      ⟪grad v (P.ρ 2), grad v (P.ρ 3)⟫ = 0 ∧ P.s ∈ Ioo (0 : ℝ) 1 ∧ P.t ∈ Ioo (0 : ℝ) 1 := by
  have hopen := (tied_opening P hQ).1
  obtain ⟨hs, ht⟩ := feet_mem P (P.feet.openFeet hopen)
  set w := periodVertices v L hL with hw
  have hwi : AffineIndependent ℝ w := affineIndependent_periodVertices hv L hL
  set ρ := P.ρ
  have hc : 0 < 2 / L := by positivity
  have hinj (a b : Face) (hab : a ≠ b) : ρ a ≠ ρ b := ρ.injective.ne hab
  have hgrad (m : Face) : grad w m = (L / 2) • grad v m := by
    have h1 : grad w m = (2 / L)⁻¹ • grad v m := grad_smul v hv hc m
    rw [h1, inv_div]
  have balance : grad v (ρ 0) + grad v (ρ 1) + (grad v (ρ 2) + grad v (ρ 3)) = 0 := by
    have h1 := (Equiv.sum_comp ρ (grad v)).trans (grad_sum v)
    rw [Fin.sum_univ_four] at h1
    rw [← h1]
    abel
  have hN (m : Face) : toLp 2 (baryNormal w m) = -((L / 2) • grad v m) := by
    rw [baryNormal_eq_outwardGradient w hwi, CumulativeOrders.outwardGradient, toLp_ofLp, hgrad]
  obtain ⟨μ, hμ⟩ := P.radial
  have hlevel := foot_level w hwi ρ P.s P.t
  have hlen : AreaNormals.len (baryNormal w (ρ 2) + baryNormal w (ρ 3)) = 1 := by
    rw [← hQ, row_key_Q]
  have hμ1 : μ = 1 := by
    rw [hμ, smul_dotProduct, smul_eq_mul, ← len_sq, hlen] at hlevel
    linarith
  have hdisp : footDisplacement w ρ P.s P.t =
      ofLp ((2 / L) • (activeFoot v ρ P.t - mirrorFoot v ρ P.s)) := by
    rw [footDisplacement]
    congr 1
    simp only [hw, periodVertices, dilate, activeFoot, mirrorFoot]
    module
  have hray : activeFoot v ρ P.t - mirrorFoot v ρ P.s =
      (L / 2) ^ 2 • (grad v (ρ 0) + grad v (ρ 1)) := by
    have h1 := congrArg (toLp 2) (hdisp.symm.trans hμ)
    rw [hμ1, one_smul, toLp_ofLp, toLp_add, hN, hN] at h1
    have h2 : activeFoot v ρ P.t - mirrorFoot v ρ P.s =
        (L / 2) • ((2 / L) • (activeFoot v ρ P.t - mirrorFoot v ρ P.s)) := by
      rw [smul_smul, div_mul_div_comm, mul_comm L 2, div_self (by positivity), one_smul]
    rw [h2, h1, eq_neg_of_add_eq_zero_left balance]
    module
  have hdist : dist (mirrorFoot v ρ P.s) (activeFoot v ρ P.t) = L / 2 := by
    have h1 : ‖toLp 2 (baryNormal w (ρ 2) + baryNormal w (ρ 3))‖ = 1 := by
      rw [← len_toLp_norm, hlen]
    rw [toLp_add, hN, hN, ← neg_add, ← smul_add, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)] at h1
    rw [dist_comm, dist_eq_norm, hray, eq_neg_of_add_eq_zero_left balance, norm_smul, norm_neg,
      Real.norm_of_nonneg (sq_nonneg _), sq, mul_assoc, h1, mul_one]
  have horth : ⟪grad v (ρ 2), grad v (ρ 3)⟫ = 0 := by
    have h1 := row_key_mirror_sin P
    have hm := rowMirrorAngle_eq_dihedral P
    have h2 := dihedral_mem_Ioo v hv _ _ (hinj 2 3 (by decide))
    rw [hQ, hm] at h1
    have h3 : dihedral v (ρ 2) (ρ 3) = Real.pi / 2 := by
      have h4 := Real.sin_sq_add_cos_sq (dihedral v (ρ 2) (ρ 3))
      rw [← h1] at h4
      have h5 : Real.cos (dihedral v (ρ 2) (ρ 3)) = 0 := by nlinarith
      apply Real.injOn_cos ⟨h2.1.le, h2.2.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
      rw [h5, Real.cos_pi_div_two]
    have h4 : InnerProductGeometry.angle (normal v (ρ 2)) (normal v (ρ 3)) = Real.pi / 2 := by
      rw [dihedral] at h3
      linarith
    rw [grad, grad, real_inner_smul_left, real_inner_smul_right,
      InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.mpr h4, mul_zero,
      mul_zero]
  exact ⟨hray, balance, hdist, horth, hs, ht⟩

/-- The sine of the frozen angle is the component of the perpendicular across the face. -/
theorem tied_frozen_sin (P : PhysicalRow v hv L hL) (hQ : P.row.key.Q = 1) :
    ⟪activeFoot v P.ρ P.t - mirrorFoot v P.ρ P.s, grad v (P.ρ 0)⟫ =
      L / 2 * ‖grad v (P.ρ 0)‖ * Real.sin (areaFrozenAngle v L hL P.ρ P.row.key) := by
  have hray := (tied_perpendicular P hQ).1
  have hwi := affineIndependent_periodVertices hv L hL
  have h2 (n : Face) : rowArea P n = L / 2 * ‖grad v (P.ρ n)‖ := by
    have h3 : grad (periodVertices v L hL) (P.ρ n) = (2 / L)⁻¹ • grad v (P.ρ n) :=
      HearingTetrahedra.FirstActive.grad_smul v hv (by positivity) _
    rw [rowArea, Wave.FirstArrival.len_baryNormal_norm _ hwi, h3, inv_div, norm_smul,
      Real.norm_of_nonneg (by positivity)]
  have h3 := cos_dihedral hv (P.ρ 0) (P.ρ 1)
  rw [← row_key_angle_eq_dihedral P] at h3
  rw [row_frozen_sin, hQ, div_one, h2, h2, hray, real_inner_smul_left, inner_add_left,
    real_inner_self_eq_norm_sq, real_inner_comm (grad v (P.ρ 0)), h3]
  ring

/-- **The coordinates of the perpendicular of a tied row.** -/
theorem exists_tiedFeet (P : PhysicalRow v hv L hL) (hQ : P.row.key.Q = 1)
    (hp : P.row.fixed.isPole) :
    ∃ (d : Point) (e e' : Point ≃ᵃⁱ[ℝ] Point) (φ c : ℝ) (ε : Point),
      TiedFeet v (P.ρ 0) (P.ρ 1) (P.ρ 2) (P.ρ 3) (mirrorFoot v P.ρ P.s)
        (activeFoot v P.ρ P.t) d P.row L e e' φ c ε := by
  have hsin := tied_frozen_sin P hQ
  have hperp := tied_perpendicular P hQ
  have hopening := tied_opening P hQ
  have hazimuth := tied_frozen_angle P hQ hp
  have hfeet : (∀ m : Face, m = P.ρ 0 ∨ m = P.ρ 1 ∨ m = P.ρ 2 ∨ m = P.ρ 3) ∧
      bary v (P.ρ 0) (mirrorFoot v P.ρ P.s) = 0 ∧ bary v (P.ρ 1) (mirrorFoot v P.ρ P.s) = 0 ∧
      0 < bary v (P.ρ 2) (mirrorFoot v P.ρ P.s) ∧
      0 < bary v (P.ρ 3) (mirrorFoot v P.ρ P.s) ∧
      0 < bary v (P.ρ 0) (activeFoot v P.ρ P.t) ∧ 0 < bary v (P.ρ 1) (activeFoot v P.ρ P.t) ∧
      bary v (P.ρ 2) (activeFoot v P.ρ P.t) = 0 ∧ bary v (P.ρ 3) (activeFoot v P.ρ P.t) = 0 := by
    obtain ⟨-, -, -, -, hs, ht⟩ := hperp
    have hinj (a b : Face) (hab : a ≠ b) : P.ρ a ≠ P.ρ b := P.ρ.injective.ne hab
    refine ⟨fun m => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨n, rfl⟩ := P.ρ.surjective m
      simp only [P.ρ.injective.eq_iff]
      fin_cases n <;> simp
    · rw [mirrorFoot, bary_line hv, if_neg (hinj 0 2 (by decide)), if_neg (hinj 0 3 (by decide))]
      ring
    · rw [mirrorFoot, bary_line hv, if_neg (hinj 1 2 (by decide)), if_neg (hinj 1 3 (by decide))]
      ring
    · rw [mirrorFoot, bary_line hv, if_pos rfl, if_neg (hinj 2 3 (by decide))]
      linarith [hs.2]
    · rw [mirrorFoot, bary_line hv, if_pos rfl, if_neg (hinj 3 2 (by decide))]
      linarith [hs.1]
    · rw [activeFoot, bary_line hv, if_pos rfl, if_neg (hinj 0 1 (by decide))]
      linarith [ht.2]
    · rw [activeFoot, bary_line hv, if_pos rfl, if_neg (hinj 1 0 (by decide))]
      linarith [ht.1]
    · rw [activeFoot, bary_line hv, if_neg (hinj 2 0 (by decide)), if_neg (hinj 2 1 (by decide))]
      ring
    · rw [activeFoot, bary_line hv, if_neg (hinj 3 0 (by decide)), if_neg (hinj 3 1 (by decide))]
      ring
  have hne01 : P.ρ 0 ≠ P.ρ 1 := P.ρ.injective.ne (by decide)
  have hskew := fun a b => row_skew_sq P (a := a) (b := b)
  have hangle := row_key_angle_eq_dihedral P
  have hne : P.ρ 2 ≠ P.ρ 3 := P.ρ.injective.ne (by decide)
  set φ := areaFrozenAngle v L hL P.ρ P.row.key with hφ
  set A := mirrorFoot v P.ρ P.s
  set B := activeFoot v P.ρ P.t
  clear_value A B
  obtain ⟨hray, hbalance, hlength, horth, -, -⟩ := hperp
  generalize P.ρ 0 = i at *
  generalize P.ρ 1 = j at *
  generalize P.ρ 2 = k at *
  generalize P.ρ 3 = l at *
  obtain ⟨hcover, Ai, Aj, Ak, Al, Bi, Bj, Bk, Bl⟩ := hfeet
  obtain ⟨e, he⟩ := exists_edgePlacement hv hne01 Ai Aj
  obtain ⟨e', he'⟩ := exists_edgePlacement hv hne Bk Bl
  have hH : 0 < L / 2 := half_pos hL
  have hα : dihedral v i j ∈ Ioo 0 Real.pi := dihedral_mem_Ioo v hv _ _ hne01
  have hs : 0 < Real.sin (dihedral v i j) := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hchart : |φ| < Real.pi / 2 := P.frozen_chart
  have hb := abs_lt.mp hchart
  let d : Point := (L / 2)⁻¹ • (B - A)
  have hd : (L / 2) • d = B - A := smul_inv_smul₀ hH.ne' _
  have hdn : ‖d‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hH.le, ← dist_eq_norm, dist_comm, hlength,
      inv_mul_cancel₀ hH.ne']
  have hdg : d = (L / 2) • (grad v i + grad v j) := by
    rw [← smul_right_injective Point hH.ne' |>.eq_iff]
    change (L / 2) • d = (L / 2) • (L / 2) • (grad v i + grad v j)
    rw [hd, hray, smul_smul, sq]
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
    rw [Ai, sub_zero, real_inner_comm, hsin] at h1
    have h2 : 0 < Real.sin φ := by
      have h3 := Bi
      rw [h1] at h3
      exact pos_of_mul_pos_right h3 (by positivity)
    by_contra h3
    exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp h3)
      (by linarith [Real.pi_pos])).not_gt h2
  have hφα : φ < dihedral v i j := by
    have h1 := bary_sub v j B A
    rw [Aj, sub_zero, he.grad_j, ← hd, map_smul] at h1
    have h2 : 0 < Real.sin (dihedral v i j - φ) := by
      have h3 := Bj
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
      eq_neg_of_add_eq_zero_left hbalance, smul_neg, inner_neg_left, real_inner_smul_left,
      inner_add_left, he'.grad_axis.1, he'.grad_axis.2]
    simp
  have hy1 : angularPart φ y ^ 2 = P.row.key.skew ^ 2 := by
    have h1 := parts_norm_sq φ y
    rw [LinearIsometryEquiv.norm_map, hu, hy0] at h1
    linarith
  have hmirror : dihedral v k l = Real.pi / 2 := by
    have h1 := cos_dihedral hv k l
    rw [horth, eq_comm, neg_eq_zero, mul_eq_zero, or_iff_right
      (mul_pos he'.pos_i he'.pos_j).ne'] at h1
    have h2 := dihedral_mem_Ioo v hv _ _ hne
    apply Real.injOn_cos ⟨h2.1.le, h2.2.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [h1, Real.cos_pi_div_two]
  have hBA : B = A + (L / 2) • d := by rw [hd, add_sub_cancel]
  have hmem : φ ∈ Ioo 0 P.row.key.angle := ⟨hφ0, by rwa [hangle]⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy1 with h1 | h1
  · refine ⟨d, e, e', φ, -y 2, -u,
      { independent := hv, cover := hcover, ne := hne01, pos := hL, A_i := Ai, A_j := Aj, A_k := Ak,
        A_l := Al, B_i := Bi, B_j := Bj, B_k := Bk, B_l := Bl, opening := hangle.symm,
        mirror := hmirror, active := he, passive := he', direction := hBA, ray := hw,
        azimuth_eq := hazimuth, angle_gt := hopening.2.1, angle_lt := hopening.2.2,
        angle := by linarith, edge := Or.inr ?_, skew := ?_ }⟩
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
  · exact ⟨d, e, e', φ, y 2, u,
      { independent := hv, cover := hcover, ne := hne01, pos := hL, A_i := Ai, A_j := Aj, A_k := Ak,
        A_l := Al, B_i := Bi, B_j := Bj, B_k := Bk, B_l := Bl, opening := hangle.symm,
        mirror := hmirror, active := he, passive := he', direction := hBA, ray := hw,
        azimuth_eq := hazimuth, angle_gt := hopening.2.1, angle_lt := hopening.2.2,
        angle := by linarith,
        edge := Or.inl (LinearIsometryEquiv.apply_symm_apply _ _), skew := ⟨hy0, h1, rfl⟩ }⟩

end HearingTetrahedra.Wave.RowEvaluation
