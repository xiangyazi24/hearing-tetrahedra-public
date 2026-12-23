import HearingTetrahedra.Inverse.FrozenGeometry
import HearingTetrahedra.Inverse.PhysicalAssignment
import HearingTetrahedra.FirstActive.Scale
import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements
import HearingTetrahedra.Wave.OrbitCover.Perpendicular
import HearingTetrahedra.Wave.FirstArrival.OrdinaryClockBridge

/-!
# The perpendicular of a retraced row

The two feet of a retraced perpendicular row are open, its mirror faces are orthogonal, and its
frozen angle is the angle between the perpendicular and the first active face.
-/

noncomputable section

open Set Matrix WithLp
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.ActiveRow HearingTetrahedra.Inverse HearingTetrahedra.AreaNormals
open Geometry HearingTetrahedra.Wave.FirstArrival
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}

/-- A row with open opposite feet has its own feet in the open edges. -/
theorem feet_mem (P : PhysicalRow v hv L hL)
    (f : OpenOppositeFeet (periodVertices v L hL) P.ρ) :
    P.s ∈ Ioo (0 : ℝ) 1 ∧ P.t ∈ Ioo (0 : ℝ) 1 := by
  set w := periodVertices v L hL with hw
  have hwi : AffineIndependent ℝ w := affineIndependent_periodVertices hv L hL
  have hd : 0 < |signedContent w| / 2 :=
    div_pos (abs_pos.mpr (signedContent_ne_zero w hwi)) two_pos
  obtain ⟨μ, hμ⟩ := P.radial
  have h1 := displacement_of_openFeet w hwi P.ρ f
  have h2 : -activeAxis w P.ρ = baryNormal w (P.ρ 2) + baryNormal w (P.ρ 3) := by
    rw [← mirror_axis_eq_neg, Inverse.mirrorAxis, barycentricNormal_eq_baryNormal,
      barycentricNormal_eq_baryNormal]
  rw [← smul_neg, h2] at h1
  have h3 := foot_level w hwi P.ρ P.s P.t
  have h4 := foot_level w hwi P.ρ f.s f.t
  rw [hμ, smul_dotProduct, smul_eq_mul] at h3
  rw [h1, smul_dotProduct, smul_eq_mul] at h4
  have h5 : μ = (resultantSq w P.ρ)⁻¹ :=
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h3) (h3.trans h4.symm)
  have h6 : footDisplacement w P.ρ P.s P.t = footDisplacement w P.ρ f.s f.t := by
    rw [hμ, h1, h5]
  obtain ⟨-, a1, -, a3⟩ := footDisplacement_products w P.ρ P.s P.t
  obtain ⟨-, b1, -, b3⟩ := footDisplacement_products w P.ρ f.s f.t
  rw [h6, b1] at a1
  rw [h6, b3] at a3
  have e1 : f.t = P.t := by
    have := mul_right_cancel₀ hd.ne' a1
    linarith
  have e2 : f.s = P.s := mul_right_cancel₀ hd.ne' a3
  exact ⟨e2 ▸ f.s_mem, e1 ▸ f.t_mem⟩

/-- Barycentric coordinates along the line through two vertices. -/
theorem bary_line (hv : AffineIndependent ℝ v) (m a b : Face) (s : ℝ) :
    bary v m (v a + s • (v b - v a)) =
      (1 - s) * (if m = a then 1 else 0) + s * (if m = b then 1 else 0) := by
  have h1 : v a + s • (v b - v a) = (1 - s) • v a + s • v b := by module
  rw [h1, bary_combination _ _ _ (by ring), bary_vertex v hv, bary_vertex v hv]

/-- The feet of a retraced perpendicular row with a nonoptical frozen angle. -/
theorem perpendicular_of_row (P : PhysicalRow v hv L hL)
    (h : PeriodicTrace.RetracedPerpendicular P.row) :
    Perpendicular v (P.ρ 0) (P.ρ 1) (P.ρ 2) (P.ρ 3) (mirrorFoot v P.ρ P.s)
      (activeFoot v P.ρ P.t) L := by
  obtain ⟨hQ, hreg⟩ := h
  have hopen : OpenRowSlot P.row.owner := by
    have hs := P.row.shape
    cases ho : P.row.owner <;> simp only [ho] at hs <;> simp only [OpenRowSlot]
    · exact absurd hQ hs.1.ne
    · exact absurd hQ hs.1.ne
    · exact absurd hQ hs.1.ne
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
  have hangle := row_key_angle_eq_dihedral P
  refine
    { independent := hv
      cover := fun m => ?_
      ne := hinj 0 1 (by decide)
      pos := hL
      A_i := ?_
      A_j := ?_
      A_k := ?_
      A_l := ?_
      B_i := ?_
      B_j := ?_
      B_k := ?_
      B_l := ?_
      orthogonal := horth
      ray := hray
      balance := balance
      total := fun x => ?_
      length := hdist
      active := fun z => ?_
      regular := ⟨areaFrozenAngle v L hL ρ P.row.key, P.frozen_chart, ?_, ?_⟩ }
  · obtain ⟨n, rfl⟩ := ρ.surjective m
    simp only [ρ.injective.eq_iff]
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
  · have h1 := (Equiv.sum_comp ρ fun m => bary v m x).trans (bary_sum v x)
    rw [Fin.sum_univ_four] at h1
    linarith
  · rw [← hangle, row_key_angle P]
    exact P.active z
  · have h1 := row_frozen_sin P
    have h2 (n : Face) : rowArea P n = L / 2 * ‖grad v (ρ n)‖ := by
      rw [rowArea, len_baryNormal_norm _ hwi, hgrad, norm_smul,
        Real.norm_of_nonneg (by positivity)]
    have h3 := InnerProductGeometry.cos_angle_mul_norm_mul_norm (grad v (ρ 0)) (grad v (ρ 1))
    have h4 : InnerProductGeometry.angle (grad v (ρ 0)) (grad v (ρ 1)) =
        Real.pi - P.row.key.angle := by
      rw [hangle, dihedral, sub_sub_cancel]
      unfold grad
      exact InnerProductGeometry.angle_smul_smul (inv_ne_zero (signedContent_ne_zero v hv)) _ _
    rw [h4, Real.cos_pi_sub] at h3
    rw [h1, hQ, div_one, h2, h2, hray, real_inner_smul_left, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_comm (grad v (ρ 0)), ← h3]
    ring
  · have h1 : P.row.key.den (Real.tan (areaFrozenAngle v L hL ρ P.row.key)) ≠ 0 := by
      intro h0
      rw [P.frozen_computed, areaFrozen, frozenOfAngle, dif_pos h0] at hreg
      exact hreg
    have h2 := abs_lt.mp P.frozen_chart
    rw [Key.den, Real.arctan_tan h2.1 h2.2] at h1
    rw [← hangle]
    exact sub_ne_zero.mp h1

end HearingTetrahedra.Wave.OrbitCover
