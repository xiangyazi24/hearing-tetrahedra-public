import HearingTetrahedra.Wave.OrbitCover.EdgeCorner
import HearingTetrahedra.Wave.OrbitCover.RowPerpendicular

/-!
# The least triangle of a two-mirror row

The feet of a two-mirror row, the scale of its displacement and the two corners of its contact
triangle on the mirror faces form a least triangle with one corner on the active edge. Its
frozen angle is the angle of the common perpendicular.
-/

noncomputable section

open Set WithLp Matrix
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.ActiveRow HearingTetrahedra.Inverse HearingTetrahedra.AreaNormals
open Geometry HearingTetrahedra.Wave.FirstArrival
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}

/-- The least triangle of a two-mirror row, regular or optical. -/
theorem leastTriangle_of_row (P : PhysicalRow v hv L hL) (hC : P.row.owner = .c3) :
    ∃ (p q : Point) (κ : ℝ),
      MirrorTriangle v (P.ρ 0) (P.ρ 1) (P.ρ 2) (P.ρ 3) (mirrorFoot v P.ρ P.s)
        (activeFoot v P.ρ P.t) p q κ L := by
  have hopen : OpenRowSlot P.row.owner := by
    rw [hC]
    simp only [OpenRowSlot]
  have hQ1 : P.row.key.Q < 1 := by
    have hs := P.row.shape
    simp only [hC] at hs
    exact hs
  have hQ0 := P.row.key.Qpos
  obtain ⟨hs, ht⟩ := feet_mem P (P.feet.openFeet hopen)
  set Q := P.row.key.Q with hQ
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
  have hlen : AreaNormals.len (baryNormal w (ρ 2) + baryNormal w (ρ 3)) = Q := by
    rw [hQ, row_key_Q]
  have hμ1 : μ * Q ^ 2 = 1 := by
    rw [hμ, smul_dotProduct, smul_eq_mul, ← len_sq, hlen] at hlevel
    exact hlevel
  have hμ0 : 0 < μ := pos_of_mul_pos_left (by rw [hμ1]; exact one_pos) (sq_nonneg Q)
  have hdisp : footDisplacement w ρ P.s P.t =
      ofLp ((2 / L) • (activeFoot v ρ P.t - mirrorFoot v ρ P.s)) := by
    rw [footDisplacement]
    congr 1
    simp only [hw, periodVertices, dilate, activeFoot, mirrorFoot]
    module
  have hray : activeFoot v ρ P.t - mirrorFoot v ρ P.s =
      ((L / 2) ^ 2 * μ) • (grad v (ρ 0) + grad v (ρ 1)) := by
    have h1 := congrArg (toLp 2) (hdisp.symm.trans hμ)
    rw [toLp_ofLp, toLp_smul, toLp_add, hN, hN] at h1
    have h2 : activeFoot v ρ P.t - mirrorFoot v ρ P.s =
        (L / 2) • ((2 / L) • (activeFoot v ρ P.t - mirrorFoot v ρ P.s)) := by
      rw [smul_smul, div_mul_div_comm, mul_comm L 2, div_self (by positivity), one_smul]
    rw [h2, h1, eq_neg_of_add_eq_zero_left balance]
    module
  have hκ : 0 < (L / 2) ^ 2 * μ := by positivity
  have hnormal : L / 2 * ‖grad v (ρ 2) + grad v (ρ 3)‖ = Q := by
    have h1 : ‖toLp 2 (baryNormal w (ρ 2) + baryNormal w (ρ 3))‖ = Q := by
      rw [← len_toLp_norm, hlen]
    rwa [toLp_add, hN, hN, ← neg_add, ← smul_add, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)] at h1
  have hsinQ : Q = Real.sin (dihedral v (ρ 2) (ρ 3)) := by
    rw [hQ, row_key_mirror_sin P, rowMirrorAngle_eq_dihedral P]
  have hcosG := cos_dihedral hv (ρ 2) (ρ 3)
  have hnk := norm_pos_iff.mpr (grad_ne_zero hv (ρ 2))
  have hnl := norm_pos_iff.mpr (grad_ne_zero hv (ρ 3))
  have horth : ⟪grad v (ρ 2), grad v (ρ 3)⟫ ≠ 0 := by
    intro h0
    rw [hcosG, neg_eq_zero] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_left (mul_pos hnk hnl).ne'
    have h2 := Real.sin_sq_add_cos_sq (dihedral v (ρ 2) (ρ 3))
    rw [h1, ← hsinQ] at h2
    nlinarith
  have a₀ : bary v (ρ 0) (mirrorFoot v ρ P.s) = 0 := by
    rw [mirrorFoot, bary_line hv, if_neg (hinj 0 2 (by decide)), if_neg (hinj 0 3 (by decide))]
    ring
  have a₁ : bary v (ρ 1) (mirrorFoot v ρ P.s) = 0 := by
    rw [mirrorFoot, bary_line hv, if_neg (hinj 1 2 (by decide)), if_neg (hinj 1 3 (by decide))]
    ring
  have a₂ : 0 < bary v (ρ 2) (mirrorFoot v ρ P.s) := by
    rw [mirrorFoot, bary_line hv, if_pos rfl, if_neg (hinj 2 3 (by decide))]
    linarith [hs.2]
  have a₃ : 0 < bary v (ρ 3) (mirrorFoot v ρ P.s) := by
    rw [mirrorFoot, bary_line hv, if_pos rfl, if_neg (hinj 3 2 (by decide))]
    linarith [hs.1]
  have b₀ : 0 < bary v (ρ 0) (activeFoot v ρ P.t) := by
    rw [activeFoot, bary_line hv, if_pos rfl, if_neg (hinj 0 1 (by decide))]
    linarith [ht.2]
  have b₁ : 0 < bary v (ρ 1) (activeFoot v ρ P.t) := by
    rw [activeFoot, bary_line hv, if_pos rfl, if_neg (hinj 1 0 (by decide))]
    linarith [ht.1]
  have b₂ : bary v (ρ 2) (activeFoot v ρ P.t) = 0 := by
    rw [activeFoot, bary_line hv, if_neg (hinj 2 0 (by decide)), if_neg (hinj 2 1 (by decide))]
    ring
  have b₃ : bary v (ρ 3) (activeFoot v ρ P.t) = 0 := by
    rw [activeFoot, bary_line hv, if_neg (hinj 3 0 (by decide)), if_neg (hinj 3 1 (by decide))]
    ring
  have htotal (x : Point) :
      bary v (ρ 0) x + bary v (ρ 1) x + (bary v (ρ 2) x + bary v (ρ 3) x) = 1 := by
    have h1 := (Equiv.sum_comp ρ fun m => bary v m x).trans (bary_sum v x)
    rw [Fin.sum_univ_four] at h1
    linarith
  have hcover (m : Face) : m = ρ 0 ∨ m = ρ 1 ∨ m = ρ 2 ∨ m = ρ 3 := by
    obtain ⟨n, rfl⟩ := ρ.surjective m
    simp only [ρ.injective.eq_iff]
    fin_cases n <;> simp
  have hangle := row_key_angle_eq_dihedral P
  have hactive (z : ℤ) : Real.pi / dihedral v (ρ 0) (ρ 1) ≠ z := by
    rw [← hangle, row_key_angle P]
    exact P.active z
  set A := mirrorFoot v ρ P.s with hA
  set B := activeFoot v ρ P.t with hB
  have hback : A - B = ((L / 2) ^ 2 * μ) • (grad v (ρ 2) + grad v (ρ 3)) := by
    rw [← neg_sub, hray, ← smul_neg, eq_neg_of_add_eq_zero_left balance, neg_neg]
  have hsize : dist (reflectFace v (ρ 2) A) (reflectFace v (ρ 3) A) = L := by
    have ek := bary_sub v (ρ 2) A B
    have el := bary_sub v (ρ 3) A B
    rw [b₂, sub_zero, hback, real_inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq] at ek
    rw [b₃, sub_zero, hback, real_inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_comm (grad v (ρ 2))] at el
    have h1 : reflectFace v (ρ 2) A - reflectFace v (ρ 3) A =
        (2 * bary v (ρ 3) A / ‖grad v (ρ 3)‖ ^ 2) • grad v (ρ 3) -
          (2 * bary v (ρ 2) A / ‖grad v (ρ 2)‖ ^ 2) • grad v (ρ 2) := by
      rw [reflectFace, reflectFace]
      abel
    have hn := norm_add_sq_real (grad v (ρ 2)) (grad v (ρ 3))
    have h2 := Real.sin_sq_add_cos_sq (dihedral v (ρ 2) (ρ 3))
    rw [← hsinQ] at h2
    rw [dist_eq_norm, h1, ← sq_eq_sq₀ (norm_nonneg _) hL.le, norm_sub_sq_real, norm_smul,
      norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_comm (grad v (ρ 2)), ek, el]
    set g := ‖grad v (ρ 2)‖
    set h := ‖grad v (ρ 3)‖
    set s := ⟪grad v (ρ 2), grad v (ρ 3)⟫
    have h3 : L ^ 2 / 4 * (g ^ 2 + 2 * s + h ^ 2) = Q ^ 2 := by
      rw [← hn, ← hnormal]
      ring
    have h4 : g ^ 2 * h ^ 2 - s ^ 2 = g ^ 2 * h ^ 2 * Q ^ 2 := by
      rw [hcosG]
      linear_combination -(g ^ 2 * h ^ 2) * h2
    have h5 : (2 * ((L / 2) ^ 2 * μ * (s + h ^ 2)) / h ^ 2) ^ 2 * h ^ 2 -
        2 * (2 * ((L / 2) ^ 2 * μ * (s + h ^ 2)) / h ^ 2 *
          (2 * ((L / 2) ^ 2 * μ * (g ^ 2 + s)) / g ^ 2 * s)) +
        (2 * ((L / 2) ^ 2 * μ * (g ^ 2 + s)) / g ^ 2) ^ 2 * g ^ 2 =
        4 * ((L / 2) ^ 2 * μ) ^ 2 * (g ^ 2 + 2 * s + h ^ 2) * (g ^ 2 * h ^ 2 - s ^ 2) /
          (g ^ 2 * h ^ 2) := by
      field_simp
      ring
    rw [h5, h4, mul_comm (g ^ 2 * h ^ 2) (Q ^ 2), ← mul_assoc,
      mul_div_cancel_right₀ _ (by positivity)]
    linear_combination (L ^ 2 * μ ^ 2 * Q ^ 2) * h3 + L ^ 2 * (μ * Q ^ 2 + 1) * hμ1
  obtain ⟨-, i₁, i₂, -, hall⟩ := P.cycle_feasible
  have hcl : dist A P.cycle.2.1 + dist P.cycle.2.1 P.cycle.2.2 + dist P.cycle.2.2 A = L := by
    have h1 := P.cycle_clock
    rw [trianglePerimeter, P.cycle_contact] at h1
    exact h1
  have hk := (hall (ρ 2)).resolve_left fun h => by
    rw [P.cycle_contact, mem_faces] at h
    exact a₂.ne' h
  have hl := (hall (ρ 3)).resolve_left fun h => by
    rw [P.cycle_contact, mem_faces] at h
    exact a₃.ne' h
  simp only [mem_faces] at hk hl
  have short {x y : Point} (hx : bary v (ρ 2) x = 0) (hy : bary v (ρ 3) y = 0) :
      L ≤ dist A x + dist x y + dist y A := by
    have e1 := dist_reflectFace hv (ρ 2) A x
    have e2 := dist_reflectFace hv (ρ 3) y A
    rw [reflectFace_of_mem hx] at e1
    rw [reflectFace_of_mem hy] at e2
    linarith [dist_triangle (reflectFace v (ρ 2) A) x (reflectFace v (ρ 3) A),
      dist_triangle x y (reflectFace v (ρ 3) A)]
  obtain ⟨p, q, hp, hq, hpk, hql, hper⟩ : ∃ p q : Point, Inside v p ∧ Inside v q ∧
      bary v (ρ 2) p = 0 ∧ bary v (ρ 3) q = 0 ∧ dist A p + dist p q + dist q A = L := by
    rcases hk with hk | hk <;> rcases hl with hl | hl
    · refine ⟨_, _, i₁, i₁, hk, hl, le_antisymm ?_ (short hk hl)⟩
      rw [dist_self]
      linarith [dist_triangle P.cycle.2.1 P.cycle.2.2 A]
    · exact ⟨_, _, i₁, i₂, hk, hl, hcl⟩
    · refine ⟨_, _, i₂, i₁, hk, hl, ?_⟩
      linarith [dist_comm A P.cycle.2.1, dist_comm P.cycle.2.1 P.cycle.2.2,
        dist_comm P.cycle.2.2 A]
    · refine ⟨_, _, i₂, i₂, hk, hl, le_antisymm ?_ (short hk hl)⟩
      rw [dist_self]
      linarith [dist_triangle A P.cycle.2.1 P.cycle.2.2]
  refine ⟨p, q, _,
    { independent := hv
      cover := hcover
      ne_ij := hinj 0 1 (by decide)
      ne_ik := hinj 0 2 (by decide)
      ne_il := hinj 0 3 (by decide)
      ne_jk := hinj 1 2 (by decide)
      ne_jl := hinj 1 3 (by decide)
      ne_kl := hinj 2 3 (by decide)
      pos := hL
      A_i := a₀
      A_j := a₁
      A_k := a₂
      A_l := a₃
      B_i := b₀
      B_j := b₁
      B_k := b₂
      B_l := b₃
      scale := hκ
      ray := hray
      balance := balance
      total := htotal
      oblique := horth
      size := hsize
      P_in := hp
      Q_in := hq
      P_k := hpk
      Q_l := hql
      perimeter := hper
      least := fun u hu => P.cycle_clock ▸ P.cycle_least u hu
      active := hactive }⟩

/-- The least triangle of a two-mirror row with a frozen angle that is not optical. -/
theorem mirrorTriangle_of_row (P : PhysicalRow v hv L hL)
    (h : PeriodicTrace.RegularTwoMirror P.row) :
    ∃ (p q : Point) (κ : ℝ),
      MirrorTriangle v (P.ρ 0) (P.ρ 1) (P.ρ 2) (P.ρ 3) (mirrorFoot v P.ρ P.s)
        (activeFoot v P.ρ P.t) p q κ L ∧
      RegularAngle v (P.ρ 0) (P.ρ 1) (mirrorFoot v P.ρ P.s) (activeFoot v P.ρ P.t) := by
  obtain ⟨hC, hreg⟩ := h
  obtain ⟨p, q, κ, T⟩ := leastTriangle_of_row P hC
  have hQ0 := P.row.key.Qpos
  set Q := P.row.key.Q with hQ
  set w := periodVertices v L hL with hw
  have hwi : AffineIndependent ℝ w := affineIndependent_periodVertices hv L hL
  set ρ := P.ρ
  have hc : 0 < 2 / L := by positivity
  have hgrad (m : Face) : grad w m = (L / 2) • grad v m := by
    have h1 : grad w m = (2 / L)⁻¹ • grad v m := grad_smul v hv hc m
    rw [h1, inv_div]
  have hN (m : Face) : toLp 2 (baryNormal w m) = -((L / 2) • grad v m) := by
    rw [baryNormal_eq_outwardGradient w hwi, CumulativeOrders.outwardGradient, toLp_ofLp, hgrad]
  have hnormal : L / 2 * ‖grad v (ρ 2) + grad v (ρ 3)‖ = Q := by
    have h1 : ‖toLp 2 (baryNormal w (ρ 2) + baryNormal w (ρ 3))‖ = Q := by
      rw [← len_toLp_norm, hQ, row_key_Q]
    rwa [toLp_add, hN, hN, ← neg_add, ← smul_add, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)] at h1
  have balance := T.balance
  have hray := T.ray
  have hκ := T.scale
  have hangle : P.row.key.angle = dihedral v (ρ 0) (ρ 1) := row_key_angle_eq_dihedral P
  set A := mirrorFoot v ρ P.s with hA
  set B := activeFoot v ρ P.t with hB
  refine ⟨p, q, κ, T, areaFrozenAngle v L hL P.ρ P.row.key, P.frozen_chart, ?_, ?_⟩
  · have h1 := row_frozen_sin P
    have h2 (n : Face) : rowArea P n = L / 2 * ‖grad v (ρ n)‖ := by
      rw [rowArea, len_baryNormal_norm _ hwi, hgrad, norm_smul,
        Real.norm_of_nonneg (by positivity)]
    have h3 := cos_dihedral hv (ρ 0) (ρ 1)
    have h5 : ‖B - A‖ = κ * (2 / L * Q) := by
      rw [hray, eq_neg_of_add_eq_zero_left balance, norm_smul, norm_neg,
        Real.norm_of_nonneg hκ.le, ← hnormal]
      field_simp
    rw [h1, h5, ← hQ, h2, h2, hangle, hray, real_inner_smul_left, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_comm (grad v (ρ 0)), h3]
    field_simp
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
