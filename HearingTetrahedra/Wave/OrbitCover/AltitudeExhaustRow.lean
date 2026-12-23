import HearingTetrahedra.Wave.OrbitCover.RowMirrorTriangle
import HearingTetrahedra.Wave.RowEvaluation.KeySkew

/-!
# The altitude behind an altitude row

A row with unit resultant and an optical frozen angle has period twice the altitude of its
second active face, and the first active face is tied. An apex row, that is, a row whose
resultant is less than one, whose edges are orthogonal, whose frozen angle is not zero and which
has no open feet, starts at a vertex.
-/

noncomputable section

open Set WithLp Matrix
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.ActiveRow HearingTetrahedra.Inverse HearingTetrahedra.AreaNormals
open Geometry HearingTetrahedra.Wave.FirstArrival
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

/-- Three nonzero orthogonal vectors span the space. -/
theorem inner_eq_zero_of_orthogonal {e d w g x : Point} (he : e ≠ 0) (hd : d ≠ 0) (hw : w ≠ 0)
    (hed : ⟪e, d⟫ = 0) (hew : ⟪e, w⟫ = 0) (hdw : ⟪d, w⟫ = 0) (hge : ⟪g, e⟫ = 0)
    (hgd : ⟪g, d⟫ = 0) (hx : ⟪w, x⟫ = 0) : ⟪g, x⟫ = 0 := by
  have hli : LinearIndependent ℝ ![e, d, w] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun i => ?_) fun i j hij => ?_
    · fin_cases i
      exacts [he, hd, hw]
    · fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hed, hew, (real_inner_comm _ _).trans hed, absurd rfl hij, hdw,
        (real_inner_comm _ _).trans hew, (real_inner_comm _ _).trans hdw, absurd rfl hij]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Point := by simp
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hw2 : ⟪w, w⟫ ≠ 0 := inner_self_ne_zero.mpr hw
  have key : g = (⟪g, w⟫ / ⟪w, w⟫) • w := by
    refine InnerProductSpace.ext_inner_right_basis b fun i => ?_
    rw [show b i = ![e, d, w] i by
      simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank], real_inner_smul_left]
    fin_cases i
    · change ⟪g, e⟫ = _ * ⟪w, e⟫
      rw [hge, real_inner_comm e w, hew, mul_zero]
    · change ⟪g, d⟫ = _ * ⟪w, d⟫
      rw [hgd, real_inner_comm d w, hdw, mul_zero]
    · change ⟪g, w⟫ = _ * ⟪w, w⟫
      rw [div_mul_cancel₀ _ hw2]
  rw [key, real_inner_smul_left, hx, mul_zero]

variable {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}

/-- The gradients of the normalized vertices. -/
theorem grad_period (hv : AffineIndependent ℝ v) (hL : 0 < L) (m : Face) :
    grad (periodVertices v L hL) m = (L / 2) • grad v m := by
  have h1 : grad (periodVertices v L hL) m = (2 / L)⁻¹ • grad v m :=
    grad_smul v hv (by positivity) m
  rw [h1, inv_div]

/-- The gradients of the active and mirror faces balance. -/
theorem row_balance (P : PhysicalRow v hv L hL) :
    grad v (P.ρ 0) + grad v (P.ρ 1) = -(grad v (P.ρ 2) + grad v (P.ρ 3)) := by
  have h1 := (Equiv.sum_comp P.ρ (grad v)).trans (grad_sum v)
  rw [Fin.sum_univ_four] at h1
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← h1]
  abel

/-- The resultant of a row. -/
theorem row_resultant (P : PhysicalRow v hv L hL) :
    L / 2 * ‖grad v (P.ρ 0) + grad v (P.ρ 1)‖ = P.row.key.Q := by
  have hwi := affineIndependent_periodVertices hv L hL
  have hN (m : Face) : toLp 2 (baryNormal (periodVertices v L hL) m) =
      -((L / 2) • grad v m) := by
    rw [baryNormal_eq_outwardGradient _ hwi, CumulativeOrders.outwardGradient, toLp_ofLp,
      grad_period hv hL]
  rw [row_key_Q, len_toLp_norm, toLp_add, hN, hN, ← neg_add, ← smul_add, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity), row_balance P, norm_neg]

/-- The displacement between the two feet of a row. -/
theorem row_displacement (P : PhysicalRow v hv L hL) :
    ∃ κ : ℝ, 0 < κ ∧ activeFoot v P.ρ P.t - mirrorFoot v P.ρ P.s =
      κ • (grad v (P.ρ 0) + grad v (P.ρ 1)) ∧
      footDisplacement (periodVertices v L hL) P.ρ P.s P.t =
        ofLp ((2 / L) • (activeFoot v P.ρ P.t - mirrorFoot v P.ρ P.s)) := by
  have hwi := affineIndependent_periodVertices hv L hL
  have hN (m : Face) : toLp 2 (baryNormal (periodVertices v L hL) m) =
      -((L / 2) • grad v m) := by
    rw [baryNormal_eq_outwardGradient _ hwi, CumulativeOrders.outwardGradient, toLp_ofLp,
      grad_period hv hL]
  obtain ⟨μ, hμ⟩ := P.radial
  have hlevel := foot_level _ hwi P.ρ P.s P.t
  rw [hμ, smul_dotProduct, smul_eq_mul, ← len_sq, ← row_key_Q] at hlevel
  have hμ0 : 0 < μ :=
    pos_of_mul_pos_left (by rw [hlevel]; exact one_pos) (sq_nonneg P.row.key.Q)
  have hdisp : footDisplacement (periodVertices v L hL) P.ρ P.s P.t =
      ofLp ((2 / L) • (activeFoot v P.ρ P.t - mirrorFoot v P.ρ P.s)) := by
    rw [footDisplacement]
    congr 1
    simp only [periodVertices, dilate, activeFoot, mirrorFoot]
    module
  refine ⟨(L / 2) ^ 2 * μ, by positivity, ?_, hdisp⟩
  have h1 := congrArg (toLp 2) (hdisp.symm.trans hμ)
  rw [toLp_ofLp, toLp_smul, toLp_add, hN, hN] at h1
  have h2 : activeFoot v P.ρ P.t - mirrorFoot v P.ρ P.s =
      (L / 2) • ((2 / L) • (activeFoot v P.ρ P.t - mirrorFoot v P.ρ P.s)) := by
    rw [smul_smul, div_mul_div_comm, mul_comm L 2, div_self (by positivity), one_smul]
  rw [h2, h1, row_balance P]
  module

/-- The sine of the frozen angle of a row. -/
theorem row_frozen (P : PhysicalRow v hv L hL) :
    Real.sin (areaFrozenAngle v L hL P.ρ P.row.key) * (P.row.key.Q * ‖grad v (P.ρ 0)‖) =
      L / 2 * ⟪grad v (P.ρ 0), grad v (P.ρ 0) + grad v (P.ρ 1)⟫ := by
  have hwi := affineIndependent_periodVertices hv L hL
  have h2 (n : Face) : rowArea P n = L / 2 * ‖grad v (P.ρ n)‖ := by
    rw [rowArea, len_baryNormal_norm _ hwi, grad_period hv hL, norm_smul,
      Real.norm_of_nonneg (by positivity)]
  have h3 := cos_dihedral hv (P.ρ 0) (P.ρ 1)
  rw [← row_key_angle_eq_dihedral P] at h3
  have hQ := P.row.key.Qpos.ne'
  rw [row_frozen_sin P, h2, h2, inner_add_right, h3, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The gradients of the active faces are ordered. -/
theorem row_sorted (P : PhysicalRow v hv L hL) : ‖grad v (P.ρ 0)‖ ≤ ‖grad v (P.ρ 1)‖ := by
  have hArea (i : Face) : ‖grad v i‖ = faceArea v i / (3 * TetraGram.volume v) :=
    (len_baryNormal_norm v hv i).symm.trans (len_bary v hv i)
  have hvpos : 0 < 3 * TetraGram.volume v := by positivity [volume_pos v hv]
  rw [hArea, hArea]
  exact (div_le_div_iff_of_pos_right hvpos).mpr P.active_sorted

/-- The period and the tie of a row with unit resultant and an optical frozen angle. -/
theorem tied_of_row (P : PhysicalRow v hv L hL) (hQ : P.row.key.Q = 1) (hp : P.row.fixed.isPole) :
    L = 2 * altitude v (P.ρ 1) ∧
      ‖grad v (P.ρ 0)‖ ^ 2 = -(2 * ⟪grad v (P.ρ 0), grad v (P.ρ 1)⟫) := by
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
  obtain ⟨-, ht⟩ := feet_mem P (P.feet.openFeet hopen)
  obtain ⟨κ, hκ, hray, -⟩ := row_displacement P
  have hne : P.ρ 0 ≠ P.ρ 1 := P.ρ.injective.ne (by decide)
  have h02 : P.ρ 0 ≠ P.ρ 2 := P.ρ.injective.ne (by decide)
  have h03 : P.ρ 0 ≠ P.ρ 3 := P.ρ.injective.ne (by decide)
  have g0 := norm_pos_iff.mpr (grad_ne_zero hv (P.ρ 0))
  have g1 := norm_pos_iff.mpr (grad_ne_zero hv (P.ρ 1))
  have hB : 0 < ⟪grad v (P.ρ 0), grad v (P.ρ 0) + grad v (P.ρ 1)⟫ := by
    have h1 := bary_sub (v := v) (P.ρ 0) (activeFoot v P.ρ P.t) (mirrorFoot v P.ρ P.s)
    rw [activeFoot, bary_line hv, if_pos rfl, if_neg hne, mirrorFoot, bary_line hv, if_neg h02,
      if_neg h03, ← activeFoot, ← mirrorFoot, hray, real_inner_smul_right] at h1
    have h2 : 0 < κ * ⟪grad v (P.ρ 0), grad v (P.ρ 0) + grad v (P.ρ 1)⟫ := by
      rw [← h1]
      linarith [ht.2]
    exact (mul_pos_iff_of_pos_left hκ).mp h2
  have hfro := row_frozen P
  set β := P.row.key.angle with hβdef
  set φ := areaFrozenAngle v L hL P.ρ P.row.key with hφdef
  have hchart := abs_lt.mp P.frozen_chart
  rw [← hφdef] at hchart
  have hφ0 : 0 < φ := by
    have h1 : 0 < Real.sin φ := by
      have h2 : 0 < Real.sin φ * (P.row.key.Q * ‖grad v (P.ρ 0)‖) := by
        rw [hfro]
        positivity
      exact (mul_pos_iff_of_pos_right (mul_pos P.row.key.Qpos g0)).mp h2
    by_contra! h2
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le h2 (by linarith [Real.pi_pos])]
  have hφ : φ = Real.pi / 2 - β := by
    have hden : P.row.key.den (Real.tan φ) = 0 := by
      by_contra h0
      rw [P.frozen_computed, areaFrozen, frozenOfAngle, dif_neg h0] at hp
      exact hp
    have hβ0 : 0 < β := P.row.key.anglePos
    rw [Key.den, Real.arctan_tan hchart.1 hchart.2, Key.nu, ← hβdef, sub_eq_zero,
      ← Real.cos_sub_two_pi (Real.pi * (Real.pi / β))] at hden
    have hhalf : φ ≤ β / 2 := P.frozen_le_half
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
  have hres := row_resultant P
  have hcos := cos_dihedral hv (P.ρ 0) (P.ρ 1)
  rw [← row_key_angle_eq_dihedral P, ← hβdef] at hcos
  rw [hφ, Real.sin_pi_div_two_sub, hQ, one_mul, inner_add_right, real_inner_self_eq_norm_sq,
    hcos] at hfro
  rw [hQ] at hres
  have hsum := norm_add_sq_real (grad v (P.ρ 0)) (grad v (P.ρ 1))
  rw [hcos] at hsum
  set a := ‖grad v (P.ρ 0)‖
  set b := ‖grad v (P.ρ 1)‖
  set q := ‖grad v (P.ρ 0) + grad v (P.ρ 1)‖
  set C := Real.cos β
  have hC : C < 1 := by
    have h1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨P.row.key.anglePos.le, P.row.key.angleLt.le⟩ P.row.key.anglePos
    rwa [Real.cos_zero] at h1
  have hC0 : 0 ≤ C := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [P.row.key.anglePos, Real.pi_pos]) hβ.2.le
  have hq0 : 0 < q := (mul_pos_iff_of_pos_left (by positivity : 0 < L / 2)).mp (by
    rw [hres]; exact one_pos)
  have h1 : a = (b + q) * C := by
    have h2 : a * (L / 2) * (a - (b + q) * C) = 0 := by
      linear_combination -hfro - C * a * hres
    have := (mul_eq_zero.mp h2).resolve_left (by positivity)
    linarith
  have h2 : (q - b) * ((q + b) * (1 - C ^ 2)) = 0 := by
    rw [h1] at hsum
    linear_combination hsum
  have h3 : q = b := by
    have h4 : 0 < (q + b) * (1 - C ^ 2) := mul_pos (by linarith) (by nlinarith)
    have := (mul_eq_zero.mp h2).resolve_right h4.ne'
    linarith
  constructor
  · rw [altitude]
    change L = 2 * b⁻¹
    rw [h3] at hres
    field_simp
    linarith
  · rw [hcos, h1, h3]
    ring

/-- A row whose frozen angle vanishes has the planar wall value. -/
theorem zeroAngle_of_row (P : PhysicalRow v hv L hL)
    (h : areaFrozenAngle v L hL P.ρ P.row.key = 0) : P.row.fixed.isZeroAngle := by
  have hden : P.row.key.den (Real.tan (areaFrozenAngle v L hL P.ρ P.row.key)) ≠ 0 := by
    rw [h, Real.tan_zero, Key.den, Real.arctan_zero, mul_zero, Real.cos_zero]
    intro h0
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (Real.pi * P.row.key.nu)).mp (by linarith)
    refine P.row.key.active (2 * n) ?_
    have h1 : Real.pi * (P.row.key.nu - 2 * n) = 0 := by linear_combination -hn
    have h2 := (mul_eq_zero.mp h1).resolve_left Real.pi_pos.ne'
    push_cast
    rw [Key.nu] at h2
    linarith
  rw [P.frozen_computed, areaFrozen, frozenOfAngle, dif_neg hden]
  exact h

/-- The length of the chord between the two reflections of the first foot. -/
theorem chord_of_row (P : PhysicalRow v hv L hL) {κ : ℝ} (hκ : 0 < κ)
    (hray : activeFoot v P.ρ P.t - mirrorFoot v P.ρ P.s =
      κ • (grad v (P.ρ 0) + grad v (P.ρ 1))) :
    dist (reflectFace v (P.ρ 2) (mirrorFoot v P.ρ P.s))
      (reflectFace v (P.ρ 3) (mirrorFoot v P.ρ P.s)) = L := by
  have hinj (a b : Face) (hab : a ≠ b) : P.ρ a ≠ P.ρ b := P.ρ.injective.ne hab
  set A := mirrorFoot v P.ρ P.s with hA
  set B := activeFoot v P.ρ P.t with hB
  have b₂ : bary v (P.ρ 2) B = 0 := by
    rw [hB, activeFoot, bary_line hv, if_neg (hinj 2 0 (by decide)),
      if_neg (hinj 2 1 (by decide))]
    ring
  have b₃ : bary v (P.ρ 3) B = 0 := by
    rw [hB, activeFoot, bary_line hv, if_neg (hinj 3 0 (by decide)),
      if_neg (hinj 3 1 (by decide))]
    ring
  have hback : A - B = κ • (grad v (P.ρ 2) + grad v (P.ρ 3)) := by
    rw [← neg_sub, hray, row_balance P, smul_neg, neg_neg]
  have hone : κ * ‖grad v (P.ρ 2) + grad v (P.ρ 3)‖ ^ 2 = 1 := by
    have h1 := bary_sub (v := v) (P.ρ 0) B A
    have h2 := bary_sub (v := v) (P.ρ 1) B A
    have h3 : ⟪grad v (P.ρ 0) + grad v (P.ρ 1), B - A⟫ = 1 := by
      rw [inner_add_left, ← h1, ← h2, hB, hA, activeFoot, mirrorFoot, bary_line hv, bary_line hv,
        bary_line hv, bary_line hv, if_pos rfl, if_neg (hinj 0 1 (by decide)),
        if_neg (hinj 0 2 (by decide)), if_neg (hinj 0 3 (by decide)), if_pos rfl,
        if_neg (hinj 1 0 (by decide)), if_neg (hinj 1 2 (by decide)),
        if_neg (hinj 1 3 (by decide))]
      ring
    rwa [hray, real_inner_smul_right, real_inner_self_eq_norm_sq, row_balance P, norm_neg] at h3
  have hres := row_resultant P
  rw [row_balance P, norm_neg] at hres
  have hcosG := cos_dihedral hv (P.ρ 2) (P.ρ 3)
  have hsinQ : P.row.key.Q = Real.sin (dihedral v (P.ρ 2) (P.ρ 3)) := by
    rw [row_key_mirror_sin P, rowMirrorAngle_eq_dihedral P]
  have hnk := norm_pos_iff.mpr (grad_ne_zero hv (P.ρ 2))
  have hnl := norm_pos_iff.mpr (grad_ne_zero hv (P.ρ 3))
  have ek := bary_sub (v := v) (P.ρ 2) A B
  have el := bary_sub (v := v) (P.ρ 3) A B
  rw [b₂, sub_zero, hback, real_inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq] at ek
  rw [b₃, sub_zero, hback, real_inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_comm (grad v (P.ρ 2))] at el
  have h1 : reflectFace v (P.ρ 2) A - reflectFace v (P.ρ 3) A =
      (2 * bary v (P.ρ 3) A / ‖grad v (P.ρ 3)‖ ^ 2) • grad v (P.ρ 3) -
        (2 * bary v (P.ρ 2) A / ‖grad v (P.ρ 2)‖ ^ 2) • grad v (P.ρ 2) := by
    rw [reflectFace, reflectFace]
    abel
  have hn := norm_add_sq_real (grad v (P.ρ 2)) (grad v (P.ρ 3))
  have h2 := Real.sin_sq_add_cos_sq (dihedral v (P.ρ 2) (P.ρ 3))
  rw [← hsinQ] at h2
  rw [hn] at hone
  have h3 := congrArg (fun x : ℝ => x ^ 2) hres
  simp only [mul_pow, hn] at h3
  rw [dist_eq_norm, h1, ← sq_eq_sq₀ (norm_nonneg _) hL.le, norm_sub_sq_real, norm_smul,
    norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_comm (grad v (P.ρ 2)), ek, el]
  set g := ‖grad v (P.ρ 2)‖
  set h := ‖grad v (P.ρ 3)‖
  set s := ⟪grad v (P.ρ 2), grad v (P.ρ 3)⟫
  set Q := P.row.key.Q
  have h4 : g ^ 2 * h ^ 2 - s ^ 2 = g ^ 2 * h ^ 2 * Q ^ 2 := by
    rw [hcosG]
    linear_combination -(g ^ 2 * h ^ 2) * h2
  have h5 : (2 * (κ * (s + h ^ 2)) / h ^ 2) ^ 2 * h ^ 2 -
      2 * (2 * (κ * (s + h ^ 2)) / h ^ 2 * (2 * (κ * (g ^ 2 + s)) / g ^ 2 * s)) +
      (2 * (κ * (g ^ 2 + s)) / g ^ 2) ^ 2 * g ^ 2 =
      4 * κ ^ 2 * (g ^ 2 + 2 * s + h ^ 2) * (g ^ 2 * h ^ 2 - s ^ 2) / (g ^ 2 * h ^ 2) := by
    field_simp
    ring
  rw [h5, h4, mul_comm (g ^ 2 * h ^ 2) (Q ^ 2), ← mul_assoc,
    mul_div_cancel_right₀ _ (by positivity)]
  linear_combination 4 * κ * Q ^ 2 * hone - 4 * κ * h3 + L ^ 2 * hone

/-- The cycle of a row has a point of the first mirror face on the chord between the two
reflections of the first foot. -/
theorem exists_reflected_point (P : PhysicalRow v hv L hL)
    (a₂ : 0 < bary v (P.ρ 2) (mirrorFoot v P.ρ P.s))
    (a₃ : 0 < bary v (P.ρ 3) (mirrorFoot v P.ρ P.s))
    (hsize : dist (reflectFace v (P.ρ 2) (mirrorFoot v P.ρ P.s))
      (reflectFace v (P.ρ 3) (mirrorFoot v P.ρ P.s)) = L) :
    ∃ p, Inside v p ∧ p ∈ segment ℝ (reflectFace v (P.ρ 2) (mirrorFoot v P.ρ P.s))
      (reflectFace v (P.ρ 3) (mirrorFoot v P.ρ P.s)) := by
  set A := mirrorFoot v P.ρ P.s with hA
  obtain ⟨-, i₁, i₂, -, hall⟩ := P.cycle_feasible
  have hcl : dist A P.cycle.2.1 + dist P.cycle.2.1 P.cycle.2.2 + dist P.cycle.2.2 A = L := by
    have h1 := P.cycle_clock
    rwa [trianglePerimeter, P.cycle_contact] at h1
  have hk := (hall (P.ρ 2)).resolve_left fun h => by
    rw [P.cycle_contact, mem_faces] at h
    exact a₂.ne' h
  have hl := (hall (P.ρ 3)).resolve_left fun h => by
    rw [P.cycle_contact, mem_faces] at h
    exact a₃.ne' h
  simp only [mem_faces] at hk hl
  have key {x y : Point} (hx : bary v (P.ρ 2) x = 0) (hy : bary v (P.ρ 3) y = 0)
      (hle : dist A x + dist x y + dist y A ≤ L) :
      x ∈ segment ℝ (reflectFace v (P.ρ 2) A) (reflectFace v (P.ρ 3) A) := by
    have e1 := dist_reflectFace hv (P.ρ 2) A x
    have e2 := dist_reflectFace hv (P.ρ 3) y A
    rw [reflectFace_of_mem hx] at e1
    rw [reflectFace_of_mem hy] at e2
    refine mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp (le_antisymm ?_
      (dist_triangle _ _ _)))
    linarith [dist_triangle x y (reflectFace v (P.ρ 3) A)]
  rcases hk with hk | hk <;> rcases hl with hl | hl
  · refine ⟨_, i₁, key hk hl ?_⟩
    rw [dist_self]
    linarith [dist_triangle P.cycle.2.1 P.cycle.2.2 A]
  · exact ⟨_, i₁, key hk hl hcl.le⟩
  · refine ⟨_, i₂, key hk hl ?_⟩
    linarith [dist_comm A P.cycle.2.1, dist_comm P.cycle.2.1 P.cycle.2.2,
      dist_comm P.cycle.2.2 A]
  · refine ⟨_, i₂, key hk hl ?_⟩
    rw [dist_self]
    linarith [dist_triangle A P.cycle.2.1 P.cycle.2.2]

/-- A row whose resultant is less than one, whose edges are orthogonal and whose frozen angle is
not zero starts at a vertex if it has no open feet. -/
theorem apex_of_row (P : PhysicalRow v hv L hL) (hskew : P.row.key.skew = 1)
    (hz : areaFrozenAngle v L hL P.ρ P.row.key ≠ 0)
    (hfeet : ¬ Nonempty (OpenOppositeFeet (periodVertices v L hL) P.ρ)) :
    ∃ b, P.cycle.1 = v b := by
  obtain ⟨κ, hκ, hray, hdisp⟩ := row_displacement P
  have hinj (a b : Face) (hab : a ≠ b) : P.ρ a ≠ P.ρ b := P.ρ.injective.ne hab
  have hin := P.cycle_feasible.1
  rw [P.cycle_contact] at hin
  have s0 := hin (P.ρ 3)
  have s1 := hin (P.ρ 2)
  rw [mirrorFoot, bary_line hv, if_neg (hinj 3 2 (by decide)), if_pos rfl] at s0
  rw [mirrorFoot, bary_line hv, if_neg (hinj 2 3 (by decide)), if_pos rfl] at s1
  rcases s0.eq_or_lt with h0 | s0
  · refine ⟨P.ρ 2, ?_⟩
    rw [P.cycle_contact, mirrorFoot, show P.s = 0 by linarith, zero_smul, add_zero]
  rcases s1.eq_or_lt with h1 | s1
  · refine ⟨P.ρ 3, ?_⟩
    rw [P.cycle_contact, mirrorFoot, show P.s = 1 by linarith, one_smul, add_sub_cancel]
  exfalso
  set e : Point := v (P.ρ 3) - v (P.ρ 2) with he
  set w : Point := v (P.ρ 1) - v (P.ρ 0) with hw
  have hge (m : Face) (h2 : m ≠ P.ρ 2) (h3 : m ≠ P.ρ 3) : ⟪grad v m, e⟫ = 0 := by
    rw [he, ← bary_sub, bary_vertex v hv, bary_vertex v hv, if_neg h2, if_neg h3, sub_zero]
  have hgw (m : Face) (h2 : m ≠ P.ρ 0) (h3 : m ≠ P.ρ 1) : ⟪grad v m, w⟫ = 0 := by
    rw [hw, ← bary_sub, bary_vertex v hv, bary_vertex v hv, if_neg h2, if_neg h3, sub_zero]
  have e0 := hge _ (hinj 0 2 (by decide)) (hinj 0 3 (by decide))
  have e1 := hge _ (hinj 1 2 (by decide)) (hinj 1 3 (by decide))
  have w2 := hgw _ (hinj 2 0 (by decide)) (hinj 2 1 (by decide))
  have w3 := hgw _ (hinj 3 0 (by decide)) (hinj 3 1 (by decide))
  have hen : e ≠ 0 := sub_ne_zero.mpr (hv.injective.ne (hinj 3 2 (by decide)))
  have hwn : w ≠ 0 := sub_ne_zero.mpr (hv.injective.ne (hinj 1 0 (by decide)))
  have hew : ⟪e, w⟫ = 0 := by
    have h1 := RowEvaluation.row_skew_sq P (a := ‖e‖⁻¹ • e) (b := ‖w‖⁻¹ • w)
      (norm_smul_inv_norm (𝕜 := ℝ) hen) (norm_smul_inv_norm (𝕜 := ℝ) hwn)
      (by rw [real_inner_smul_right, e0, mul_zero]) (by rw [real_inner_smul_right, e1, mul_zero])
      (by rw [real_inner_smul_right, w2, mul_zero]) (by rw [real_inner_smul_right, w3, mul_zero])
    rw [hskew, real_inner_smul_left, real_inner_smul_right] at h1
    have h2 : (‖e‖⁻¹ * (‖w‖⁻¹ * ⟪e, w⟫)) ^ 2 = 0 := by linarith
    have h3 := (pow_eq_zero_iff two_ne_zero).mp h2
    have h4 := (mul_eq_zero.mp h3).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hen))
    exact (mul_eq_zero.mp h4).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hwn))
  set A := mirrorFoot v P.ρ P.s with hA
  set B := activeFoot v P.ρ P.t with hB
  have a₀ : bary v (P.ρ 0) A = 0 := by
    rw [hA, mirrorFoot, bary_line hv, if_neg (hinj 0 2 (by decide)),
      if_neg (hinj 0 3 (by decide))]
    ring
  have a₁ : bary v (P.ρ 1) A = 0 := by
    rw [hA, mirrorFoot, bary_line hv, if_neg (hinj 1 2 (by decide)),
      if_neg (hinj 1 3 (by decide))]
    ring
  have a₂ : 0 < bary v (P.ρ 2) A := by
    rw [hA, mirrorFoot, bary_line hv, if_pos rfl, if_neg (hinj 2 3 (by decide))]
    exact s1
  have a₃ : 0 < bary v (P.ρ 3) A := by
    rw [hA, mirrorFoot, bary_line hv, if_pos rfl, if_neg (hinj 3 2 (by decide))]
    exact s0
  have b₀ : bary v (P.ρ 0) B = 1 - P.t := by
    rw [hB, activeFoot, bary_line hv, if_pos rfl, if_neg (hinj 0 1 (by decide))]
    ring
  have b₁ : bary v (P.ρ 1) B = P.t := by
    rw [hB, activeFoot, bary_line hv, if_pos rfl, if_neg (hinj 1 0 (by decide))]
    ring
  have b₂ : bary v (P.ρ 2) B = 0 := by
    rw [hB, activeFoot, bary_line hv, if_neg (hinj 2 0 (by decide)),
      if_neg (hinj 2 1 (by decide))]
    ring
  have b₃ : bary v (P.ρ 3) B = 0 := by
    rw [hB, activeFoot, bary_line hv, if_neg (hinj 3 0 (by decide)),
      if_neg (hinj 3 1 (by decide))]
    ring
  have r₀ := bary_sub (v := v) (P.ρ 0) B A
  have r₁ := bary_sub (v := v) (P.ρ 1) B A
  rw [a₀, b₀, hray, real_inner_smul_right, sub_zero] at r₀
  rw [a₁, b₁, hray, real_inner_smul_right, sub_zero] at r₁
  have g0 := norm_pos_iff.mpr (grad_ne_zero hv (P.ρ 0))
  have ht1 : P.t ≠ 1 := fun h => by
    have h1 := row_frozen P
    rw [h, sub_self] at r₀
    rw [(mul_eq_zero.mp r₀.symm).resolve_left hκ.ne', mul_zero] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_right (mul_pos P.row.key.Qpos g0).ne'
    have h3 := abs_lt.mp P.frozen_chart
    exact hz ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).mp h2)
  have ht0 : P.t ≠ 0 := fun h => by
    rw [h] at r₁
    have h1 := (mul_eq_zero.mp r₁.symm).resolve_left hκ.ne'
    have h2 := row_sorted P
    have h3 := norm_pos_iff.mpr (grad_ne_zero hv (P.ρ 1))
    have h4 := cos_dihedral hv (P.ρ 1) (P.ρ 0)
    have h5 := dihedral_mem_Ioo v hv _ _ (hinj 1 0 (by decide))
    have h6 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h5.1.le, h5.2.le⟩ h5.1
    rw [Real.cos_zero] at h6
    rw [inner_add_right, real_inner_self_eq_norm_sq, h4] at h1
    have h7 : ‖grad v (P.ρ 1)‖ * (‖grad v (P.ρ 1)‖ -
        ‖grad v (P.ρ 0)‖ * Real.cos (dihedral v (P.ρ 1) (P.ρ 0))) = 0 := by linarith
    have h8 := (mul_eq_zero.mp h7).resolve_left h3.ne'
    have h9 := mul_lt_mul_of_pos_left h6 g0
    linarith
  have horth : ⟪grad v (P.ρ 0) + grad v (P.ρ 1), e⟫ = 0 := by
    rw [inner_add_left, e0, e1, add_zero]
  have hortw : ⟪grad v (P.ρ 0) + grad v (P.ρ 1), w⟫ = 0 := by
    rw [row_balance P, inner_neg_left, inner_add_left, w2, w3, add_zero, neg_zero]
  suffices ht : 0 ≤ 1 - P.t ∧ 0 ≤ P.t by
    refine hfeet ⟨⟨P.s, P.t, ⟨by linarith, by linarith⟩, ⟨lt_of_le_of_ne ht.2 ht0.symm,
      lt_of_le_of_ne (by linarith) ht1⟩, ?_, ?_⟩⟩
    · have h1 : ⟪v (P.ρ 3) - v (P.ρ 2), B - A⟫ = 0 := by
        rw [hray, real_inner_smul_right, real_inner_comm, horth, mul_zero]
      have h2 : ⟪(2 / L) • (v (P.ρ 3) - v (P.ρ 2)), (2 / L) • (B - A)⟫ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, h1, mul_zero, mul_zero]
      rw [hdisp]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h2
      rw [← h2]
      simp only [periodVertices, dilate, smul_sub]
    · have h1 : ⟪v (P.ρ 1) - v (P.ρ 0), B - A⟫ = 0 := by
        rw [hray, real_inner_smul_right, real_inner_comm, hortw, mul_zero]
      have h2 : ⟪(2 / L) • (v (P.ρ 1) - v (P.ρ 0)), (2 / L) • (B - A)⟫ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, h1, mul_zero, mul_zero]
      rw [hdisp]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h2
      rw [← h2]
      simp only [periodVertices, dilate, smul_sub]
  have hback : A - B = κ • (grad v (P.ρ 2) + grad v (P.ρ 3)) := by
    rw [← neg_sub, hray, row_balance P, smul_neg, neg_neg]
  have ek := bary_sub (v := v) (P.ρ 2) A B
  have el := bary_sub (v := v) (P.ρ 3) A B
  rw [b₂, sub_zero, hback, real_inner_smul_right] at ek
  rw [b₃, sub_zero, hback, real_inner_smul_right] at el
  have hsize := chord_of_row P hκ hray
  obtain ⟨p, hp, hdist⟩ := exists_reflected_point P a₂ a₃ hsize
  rw [segment_eq_image_lineMap] at hdist
  obtain ⟨c, hc, hc'⟩ := hdist
  have n2 := norm_pos_iff.mpr (grad_ne_zero hv (P.ρ 2))
  have n3 := norm_pos_iff.mpr (grad_ne_zero hv (P.ρ 3))
  set c₂ := 2 * bary v (P.ρ 2) A / ‖grad v (P.ρ 2)‖ ^ 2 with hc₂
  set c₃ := 2 * bary v (P.ρ 3) A / ‖grad v (P.ρ 3)‖ ^ 2 with hc₃
  have hc20 : 0 < c₂ := by positivity
  have hc30 : 0 < c₃ := by positivity
  have hpA : p - A = -((1 - c) * c₂) • grad v (P.ρ 2) + -(c * c₃) • grad v (P.ρ 3) := by
    rw [← hc', AffineMap.lineMap_apply_module, reflectFace, reflectFace, ← hc₂, ← hc₃]
    module
  have hpw : ⟪w, p - A⟫ = 0 := by
    rw [hpA, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, w2,
      real_inner_comm, w3]
    ring
  have hα : 0 < bary v (P.ρ 0) p + bary v (P.ρ 1) p := by
    have h1 := bary_sub (v := v) (P.ρ 0) p A
    have h2 := bary_sub (v := v) (P.ρ 1) p A
    rw [a₀, sub_zero] at h1
    rw [a₁, sub_zero] at h2
    rw [h1, h2, ← inner_add_left, row_balance P, hpA, inner_neg_left, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm (grad v (P.ρ 2)),
      real_inner_comm (grad v (P.ρ 3))]
    have h3 : 0 < ⟪grad v (P.ρ 2), grad v (P.ρ 2) + grad v (P.ρ 3)⟫ := by
      rw [ek] at a₂
      exact (mul_pos_iff_of_pos_left hκ).mp a₂
    have h4 : 0 < ⟪grad v (P.ρ 3), grad v (P.ρ 2) + grad v (P.ρ 3)⟫ := by
      rw [el] at a₃
      exact (mul_pos_iff_of_pos_left hκ).mp a₃
    have h5 := mul_pos hc20 h3
    have h6 := mul_pos hc30 h4
    rcases hc.1.eq_or_lt with h7 | h7
    · rw [← h7]
      linarith
    · have h8 := mul_pos h7 h6
      have h9 := mul_nonneg (sub_nonneg.mpr hc.2) h5.le
      linarith
  have hD : B - A ≠ 0 := by
    intro h
    have h1 := bary_sub (v := v) (P.ρ 2) A B
    rw [show A - B = 0 by rw [← neg_sub, h, neg_zero], inner_zero_right, b₂] at h1
    linarith
  have hsum : ⟪grad v (P.ρ 0) + grad v (P.ρ 1), B - A⟫ = 1 := by
    rw [inner_add_left, ← bary_sub, ← bary_sub, a₀, a₁, b₀, b₁]
    ring
  have h0B : ⟪grad v (P.ρ 0), B - A⟫ = 1 - P.t := by rw [← bary_sub, a₀, b₀, sub_zero]
  have hrel := inner_eq_zero_of_orthogonal
    (g := grad v (P.ρ 0) - (1 - P.t) • (grad v (P.ρ 0) + grad v (P.ρ 1))) (x := p - A)
    hen hD hwn (by rw [hray, real_inner_smul_right, real_inner_comm, horth, mul_zero]) hew
    (by rw [hray, real_inner_smul_left, hortw, mul_zero])
    (by rw [inner_sub_left, real_inner_smul_left, horth, e0]; ring)
    (by rw [inner_sub_left, real_inner_smul_left, hsum, h0B]; ring) hpw
  rw [inner_sub_left, real_inner_smul_left, inner_add_left, ← bary_sub, ← bary_sub, a₀, a₁,
    sub_zero, sub_zero] at hrel
  have p0 := hp (P.ρ 0)
  have p1 := hp (P.ρ 1)
  constructor
  · by_contra! h
    have h1 := mul_neg_of_neg_of_pos h hα
    linarith
  · by_contra! h
    have h1 := mul_neg_of_neg_of_pos h hα
    linarith

end HearingTetrahedra.Wave.OrbitCover
