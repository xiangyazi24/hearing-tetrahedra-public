import HearingTetrahedra.FirstActive.TwoMirrorGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Acuteness of the two-mirror development

The ordered development of the two reflected contacts crosses the two face planes in the
prescribed order.  The two signed barycentric face distances on the developed segment therefore
force the inner product of the two face gradients to be strictly negative.  Equivalently, the
dihedral angle at the common foot is strictly less than a right angle.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram WedgeBounds
open InnerProductGeometry Real
open scoped RealInnerProductSpace Topology
open NormedSpace Filter

variable {a b c d : Face} {X Y Z : Point}

/-- The two-mirror minimization forces the two face gradients to have
negative inner product. -/
theorem grad_inner_neg {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z)
    (hmin : ∀ q : Triple, FeasibleTriangle v q →
      trianglePerimeter (X, Y, Z) ≤ trianglePerimeter q) :
    ⟪grad v c, grad v d⟫ < 0 := by
  let A := faceMirror v c X
  let B := faceMirror v d X
  let α := dist X Y / dist Y Z
  let β := dist X Z / dist Y Z
  have hdpos : 0 < dist Y Z := dist_pos.mpr cfg.Y_ne_Z
  have hα : 0 < α := div_pos (dist_pos.mpr cfg.X_ne_Y) hdpos
  have hβ : 0 < β := div_pos (dist_pos.mpr cfg.X_ne_Z) hdpos
  let D := 1 + α + β
  have hDpos : 0 < D := by dsimp only [D]; linarith
  let tY := α / D
  let tZ := (1 + α) / D
  have htY0 : 0 < tY := div_pos hα hDpos
  have htZ0 : 0 < tZ := div_pos (by linarith) hDpos
  have htZ1 : tZ < 1 := by
    have h := (div_lt_iff₀ hDpos).mpr (show 1 + α < 1 * D by dsimp only [D]; linarith)
    simpa [tZ] using h
  have htYtZ : tY < tZ := by
    by_contra hle
    have hge : tZ ≤ tY := le_of_not_gt hle
    have hmul : tZ * D ≤ tY * D := mul_le_mul_of_nonneg_right hge (le_of_lt hDpos)
    have h : tY * D < tZ * D := by
      dsimp only [tY, tZ]
      rw [div_mul_cancel₀ _ (ne_of_gt hDpos), div_mul_cancel₀ _ (ne_of_gt hDpos)]
      linarith
    linarith
  have hA := faceMirror_X_at_Y hv cfg hmin
  have hB := faceMirror_X_at_Z hv cfg hmin
  have hBA : B - A = D • (Z - Y) := by
    dsimp only [B, A, D, α, β]
    rw [hB, hA]
    module
  have hA_form : A = Y - α • (Z - Y) := by
    dsimp only [A, α]
    rw [hA, show Y - Z = -(Z - Y) by abel, smul_neg]
    abel
  have htYD : tY * D = α := by
    dsimp only [tY]
    exact div_mul_cancel₀ α (ne_of_gt hDpos)
  have htZD : tZ * D = 1 + α := by
    dsimp only [tZ]
    exact div_mul_cancel₀ (1 + α) (ne_of_gt hDpos)
  have hYeq : Y = (1 - tY) • A + tY • B := by
    have hone : (1 - tY) • A + tY • B = A + tY • (B - A) := by module
    rw [hone, hBA, hA_form, smul_smul, htYD]
    abel
  have hZeq : Z = (1 - tZ) • A + tZ • B := by
    have hone : (1 - tZ) • A + tZ • B = A + tZ • (B - A) := by module
    rw [hone, hBA, hA_form, smul_smul, htZD]
    have hZvec : Z = Y + (Z - Y) := by abel
    rw [hZvec, add_smul, one_smul]
    abel
  let bc := bary v c X
  let bd := bary v d X
  have hbc : 0 < bc := cfg.xc
  have hbd : 0 < bd := cfg.xd
  have hYbc : (1 - tY) * bary v c A + tY * bary v c B = 0 := by
    have h := bary_affine_comb v c (show (1 - tY) + tY = 1 by ring) A B
    rw [← h, ← hYeq]
    exact mem_faces.mp cfg.yc
  have hZbd : (1 - tZ) * bary v d A + tZ * bary v d B = 0 := by
    have h := bary_affine_comb v d (show (1 - tZ) + tZ = 1 by ring) A B
    rw [← h, ← hZeq]
    exact mem_faces.mp cfg.zd
  let G := ⟪grad v c, grad v d⟫
  have hAc : bary v c A = -bc := by
    dsimp only [A, bc]
    exact bary_faceMirror_self hv c X
  have hBc : bary v c B =
      bc - (2 * bd / ‖grad v d‖ ^ 2) * G := by
    dsimp only [B, bc, bd, G]
    exact bary_faceMirror_eq v c d X
  have hAd : bary v d A =
      bd - (2 * bc / ‖grad v c‖ ^ 2) * G := by
    dsimp only [A, bc, bd, G]
    rw [bary_faceMirror_eq v d c X, real_inner_comm]
  have hBd : bary v d B = -bd := by
    dsimp only [B, bd]
    exact bary_faceMirror_self hv d X
  have hgc2 : ‖grad v c‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (grad_ne_zero hv c))
  have hgd2 : ‖grad v d‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (grad_ne_zero hv d))
  have htYeq : tY * (2 * (bc - bd * G / ‖grad v d‖ ^ 2)) = bc := by
    have h := hYbc
    rw [hAc, hBc] at h
    field_simp [hgd2] at h
    field_simp [hgd2]
    ring_nf at h ⊢
    linarith
  let hZ := bc * G / ‖grad v c‖ ^ 2
  have htZeq : tZ * (2 * (bd - hZ)) = bd - 2 * hZ := by
    have h := hZbd
    rw [hAd, hBd] at h
    dsimp only [hZ]
    field_simp [hgc2] at h
    field_simp [hgc2]
    ring_nf at h ⊢
    linarith
  have hfApos : 0 < bd - 2 * hZ := by
    have h := hZbd
    rw [hAd, hBd] at h
    dsimp only [hZ]
    have hEq : (1 - tZ) * (bd - (2 * bc / ‖grad v c‖ ^ 2) * G) = tZ * bd := by
      linarith
    have hpos : 0 < (1 - tZ) * (bd - (2 * bc / ‖grad v c‖ ^ 2) * G) := by
      rw [hEq]
      exact mul_pos htZ0 hbd
    have hpos2 := pos_of_mul_pos_right hpos (by linarith : 0 ≤ 1 - tZ)
    have hcoef : (2 * bc / ‖grad v c‖ ^ 2) * G = 2 * hZ := by
      dsimp only [hZ]
      ring
    rwa [hcoef] at hpos2
  apply lt_of_not_ge
  intro hGnonneg
  have hZnonneg : 0 ≤ hZ := by
    dsimp only [hZ]
    exact div_nonneg (mul_nonneg (le_of_lt hbc) hGnonneg) (sq_nonneg _)
  let Dc := bc - bd * G / ‖grad v d‖ ^ 2
  have hDcpos : 0 < Dc := by
    have hprod : 0 < tY * (2 * Dc) := by
      rw [htYeq]
      exact hbc
    have h2 := pos_of_mul_pos_right hprod (le_of_lt htY0)
    linarith
  have hDcle : Dc ≤ bc := by
    dsimp only [Dc]
    have hsub : 0 ≤ bd * G / ‖grad v d‖ ^ 2 :=
      div_nonneg (mul_nonneg (le_of_lt hbd) hGnonneg) (sq_nonneg _)
    linarith
  have htY_ge_half : (1 / 2 : ℝ) ≤ tY := by
    have h1 : Dc ≤ tY * (2 * Dc) := by linarith [hDcle, htYeq]
    have h2 : Dc * 1 ≤ Dc * (2 * tY) := by
      calc
        Dc * 1 = Dc := by ring
        _ ≤ tY * (2 * Dc) := h1
        _ = Dc * (2 * tY) := by ring
    have h3 := le_of_mul_le_mul_left h2 hDcpos
    linarith
  let Dd := bd - hZ
  have hDdpos : 0 < Dd := by
    dsimp only [Dd]
    linarith [hfApos, hZnonneg]
  have hEqZ : (2 * tZ) * Dd = Dd - hZ := by
    dsimp only [Dd]
    calc
      (2 * tZ) * (bd - hZ) = tZ * (2 * (bd - hZ)) := by ring
      _ = bd - 2 * hZ := htZeq
      _ = bd - hZ - hZ := by ring
  have htZ_le_half : tZ ≤ 1 / 2 := by
    have hmul : (2 * tZ) * Dd ≤ 1 * Dd := by
      calc
        (2 * tZ) * Dd = Dd - hZ := hEqZ
        _ ≤ Dd := by linarith [hZnonneg]
        _ = 1 * Dd := by ring
    have h2le := le_of_mul_le_mul_right hmul hDdpos
    linarith
  linarith

/-- The two-mirror minimization forces the dihedral angle at the common
foot to be acute. -/
theorem dihedral_lt_pi_div_two {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z)
    (hmin : ∀ q : Triple, FeasibleTriangle v q →
      trianglePerimeter (X, Y, Z) ≤ trianglePerimeter q) :
    dihedral v c d < Real.pi / 2 := by
  have hGneg := grad_inner_neg hv cfg hmin
  let Nc := normal v c
  let Nd := normal v d
  have hNc : Nc ≠ 0 := normal_ne_zero v hv c
  have hNd : Nd ≠ 0 := normal_ne_zero v hv d
  have hsc := signedContent_ne_zero v hv
  have hnormalneg : ⟪Nc, Nd⟫ < 0 := by
    have h := hGneg
    dsimp only [Nc, Nd] at h ⊢
    rw [grad, grad, real_inner_smul_left, real_inner_smul_right] at h
    have hs : 0 < (signedContent v)⁻¹ * (signedContent v)⁻¹ := by
      have hne : (signedContent v)⁻¹ ≠ 0 := inv_ne_zero hsc
      nlinarith [mul_self_pos.mpr hne]
    by_contra hnot
    have hle : 0 ≤ ⟪normal v c, normal v d⟫ := le_of_not_gt hnot
    have hprod : 0 ≤ ((signedContent v)⁻¹ * (signedContent v)⁻¹) *
        ⟪normal v c, normal v d⟫ := mul_nonneg (le_of_lt hs) hle
    have heq : (signedContent v)⁻¹ *
        ((signedContent v)⁻¹ * ⟪normal v c, normal v d⟫) =
        ((signedContent v)⁻¹ * (signedContent v)⁻¹) *
          ⟪normal v c, normal v d⟫ := by ring
    linarith
  have hθmem := dihedral_mem_Ioo v hv c d cfg.four.cd
  have hθupper : dihedral v c d < Real.pi := hθmem.2
  have hnormpos : 0 < ‖Nc‖ * ‖Nd‖ :=
    mul_pos (norm_pos_iff.mpr hNc) (norm_pos_iff.mpr hNd)
  have hcosA : Real.cos (angle Nc Nd) = ⟪Nc, Nd⟫ / (‖Nc‖ * ‖Nd‖) := by
    apply (eq_div_iff (ne_of_gt hnormpos)).mpr
    exact cos_angle_mul_norm_mul_norm Nc Nd
  have hcosθ : 0 < Real.cos (dihedral v c d) := by
    dsimp only [dihedral]
    rw [Real.cos_pi_sub, hcosA]
    have hneg := div_neg_of_neg_of_pos hnormalneg hnormpos
    linarith
  by_contra hnot
  have hge : Real.pi / 2 ≤ dihedral v c d := le_of_not_gt hnot
  have hcosle := Real.cos_le_cos_of_nonneg_of_le_pi
    (by linarith [Real.pi_pos]) hθupper.le hge
  rw [Real.cos_pi_div_two] at hcosle
  linarith

end HearingTetrahedra.FirstActive
