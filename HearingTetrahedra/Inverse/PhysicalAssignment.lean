import HearingTetrahedra.Inverse.PairProducts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# One assigned physical key determines congruence

The raw area-Gram resultant and both paired-product equations are derived from the physical row.
No assignment equation is added as a hypothesis.  A common key, common assignment, and common
`V,S,E` then finish by the paired-area congruence theorem.
-/

noncomputable section

namespace HearingTetrahedra.Inverse

open Matrix WithLp TetraGram AreaNormals ActiveRow Comparison
open Rigidity

/-- The barycentric-normal opening is the interior dihedral angle. -/
theorem opening_baryNormal (w : Face → Point) (hw : AffineIndependent ℝ w)
    {i j : Face} (hij : i ≠ j) :
    opening (Geometry.baryNormal w i) (Geometry.baryNormal w j) = dihedral w i j := by
  have hcos : Real.cos (opening (Geometry.baryNormal w i) (Geometry.baryNormal w j)) =
      Real.cos (dihedral w i j) := by
    rw [cos_opening, Geometry.len_bary w hw i, Geometry.len_bary w hw j]
    have hd := areaGram_entry w hw i j
    rw [normalGram_eq_neg_cos w hw i j] at hd
    simp only [Geometry.baryNormal, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [Cofactor.outward_dot w hw i j]
    have hV : 3 * volume w ≠ 0 := (mul_pos (by norm_num) (volume_pos w hw)).ne'
    have hV0 : volume w ≠ 0 := (volume_pos w hw).ne'
    have hi := (faceArea_pos w hw i).ne'
    have hj := (faceArea_pos w hw j).ne'
    field_simp [hV, hV0, hi, hj]
    nlinarith [hd]
  calc
    opening (Geometry.baryNormal w i) (Geometry.baryNormal w j) =
        Real.arccos (Real.cos (opening (Geometry.baryNormal w i)
          (Geometry.baryNormal w j))) :=
      (Real.arccos_cos (Real.arccos_nonneg _) (Real.arccos_le_pi _)).symm
    _ = Real.arccos (Real.cos (dihedral w i j)) := by rw [hcos]
    _ = dihedral w i j := Real.arccos_cos (dihedral_mem_Ioo w hw i j hij).1.le
      (dihedral_mem_Ioo w hw i j hij).2.le

/-- Exchange the two mirror labels of an opposite partition. -/
def mirrorSwap (ρ : Equiv.Perm Face) : Equiv.Perm Face := (Equiv.swap 2 3).trans ρ

/-- Mirror exchange fixes active label zero. -/
theorem mirrorSwap_zero (ρ : Equiv.Perm Face) : mirrorSwap ρ 0 = ρ 0 := by
  simp [mirrorSwap, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Face) ≠ 2)
    (by decide : (0 : Face) ≠ 3)]

/-- Mirror exchange fixes active label one. -/
theorem mirrorSwap_one (ρ : Equiv.Perm Face) : mirrorSwap ρ 1 = ρ 1 := by
  simp [mirrorSwap, Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Face) ≠ 2)
    (by decide : (1 : Face) ≠ 3)]

/-- Mirror exchange sends label two to the old label three. -/
theorem mirrorSwap_two (ρ : Equiv.Perm Face) : mirrorSwap ρ 2 = ρ 3 := by
  simp [mirrorSwap]

/-- Mirror exchange sends label three to the old label two. -/
theorem mirrorSwap_three (ρ : Equiv.Perm Face) : mirrorSwap ρ 3 = ρ 2 := by
  simp [mirrorSwap]

/-- The active key opening is the original tetrahedron's active dihedral. -/
theorem row_key_angle_eq_dihedral {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    P.row.key.angle = dihedral v (P.ρ 0) (P.ρ 1) := by
  rw [row_key_angle, opening_baryNormal _ (affineIndependent_periodVertices hv L hL)
    (P.ρ.injective.ne (by decide : (0 : Face) ≠ 1))]
  have hc : 0 < 2 / L := div_pos (by norm_num) hL
  have hd : dilate (2 / L) v = CumulativeOrders.dilate (2 / L) v := rfl
  change dihedral (dilate (2 / L) v) (P.ρ 0) (P.ρ 1) = _
  rw [hd, CumulativeOrders.dihedral_dilate hc]

/-- The mirror opening is the original tetrahedron's mirror dihedral. -/
theorem rowMirrorAngle_eq_dihedral {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    rowMirrorAngle P = dihedral v (P.ρ 2) (P.ρ 3) := by
  rw [rowMirrorAngle, opening_baryNormal _ (affineIndependent_periodVertices hv L hL)
    (P.ρ.injective.ne (by decide : (2 : Face) ≠ 3))]
  have hc : 0 < 2 / L := div_pos (by norm_num) hL
  have hd : dilate (2 / L) v = CumulativeOrders.dilate (2 / L) v := rfl
  change dihedral (dilate (2 / L) v) (P.ρ 2) (P.ρ 3) = _
  rw [hd, CumulativeOrders.dihedral_dilate hc]

/-- Raw area-Gram resultant in side--angle--side form. -/
theorem pairResultantSq_active {v : Face → Point} (hv : AffineIndependent ℝ v)
    (ρ : Equiv.Perm Face) (β : ℝ) (hβ : β = dihedral v (ρ 0) (ρ 1)) :
    Cofactor.pairResultantSq v hv ρ =
      (faceArea v (ρ 0) + faceArea v (ρ 1)) ^ 2 -
        2 * (faceArea v (ρ 0) * faceArea v (ρ 1)) * (1 + Real.cos β) := by
  unfold Cofactor.pairResultantSq
  rw [areaGram_entry v hv, normalGram_eq_neg_cos v hv, ← hβ]
  ring

/-- The same raw resultant written with the mirror pair. -/
theorem pairResultantSq_mirror {v : Face → Point} (hv : AffineIndependent ℝ v)
    (ρ : Equiv.Perm Face) (γ : ℝ) (hγ : γ = dihedral v (ρ 2) (ρ 3)) :
    Cofactor.pairResultantSq v hv ρ =
      (faceArea v (ρ 2) + faceArea v (ρ 3)) ^ 2 -
        2 * (faceArea v (ρ 2) * faceArea v (ρ 3)) * (1 + Real.cos γ) := by
  let A := AreaNormals.outwardAreaVector v (ρ 0)
  let B := AreaNormals.outwardAreaVector v (ρ 1)
  let C := AreaNormals.outwardAreaVector v (ρ 2)
  let D := AreaNormals.outwardAreaVector v (ρ 3)
  have hbal : A + B + C + D = 0 := AreaNormals.outward_balance v ρ
  have hsum : C + D = -(A + B) := by
    calc
      C + D = (A + B + C + D) - (A + B) := by abel
      _ = -(A + B) := by rw [hbal, zero_sub]
  have hR : Cofactor.pairResultantSq v hv ρ = len (C + D) ^ 2 := by
    rw [hsum, show len (-(A + B)) = len (A + B) by
      simpa [add_comm] using Geometry.lenScale (-1) (A + B)]
    unfold Cofactor.pairResultantSq
    rw [len_sq]
    simp only [add_dotProduct, dotProduct_add]
    have hAA : A ⬝ᵥ A = (areaGram v hv).gram (ρ 0) (ρ 0) :=
      Cofactor.outward_dot v hv _ _
    have hAB : A ⬝ᵥ B = (areaGram v hv).gram (ρ 0) (ρ 1) :=
      Cofactor.outward_dot v hv _ _
    have hBA : B ⬝ᵥ A = (areaGram v hv).gram (ρ 0) (ρ 1) := by
      rw [dotProduct_comm]
      exact hAB
    have hBB : B ⬝ᵥ B = (areaGram v hv).gram (ρ 1) (ρ 1) :=
      Cofactor.outward_dot v hv _ _
    dsimp [A, B]
    rw [hAA, hAB, hBA, hBB, (areaGram v hv).diag, (areaGram v hv).diag]
    simp only [areaGram]
    ring
  rw [hR, len_sq]
  simp only [add_dotProduct, dotProduct_add]
  have hCC : C ⬝ᵥ C = (areaGram v hv).gram (ρ 2) (ρ 2) :=
    Cofactor.outward_dot v hv _ _
  have hCD : C ⬝ᵥ D = (areaGram v hv).gram (ρ 2) (ρ 3) :=
    Cofactor.outward_dot v hv _ _
  have hDC : D ⬝ᵥ C = (areaGram v hv).gram (ρ 2) (ρ 3) := by
    rw [dotProduct_comm]
    exact hCD
  have hDD : D ⬝ᵥ D = (areaGram v hv).gram (ρ 3) (ρ 3) :=
    Cofactor.outward_dot v hv _ _
  dsimp [C, D]
  rw [hCC, hCD, hDC, hDD, (areaGram v hv).diag, (areaGram v hv).diag,
    areaGram_entry v hv, normalGram_eq_neg_cos v hv, ← hγ]
  simp only [areaGram]
  ring

/-- Mirror exchange preserves the raw pair resultant. -/
theorem pairResultantSq_mirrorSwap (v : Face → Point) (hv : AffineIndependent ℝ v)
    (ρ : Equiv.Perm Face) :
    Cofactor.pairResultantSq v hv (mirrorSwap ρ) =
      Cofactor.pairResultantSq v hv ρ := by
  have h1 := pairResultantSq_active hv (mirrorSwap ρ) (dihedral v (ρ 0) (ρ 1)) (by
    simp [mirrorSwap_zero, mirrorSwap_one])
  have h2 := pairResultantSq_active hv ρ (dihedral v (ρ 0) (ρ 1)) rfl
  exact h1.trans h2.symm

/-- The raw resultant is the common key resultant converted from period to
original units. -/
theorem pairResultantSq_eq_key {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    Cofactor.pairResultantSq v hv P.ρ =
      ((3 * volume v) * (2 / L) * P.row.key.Q) ^ 2 := by
  have hraw := pairResultantSq_active hv P.ρ P.row.key.angle (row_key_angle_eq_dihedral P)
  have hnorm := row_active_pair_product P
  rw [rowArea_eq_original, rowArea_eq_original] at hnorm
  have hV : volume v ≠ 0 := (volume_pos v hv).ne'
  rw [hraw]
  field_simp [hL.ne', hV] at hnorm ⊢
  nlinarith [hnorm]

/-- The active raw paired-product equation, derived. -/
theorem raw_active_pair_product {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    (2 * (1 + Real.cos P.row.key.angle)) *
        (faceArea v (P.ρ 0) * faceArea v (P.ρ 1)) =
      (faceArea v (P.ρ 0) + faceArea v (P.ρ 1)) ^ 2 -
        Cofactor.pairResultantSq v hv P.ρ := by
  rw [pairResultantSq_active hv P.ρ P.row.key.angle (row_key_angle_eq_dihedral P)]
  ring

/-- The mirror raw paired-product equation, derived. -/
theorem raw_mirror_pair_product {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    (2 * (1 + Real.cos (rowMirrorAngle P))) *
        (faceArea v (P.ρ 2) * faceArea v (P.ρ 3)) =
      (faceArea v (P.ρ 2) + faceArea v (P.ρ 3)) ^ 2 -
        Cofactor.pairResultantSq v hv P.ρ := by
  have hnorm := row_mirror_pair_product P
  have hraw := pairResultantSq_mirror hv P.ρ (rowMirrorAngle P) (rowMirrorAngle_eq_dihedral P)
  rw [rowArea_eq_original, rowArea_eq_original] at hnorm
  have hV : volume v ≠ 0 := (volume_pos v hv).ne'
  rw [hraw]
  field_simp [hL.ne', hV] at hnorm ⊢
  nlinarith [hnorm]

/-- The active cosine factor is nonzero on a physical key. -/
theorem active_factor_pos (k : Key) : 0 < 2 * (1 + Real.cos k.angle) := by
  have hcos : Real.cos Real.pi < Real.cos k.angle := by
    exact Real.strictAntiOn_cos ⟨k.anglePos.le, k.angleLt.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ k.angleLt
  rw [Real.cos_pi] at hcos
  nlinarith

/-- A common assignment on two physical rows gives congruence.  -/
theorem physical_assignment_congruent {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z}
    {L M : ℝ} {hL : 0 < L} {hM : 0 < M}
    (P : PhysicalRow v hv L hL) (Q : PhysicalRow z hz M hM)
    (hkey : P.row.key = Q.row.key) (hperiod : L = M)
    (hV : volume v = volume z) (hS : surfaceArea v = surfaceArea z)
    (hE : heatEdge v = heatEdge z)
    (hP0 : 0 < rowMirrorAngle P) (hPπ : rowMirrorAngle P ≤ Real.pi / 2)
    (hQ0 : 0 < rowMirrorAngle Q) (hQπ : rowMirrorAngle Q ≤ Real.pi / 2)
    (hPsort : faceArea v (P.ρ 2) ≤ faceArea v (P.ρ 3))
    (hQsort : faceArea z (Q.ρ 2) ≤ faceArea z (Q.ρ 3))
    (hactive : rowArea P 0 + rowArea P 1 = rowArea Q 0 + rowArea Q 1)
    (hmirror : rowArea P 2 + rowArea P 3 = rowArea Q 2 + rowArea Q 3) :
    ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range z) := by
  subst M
  have hcos : Real.cos (rowMirrorAngle P) = Real.cos (rowMirrorAngle Q) :=
    row_mirror_cos_eq_of_common_key P Q hkey hP0 hPπ hQ0 hQπ
  have hR : Cofactor.pairResultantSq v hv P.ρ =
      Cofactor.pairResultantSq z hz Q.ρ := by
    rw [pairResultantSq_eq_key, pairResultantSq_eq_key, hV, hkey]
  have hfactor : 0 < (L / 2) / (3 * volume v) :=
    div_pos (div_pos hL (by norm_num)) (mul_pos (by norm_num) (volume_pos v hv))
  have hrawA : faceArea v (P.ρ 0) + faceArea v (P.ρ 1) =
      faceArea z (Q.ρ 0) + faceArea z (Q.ρ 1) := by
    rw [rowArea_eq_original P 0, rowArea_eq_original P 1,
      rowArea_eq_original Q 0, rowArea_eq_original Q 1, ← hV] at hactive
    apply mul_left_cancel₀ (a := (L / 2) / (3 * volume v)) hfactor.ne'
    linear_combination hactive
  have hrawM : faceArea v (P.ρ 2) + faceArea v (P.ρ 3) =
      faceArea z (Q.ρ 2) + faceArea z (Q.ρ 3) := by
    rw [rowArea_eq_original P 2, rowArea_eq_original P 3,
      rowArea_eq_original Q 2, rowArea_eq_original Q 3, ← hV] at hmirror
    apply mul_left_cancel₀ (a := (L / 2) / (3 * volume v)) hfactor.ne'
    linear_combination hmirror
  have hsurface : (areas v P.ρ 0 + areas v P.ρ 1) + (areas v P.ρ 2 + areas v P.ρ 3) =
      (areas z Q.ρ 0 + areas z Q.ρ 1) + (areas z Q.ρ 2 + areas z Q.ρ 3) := by
    simpa only [areas, surfaceArea, Fin.sum_univ_four, add_assoc] using
      (Equiv.sum_comp P.ρ (faceArea v)).trans (hS.trans (Equiv.sum_comp Q.ρ (faceArea z)).symm)
  apply Comparison.finish hv hz hV hE P.ρ Q.ρ
    (Cofactor.pairResultantSq v hv P.ρ)
    (2 * (1 + Real.cos P.row.key.angle)) (2 * (1 + Real.cos (rowMirrorAngle P)))
    (active_factor_pos P.row.key).ne'
    (by
      have hc : 0 < 1 + Real.cos (rowMirrorAngle P) := by
        have hp : 0 ≤ Real.cos (rowMirrorAngle P) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith, hPπ⟩
        linarith
      nlinarith)
    rfl hR.symm
  · exact ⟨P.active_sorted, hPsort⟩
  · exact ⟨Q.active_sorted, hQsort⟩
  · exact hrawA
  · exact hsurface
  · exact raw_active_pair_product P
  · rw [hkey, hR]
    exact raw_active_pair_product Q
  · exact raw_mirror_pair_product P
  · rw [hcos, hR]
    exact raw_mirror_pair_product Q

/-- The one-assignment theorem without a mirror-ordering hypothesis.  The two
mirror labels are exchanged exactly when their areas are in the wrong order. -/
theorem physical_assignment_congruent_any_order {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z}
    {L M : ℝ} {hL : 0 < L} {hM : 0 < M}
    (P : PhysicalRow v hv L hL) (Q : PhysicalRow z hz M hM)
    (hkey : P.row.key = Q.row.key) (hperiod : L = M)
    (hV : volume v = volume z) (hS : surfaceArea v = surfaceArea z)
    (hE : heatEdge v = heatEdge z)
    (hP0 : 0 < rowMirrorAngle P) (hPπ : rowMirrorAngle P ≤ Real.pi / 2)
    (hQ0 : 0 < rowMirrorAngle Q) (hQπ : rowMirrorAngle Q ≤ Real.pi / 2)
    (hactive : rowArea P 0 + rowArea P 1 = rowArea Q 0 + rowArea Q 1)
    (hmirror : rowArea P 2 + rowArea P 3 = rowArea Q 2 + rowArea Q 3) :
    ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range z) := by
  subst M
  by_cases hp : faceArea v (P.ρ 2) ≤ faceArea v (P.ρ 3)
  · by_cases hq : faceArea z (Q.ρ 2) ≤ faceArea z (Q.ρ 3)
    · exact physical_assignment_congruent P Q hkey rfl hV hS hE hP0 hPπ hQ0 hQπ hp hq hactive hmirror
    · let ρQ := mirrorSwap Q.ρ
      have hQs : faceArea z (ρQ 2) ≤ faceArea z (ρQ 3) := by
        simp [ρQ, mirrorSwap_two, mirrorSwap_three]
        exact le_of_not_ge hq
      have hRQ : Cofactor.pairResultantSq z hz ρQ =
          Cofactor.pairResultantSq z hz Q.ρ := pairResultantSq_mirrorSwap z hz Q.ρ
      have hcos : Real.cos (rowMirrorAngle P) = Real.cos (rowMirrorAngle Q) :=
        row_mirror_cos_eq_of_common_key P Q hkey hP0 hPπ hQ0 hQπ
      have hR : Cofactor.pairResultantSq v hv P.ρ =
          Cofactor.pairResultantSq z hz ρQ := by
        rw [pairResultantSq_eq_key P, hRQ, pairResultantSq_eq_key Q, hV, hkey]
      have hfactor : 0 < (L / 2) / (3 * volume v) :=
        div_pos (div_pos hL (by norm_num)) (mul_pos (by norm_num) (volume_pos v hv))
      have hrawA : faceArea v (P.ρ 0) + faceArea v (P.ρ 1) =
          faceArea z (ρQ 0) + faceArea z (ρQ 1) := by
        rw [rowArea_eq_original P 0, rowArea_eq_original P 1,
          rowArea_eq_original Q 0, rowArea_eq_original Q 1, ← hV] at hactive
        apply mul_left_cancel₀ (a := (L / 2) / (3 * volume v)) hfactor.ne'
        simp only [ρQ, mirrorSwap_zero, mirrorSwap_one]
        linear_combination hactive
      have hrawM : faceArea v (P.ρ 2) + faceArea v (P.ρ 3) =
          faceArea z (ρQ 2) + faceArea z (ρQ 3) := by
        rw [rowArea_eq_original P 2, rowArea_eq_original P 3,
          rowArea_eq_original Q 2, rowArea_eq_original Q 3, ← hV] at hmirror
        apply mul_left_cancel₀ (a := (L / 2) / (3 * volume v)) hfactor.ne'
        simp only [ρQ, mirrorSwap_two, mirrorSwap_three]
        linear_combination hmirror
      have hsurface : (areas v P.ρ 0 + areas v P.ρ 1) + (areas v P.ρ 2 + areas v P.ρ 3) =
          (areas z ρQ 0 + areas z ρQ 1) + (areas z ρQ 2 + areas z ρQ 3) := by
        simpa only [areas, surfaceArea, Fin.sum_univ_four, add_assoc] using
          (Equiv.sum_comp P.ρ (faceArea v)).trans (hS.trans (Equiv.sum_comp ρQ (faceArea z)).symm)
      apply Comparison.finish hv hz hV hE P.ρ ρQ
        (Cofactor.pairResultantSq v hv P.ρ)
        (2 * (1 + Real.cos P.row.key.angle)) (2 * (1 + Real.cos (rowMirrorAngle P)))
        (active_factor_pos P.row.key).ne'
        (by
          have hc : 0 < 1 + Real.cos (rowMirrorAngle P) := by
            have hp' : 0 ≤ Real.cos (rowMirrorAngle P) :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith, hPπ⟩
            linarith
          nlinarith)
        rfl hR.symm
      · exact ⟨P.active_sorted, hp⟩
      · exact ⟨by simpa only [areas, ρQ, mirrorSwap_zero, mirrorSwap_one] using Q.active_sorted, hQs⟩
      · exact hrawA
      · exact hsurface
      · exact raw_active_pair_product P
      · rw [hkey, hR]
        simpa only [areas, ρQ, mirrorSwap_zero, mirrorSwap_one, hRQ] using raw_active_pair_product Q
      · exact raw_mirror_pair_product P
      · rw [hcos, hR]
        simpa only [areas, ρQ, mirrorSwap_two, mirrorSwap_three, hRQ, mul_comm, add_comm] using
          raw_mirror_pair_product Q
  · let ρP := mirrorSwap P.ρ
    by_cases hq : faceArea z (Q.ρ 2) ≤ faceArea z (Q.ρ 3)
    · let ρQ := Q.ρ
      have hPs : faceArea v (ρP 2) ≤ faceArea v (ρP 3) := by
        simp [ρP, mirrorSwap_two, mirrorSwap_three]
        exact le_of_not_ge hp
      have hRP : Cofactor.pairResultantSq v hv ρP =
          Cofactor.pairResultantSq v hv P.ρ := pairResultantSq_mirrorSwap v hv P.ρ
      have hcos : Real.cos (rowMirrorAngle P) = Real.cos (rowMirrorAngle Q) :=
        row_mirror_cos_eq_of_common_key P Q hkey hP0 hPπ hQ0 hQπ
      have hR : Cofactor.pairResultantSq v hv ρP =
          Cofactor.pairResultantSq z hz ρQ := by
        rw [hRP, pairResultantSq_eq_key P, pairResultantSq_eq_key Q, hV, hkey]
      have hfactor : 0 < (L / 2) / (3 * volume v) :=
        div_pos (div_pos hL (by norm_num)) (mul_pos (by norm_num) (volume_pos v hv))
      have hrawA : faceArea v (ρP 0) + faceArea v (ρP 1) =
          faceArea z (ρQ 0) + faceArea z (ρQ 1) := by
        rw [rowArea_eq_original P 0, rowArea_eq_original P 1,
          rowArea_eq_original Q 0, rowArea_eq_original Q 1, ← hV] at hactive
        apply mul_left_cancel₀ (a := (L / 2) / (3 * volume v)) hfactor.ne'
        simp only [ρP, ρQ, mirrorSwap_zero, mirrorSwap_one]
        linear_combination hactive
      have hrawM : faceArea v (ρP 2) + faceArea v (ρP 3) =
          faceArea z (ρQ 2) + faceArea z (ρQ 3) := by
        rw [rowArea_eq_original P 2, rowArea_eq_original P 3,
          rowArea_eq_original Q 2, rowArea_eq_original Q 3, ← hV] at hmirror
        apply mul_left_cancel₀ (a := (L / 2) / (3 * volume v)) hfactor.ne'
        simp only [ρP, ρQ, mirrorSwap_two, mirrorSwap_three]
        linear_combination hmirror
      have hsurface : (areas v ρP 0 + areas v ρP 1) + (areas v ρP 2 + areas v ρP 3) =
          (areas z ρQ 0 + areas z ρQ 1) + (areas z ρQ 2 + areas z ρQ 3) := by
        simpa only [areas, surfaceArea, Fin.sum_univ_four, add_assoc] using
          (Equiv.sum_comp ρP (faceArea v)).trans (hS.trans (Equiv.sum_comp ρQ (faceArea z)).symm)
      apply Comparison.finish hv hz hV hE ρP ρQ
        (Cofactor.pairResultantSq v hv ρP)
        (2 * (1 + Real.cos P.row.key.angle)) (2 * (1 + Real.cos (rowMirrorAngle P)))
        (active_factor_pos P.row.key).ne'
        (by
          have hc : 0 < 1 + Real.cos (rowMirrorAngle P) := by
            have hp' : 0 ≤ Real.cos (rowMirrorAngle P) :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith, hPπ⟩
            linarith
          nlinarith)
        rfl hR.symm
      · exact ⟨by simpa only [areas, ρP, mirrorSwap_zero, mirrorSwap_one] using P.active_sorted, hPs⟩
      · exact ⟨by simpa only [areas, ρQ] using Q.active_sorted, hq⟩
      · exact hrawA
      · exact hsurface
      · simpa only [areas, ρP, mirrorSwap_zero, mirrorSwap_one, hRP] using raw_active_pair_product P
      · rw [hkey, hR]
        simpa only [areas, ρQ] using raw_active_pair_product Q
      · simpa only [areas, ρP, mirrorSwap_two, mirrorSwap_three, hRP, mul_comm, add_comm] using
          raw_mirror_pair_product P
      · rw [hcos, hR]
        simpa only [areas, ρQ] using raw_mirror_pair_product Q
    · let ρP := mirrorSwap P.ρ
      let ρQ := mirrorSwap Q.ρ
      have hPs : faceArea v (ρP 2) ≤ faceArea v (ρP 3) := by
        simp [ρP, mirrorSwap_two, mirrorSwap_three]
        exact le_of_not_ge hp
      have hQs : faceArea z (ρQ 2) ≤ faceArea z (ρQ 3) := by
        simp [ρQ, mirrorSwap_two, mirrorSwap_three]
        exact le_of_not_ge hq
      have hRP : Cofactor.pairResultantSq v hv ρP =
          Cofactor.pairResultantSq v hv P.ρ := pairResultantSq_mirrorSwap v hv P.ρ
      have hRQ : Cofactor.pairResultantSq z hz ρQ =
          Cofactor.pairResultantSq z hz Q.ρ := pairResultantSq_mirrorSwap z hz Q.ρ
      have hcos : Real.cos (rowMirrorAngle P) = Real.cos (rowMirrorAngle Q) :=
        row_mirror_cos_eq_of_common_key P Q hkey hP0 hPπ hQ0 hQπ
      have hR : Cofactor.pairResultantSq v hv ρP =
          Cofactor.pairResultantSq z hz ρQ := by
        rw [hRP, hRQ, pairResultantSq_eq_key P, pairResultantSq_eq_key Q, hV, hkey]
      have hfactor : 0 < (L / 2) / (3 * volume v) :=
        div_pos (div_pos hL (by norm_num)) (mul_pos (by norm_num) (volume_pos v hv))
      have hrawA : faceArea v (ρP 0) + faceArea v (ρP 1) =
          faceArea z (ρQ 0) + faceArea z (ρQ 1) := by
        rw [rowArea_eq_original P 0, rowArea_eq_original P 1,
          rowArea_eq_original Q 0, rowArea_eq_original Q 1, ← hV] at hactive
        apply mul_left_cancel₀ (a := (L / 2) / (3 * volume v)) hfactor.ne'
        simp only [ρP, ρQ, mirrorSwap_zero, mirrorSwap_one]
        linear_combination hactive
      have hrawM : faceArea v (ρP 2) + faceArea v (ρP 3) =
          faceArea z (ρQ 2) + faceArea z (ρQ 3) := by
        rw [rowArea_eq_original P 2, rowArea_eq_original P 3,
          rowArea_eq_original Q 2, rowArea_eq_original Q 3, ← hV] at hmirror
        apply mul_left_cancel₀ (a := (L / 2) / (3 * volume v)) hfactor.ne'
        simp only [ρP, ρQ, mirrorSwap_two, mirrorSwap_three]
        linear_combination hmirror
      have hsurface : (areas v ρP 0 + areas v ρP 1) + (areas v ρP 2 + areas v ρP 3) =
          (areas z ρQ 0 + areas z ρQ 1) + (areas z ρQ 2 + areas z ρQ 3) := by
        simpa only [areas, surfaceArea, Fin.sum_univ_four, add_assoc] using
          (Equiv.sum_comp ρP (faceArea v)).trans (hS.trans (Equiv.sum_comp ρQ (faceArea z)).symm)
      apply Comparison.finish hv hz hV hE ρP ρQ
        (Cofactor.pairResultantSq v hv ρP)
        (2 * (1 + Real.cos P.row.key.angle)) (2 * (1 + Real.cos (rowMirrorAngle P)))
        (active_factor_pos P.row.key).ne'
        (by
          have hc : 0 < 1 + Real.cos (rowMirrorAngle P) := by
            have hp' : 0 ≤ Real.cos (rowMirrorAngle P) :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith, hPπ⟩
            linarith
          nlinarith)
        rfl hR.symm
      · exact ⟨by simpa only [areas, ρP, mirrorSwap_zero, mirrorSwap_one] using P.active_sorted, hPs⟩
      · exact ⟨by simpa only [areas, ρQ, mirrorSwap_zero, mirrorSwap_one] using Q.active_sorted, hQs⟩
      · exact hrawA
      · exact hsurface
      · simpa only [areas, ρP, mirrorSwap_zero, mirrorSwap_one, hRP] using raw_active_pair_product P
      · rw [hkey, hR]
        simpa only [areas, ρQ, mirrorSwap_zero, mirrorSwap_one, hRQ] using raw_active_pair_product Q
      · simpa only [areas, ρP, mirrorSwap_two, mirrorSwap_three, hRP, mul_comm, add_comm] using
          raw_mirror_pair_product P
      · rw [hcos, hR]
        simpa only [areas, ρQ, mirrorSwap_two, mirrorSwap_three, hRQ, mul_comm, add_comm] using
          raw_mirror_pair_product Q

end HearingTetrahedra.Inverse
