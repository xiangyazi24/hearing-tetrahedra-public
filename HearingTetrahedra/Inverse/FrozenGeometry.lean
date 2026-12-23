import HearingTetrahedra.Inverse.PairProducts
import HearingTetrahedra.Inverse.Frozen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Angular area assignment of a physical row

The areas are the normalized areas of the period-normalized tetrahedron.  The sine law and the
sorted angular interval recover the unordered active area pair, without any raw-area/unit
mismatch. Reflection of the angle leaves the frozen value unchanged.
-/

noncomputable section

namespace HearingTetrahedra.Inverse

open Matrix WithLp TetraGram AreaNormals ActiveRow
open Rigidity

/-- The analytic frozen angle is the angle computed from period-normalized
areas. -/
theorem row_frozen_angle {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    frozenAngle P.row.fixed = areaFrozenAngle v L hL P.ρ P.row.key := by
  rw [P.frozen_computed]
  unfold areaFrozen frozenOfAngle
  split_ifs <;> rfl

/-- Squared active resultant in side--angle--side form. -/
theorem row_active_resultant_sq {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    P.row.key.Q ^ 2 = rowArea P 0 ^ 2 + rowArea P 1 ^ 2 -
      2 * (rowArea P 0 * rowArea P 1) * Real.cos P.row.key.angle := by
  have h := row_active_pair_product P
  nlinarith

/-- The first active axial projection has the same sign as the frozen-angle
numerator. -/
theorem row_active_projection_zero {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    axialProjections (periodVertices v L hL) P.ρ 0 =
      rowArea P 0 * (rowArea P 0 - rowArea P 1 * Real.cos P.row.key.angle) /
        P.row.key.Q ^ 2 := by
  let w := periodVertices v L hL
  let a := fun i : Face => Geometry.baryNormal w (P.ρ i)
  have hdot := Geometry.dot_cos (a 0) (a 1) (rowArea_pos P 0) (rowArea_pos P 1)
  have hQ : resultantSq w P.ρ = len (a 0 + a 1) ^ 2 := by
    dsimp [resultantSq, activeAxis]
    rw [barycentricNormal_eq_baryNormal, barycentricNormal_eq_baryNormal, ← len_sq]
  simp only [axialProjections, Matrix.cons_val_zero]
  dsimp [activeAxis]
  rw [barycentricNormal_eq_baryNormal, barycentricNormal_eq_baryNormal, hQ, dotProduct_add]
  change (a 0 ⬝ᵥ a 0 + a 0 ⬝ᵥ a 1) / len (a 0 + a 1) ^ 2 = _
  rw [← len_sq (a 0)]
  change _ = len (a 0) * (len (a 0) - len (a 1) * Real.cos P.row.key.angle) /
    P.row.key.Q ^ 2
  rw [← row_key_angle P] at hdot
  rw [← row_resultant_active P]
  field_simp [P.row.key.Qpos.ne']
  nlinarith [hdot]

/-- Nonnegative first active axial projection makes the area-computed frozen
angle nonnegative. -/
theorem row_frozen_angle_nonneg_of_projection {v : Face → Point}
    {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}
    (P : PhysicalRow v hv L hL) (h : 0 ≤ axialProjections (periodVertices v L hL) P.ρ 0) :
    0 ≤ areaFrozenAngle v L hL P.ρ P.row.key := by
  rw [row_active_projection_zero P] at h
  have hnum : 0 ≤ rowArea P 0 - rowArea P 1 * Real.cos P.row.key.angle := by
    have hQ : 0 < P.row.key.Q ^ 2 := sq_pos_of_pos P.row.key.Qpos
    have hA : 0 < rowArea P 0 := rowArea_pos P 0
    have hmul := mul_le_mul_of_nonneg_right h hQ.le
    rw [div_mul_cancel₀ _ hQ.ne'] at hmul
    have hmul' : 0 ≤ rowArea P 0 *
      (rowArea P 0 - rowArea P 1 * Real.cos P.row.key.angle) := by
      simpa only [zero_mul] using hmul
    exact (mul_nonneg_iff_of_pos_left hA).mp hmul'
  apply Real.arcsin_nonneg.2
  have hV : 0 < 3 * volume (periodVertices v L hL) :=
    mul_pos (by norm_num) (volume_pos _ (affineIndependent_periodVertices hv L hL))
  have harg : (faceArea (periodVertices v L hL) (P.ρ 0) -
      faceArea (periodVertices v L hL) (P.ρ 1) * Real.cos P.row.key.angle) /
      ((3 * volume (periodVertices v L hL)) * P.row.key.Q) =
      (rowArea P 0 - rowArea P 1 * Real.cos P.row.key.angle) / P.row.key.Q := by
    rw [rowArea_eq_face_div, rowArea_eq_face_div]
    field_simp [hV.ne', P.row.key.Qpos.ne']
  rw [harg]
  exact div_nonneg hnum P.row.key.Qpos.le

/-- Open opposite-edge feet give a nonnegative area-computed frozen angle. -/
theorem row_frozen_angle_nonneg_of_openFeet {v : Face → Point}
    {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}
    (P : PhysicalRow v hv L hL) (h : OpenRowSlot P.row.owner) :
    0 ≤ areaFrozenAngle v L hL P.ρ P.row.key := by
  apply row_frozen_angle_nonneg_of_projection P
  exact (axialProjections_pos_of_openFeet _ (affineIndependent_periodVertices hv L hL)
    _ (P.feet.openFeet h) 0).le

/-- Ordinary planar and cap-planar rows have zero area-computed frozen angle. -/
theorem row_frozen_angle_eq_zero_of_planar {v : Face → Point}
    {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}
    (P : PhysicalRow v hv L hL)
    (h : P.row.owner = .ordinaryPlanar ∨ P.row.owner = .capPlanar) :
    areaFrozenAngle v L hL P.ρ P.row.key = 0 := by
  have hs := P.row.shape
  have hz : P.row.fixed.isZeroAngle := by
    rcases h with h | h <;> simp [h] at hs <;> exact hs.2.2
  rw [← row_frozen_angle P]
  rw [P.frozen_computed] at hz ⊢
  unfold areaFrozen frozenOfAngle at hz ⊢
  by_cases hd : P.row.key.den (Real.tan (areaFrozenAngle v L hL P.ρ P.row.key)) = 0
  · simp [hd, Frozen.isZeroAngle] at hz
  · simp [hd] at hz ⊢
    exact hz

/-- The sine of the area-computed frozen angle is the stated triangle-law
ratio. -/
theorem row_frozen_sin {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    Real.sin (areaFrozenAngle v L hL P.ρ P.row.key) =
      (rowArea P 0 - rowArea P 1 * Real.cos P.row.key.angle) / P.row.key.Q := by
  let x := (rowArea P 0 - rowArea P 1 * Real.cos P.row.key.angle) / P.row.key.Q
  have hβ : 0 < Real.sin P.row.key.angle :=
    Real.sin_pos_of_pos_of_lt_pi P.row.key.anglePos P.row.key.angleLt
  have hQ := P.row.key.Qpos
  have hs := row_active_resultant_sq P
  have htrig := Real.sin_sq_add_cos_sq P.row.key.angle
  have hsq : (rowArea P 0 - rowArea P 1 * Real.cos P.row.key.angle) ^ 2 ≤
      P.row.key.Q ^ 2 := by
    have hp : 0 ≤ (rowArea P 1 * Real.sin P.row.key.angle) ^ 2 := sq_nonneg _
    nlinarith
  have habs : |rowArea P 0 - rowArea P 1 * Real.cos P.row.key.angle| ≤ P.row.key.Q := by
    apply (sq_le_sq₀ (abs_nonneg _) hQ.le).mp
    simpa only [sq_abs] using hsq
  have hx : |x| ≤ 1 := by
    dsimp [x]
    rw [abs_div, abs_of_pos hQ]
    exact (div_le_iff₀ hQ).2 (by simpa using habs)
  have hx' : -1 ≤ x ∧ x ≤ 1 := by simpa [abs_le] using hx
  change Real.sin (areaFrozenAngle v L hL P.ρ P.row.key) = x
  have hV : 3 * volume (periodVertices v L hL) ≠ 0 :=
    (mul_pos (by norm_num) (volume_pos _ (affineIndependent_periodVertices hv L hL))).ne'
  have harg : (faceArea (periodVertices v L hL) (P.ρ 0) -
      faceArea (periodVertices v L hL) (P.ρ 1) * Real.cos P.row.key.angle) /
      ((3 * volume (periodVertices v L hL)) * P.row.key.Q) = x := by
    dsimp [x]
    rw [rowArea_eq_face_div, rowArea_eq_face_div]
    field_simp [hV, hQ.ne']
  rw [areaFrozenAngle, harg]
  exact Real.sin_arcsin hx'.1 hx'.2

/-- The sorted angular assignment recovers the normalized active area
pair in common-period units. -/
theorem row_active_area_pair {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL)
    (hφ0 : 0 ≤ areaFrozenAngle v L hL P.ρ P.row.key) :
    angularAreaPair P.row.key.Q P.row.key.angle
      (areaFrozenAngle v L hL P.ρ P.row.key) = {rowArea P 0, rowArea P 1} := by
  let φ := areaFrozenAngle v L hL P.ρ P.row.key
  let β := P.row.key.angle
  let Q := P.row.key.Q
  have hQ : 0 < Q := P.row.key.Qpos
  have hβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi P.row.key.anglePos P.row.key.angleLt
  have hφπ : φ < Real.pi / 2 := by
    have h := P.frozen_le_half
    change φ ≤ β / 2 at h
    have hβπ := P.row.key.angleLt
    linarith
  have hcosφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφπ⟩
  have hsin := row_frozen_sin P
  change Real.sin φ = (rowArea P 0 - rowArea P 1 * Real.cos β) / Q at hsin
  have hsin' : Q * Real.sin φ = rowArea P 0 - rowArea P 1 * Real.cos β := by
    simpa only [mul_comm] using (eq_div_iff hQ.ne').mp hsin
  have hs := row_active_resultant_sq P
  change Q ^ 2 = rowArea P 0 ^ 2 + rowArea P 1 ^ 2 -
    2 * (rowArea P 0 * rowArea P 1) * Real.cos β at hs
  have htrigφ := Real.sin_sq_add_cos_sq φ
  have htrigβ := Real.sin_sq_add_cos_sq β
  have hsin2 := congrArg (fun x : ℝ => x ^ 2) hsin'
  have hsquare : (Q * Real.cos φ) ^ 2 = (rowArea P 1 * Real.sin β) ^ 2 := by
    nlinarith
  have hroot : Q * Real.cos φ = rowArea P 1 * Real.sin β :=
    PairedGram.positive_root_eq _ _ (mul_pos hQ hcosφ)
      (mul_pos (rowArea_pos P 1) hβ) hsquare
  have h1 : rowArea P 1 = Q / Real.sin β * Real.cos φ := by
    field_simp [hβ.ne']
    nlinarith [hroot]
  have h0 : rowArea P 0 = Q / Real.sin β * Real.cos (β - φ) := by
    rw [Real.cos_sub]
    field_simp [hβ.ne']
    linear_combination -Real.cos β * hroot - Real.sin β * hsin'
  change ({Q / Real.sin β * Real.cos φ, Q / Real.sin β * Real.cos (β - φ)} :
    Multiset ℝ) = {rowArea P 0, rowArea P 1}
  rw [← h1, ← h0]
  exact Multiset.pair_comm _ _

/-- The frozen denominator cosine is invariant under reflection in the
opening. -/
theorem frozen_cosine_reflection {k : Key} (f : Frozen k) {ψ : ℝ}
    (h : ψ = k.angle - frozenAngle f) : frozenCosine f = Real.cos (2 * k.nu * ψ) := by
  rw [h]
  dsimp [frozenCosine]
  have hperiod : 2 * k.nu * (k.angle - frozenAngle f) =
      2 * Real.pi - 2 * k.nu * frozenAngle f := by
    have hnu : k.nu * k.angle = Real.pi := by
      dsimp [Key.nu]
      field_simp [k.anglePos.ne']
    linear_combination 2 * hnu
  rw [hperiod, Real.cos_two_pi_sub]

/-- Reflection preserves the frozen value, whether ordinary or a
simple-pole finite part. -/
theorem frozen_value_eq_of_reflection {k : Key} (f g : Frozen k)
    (h : frozenAngle g = k.angle - frozenAngle f) : f.value = g.value := by
  have hc : Real.cos (2 * k.nu * frozenAngle f) =
      Real.cos (2 * k.nu * frozenAngle g) := by
    exact frozen_cosine_reflection f h
  cases f with
  | regular φ hφ hden =>
      cases g with
      | regular ψ hψ hden' =>
          change Real.cos (2 * k.nu * φ) = Real.cos (2 * k.nu * ψ) at hc
          obtain ⟨hφ0, hφ1⟩ := abs_lt.mp hφ
          obtain ⟨hψ0, hψ1⟩ := abs_lt.mp hψ
          simp only [Frozen.value, Key.wedge, Key.den,
            Real.arctan_tan hφ0 hφ1, Real.arctan_tan hψ0 hψ1]
          rw [hc]
      | pole ψ hψ hden' =>
          exfalso
          apply hden
          change Real.cos (2 * k.nu * φ) = Real.cos (2 * k.nu * ψ) at hc
          obtain ⟨hφ0, hφ1⟩ := abs_lt.mp hφ
          obtain ⟨hψ0, hψ1⟩ := abs_lt.mp hψ
          unfold Key.den at hden' ⊢
          rw [Real.arctan_tan hψ0 hψ1] at hden'
          rw [Real.arctan_tan hφ0 hφ1, hc]
          exact hden'
  | pole φ hφ hden =>
      cases g with
      | regular ψ hψ hden' =>
          exfalso
          apply hden'
          change Real.cos (2 * k.nu * φ) = Real.cos (2 * k.nu * ψ) at hc
          obtain ⟨hφ0, hφ1⟩ := abs_lt.mp hφ
          obtain ⟨hψ0, hψ1⟩ := abs_lt.mp hψ
          unfold Key.den at hden ⊢
          rw [Real.arctan_tan hφ0 hφ1] at hden
          rw [Real.arctan_tan hψ0 hψ1, ← hc]
          exact hden
      | pole ψ hψ hden' =>
          rfl

/-- Two angular assignments of the same unordered active area pair have the
same frozen value. -/
theorem frozen_value_eq_of_same_assignment {k : Key} (f g : Frozen k)
    (h : frozenAngle g = frozenAngle f ∨ frozenAngle g = k.angle - frozenAngle f) :
    f.value = g.value := by
  rcases h with h | h
  · cases f with
    | regular φ hφ hden =>
        cases g with
        | regular ψ hψ hden' =>
            dsimp [frozenAngle] at h
            subst ψ
            rfl
        | pole ψ hψ hden' =>
            dsimp [frozenAngle] at h
            subst ψ
            exact (hden hden').elim
    | pole φ hφ hden =>
        cases g with
        | regular ψ hψ hden' =>
            dsimp [frozenAngle] at h
            subst ψ
            exact (hden' hden).elim
        | pole ψ hψ hden' =>
            rfl
  · exact frozen_value_eq_of_reflection f g h

/-- The same-assignment frozen-value invariance transported across equal
physical keys. -/
theorem frozen_value_eq_of_same_assignment_of_keys {k l : Key} (hkl : k = l)
    (f : Frozen k) (g : Frozen l)
    (h : frozenAngle g = frozenAngle f ∨ frozenAngle g = l.angle - frozenAngle f) :
    f.value = g.value := by
  subst l
  exact frozen_value_eq_of_same_assignment f g h

/-- Equal frozen values on two physical rows recover the same unordered
normalized active area pair. -/
theorem physical_active_area_pair_of_frozen_eq {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z}
    {L M : ℝ} {hL : 0 < L} {hM : 0 < M}
    (P : PhysicalRow v hv L hL) (Q : PhysicalRow z hz M hM)
    (hkey : P.row.key = Q.row.key) (hval : P.row.fixed.value = Q.row.fixed.value)
    (hP0 : 0 ≤ areaFrozenAngle v L hL P.ρ P.row.key)
    (hQ0 : 0 ≤ areaFrozenAngle z M hM Q.ρ Q.row.key) :
    ({rowArea P 0, rowArea P 1} : Multiset ℝ) = {rowArea Q 0, rowArea Q 1} := by
  have href := frozen_value_reflection_of_keys hkey P.row.fixed Q.row.fixed
    (by rw [row_frozen_angle]; exact hP0)
    (by rw [row_frozen_angle]; exact P.frozen_le_half.trans (by linarith [P.row.key.anglePos]))
    (by rw [row_frozen_angle]; exact hQ0)
    (by rw [row_frozen_angle]; exact Q.frozen_le_half.trans (by linarith [Q.row.key.anglePos]))
    hval
  have hpairs := angularAreaPair_reflection Q.row.key.Q Q.row.key.angle href
  rw [row_frozen_angle P, row_frozen_angle Q] at hpairs
  calc
    ({rowArea P 0, rowArea P 1} : Multiset ℝ) =
        angularAreaPair P.row.key.Q P.row.key.angle
          (areaFrozenAngle v L hL P.ρ P.row.key) := (row_active_area_pair P hP0).symm
    _ = angularAreaPair Q.row.key.Q Q.row.key.angle
          (areaFrozenAngle z M hM Q.ρ Q.row.key) := by
      rw [show P.row.key.Q = Q.row.key.Q from congrArg Key.Q hkey,
        show P.row.key.angle = Q.row.key.angle from congrArg Key.angle hkey]
      exact hpairs.symm
    _ = {rowArea Q 0, rowArea Q 1} := row_active_area_pair Q hQ0

/-- Equal paired areas and a common key determine the area-computed frozen
angle on the sorted first-half interval. -/
theorem row_frozen_angle_eq_of_areas {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z}
    {L M : ℝ} {hL : 0 < L} {hM : 0 < M}
    (P : PhysicalRow v hv L hL) (Q : PhysicalRow z hz M hM)
    (hkey : P.row.key = Q.row.key)
    (h0 : rowArea P 0 = rowArea Q 0) (h1 : rowArea P 1 = rowArea Q 1)
    (hP0 : 0 ≤ areaFrozenAngle v L hL P.ρ P.row.key)
    (hQ0 : 0 ≤ areaFrozenAngle z M hM Q.ρ Q.row.key) :
    areaFrozenAngle v L hL P.ρ P.row.key = areaFrozenAngle z M hM Q.ρ Q.row.key := by
  have hsinP := row_frozen_sin P
  have hsinQ := row_frozen_sin Q
  let φ := areaFrozenAngle v L hL P.ρ P.row.key
  let ψ := areaFrozenAngle z M hM Q.ρ Q.row.key
  change Real.sin φ = (rowArea P 0 - rowArea P 1 * Real.cos P.row.key.angle) /
    P.row.key.Q at hsinP
  change Real.sin ψ = (rowArea Q 0 - rowArea Q 1 * Real.cos Q.row.key.angle) /
    Q.row.key.Q at hsinQ
  rw [h0, h1, hkey] at hsinP
  have hsin : Real.sin φ = Real.sin ψ := hsinP.trans hsinQ.symm
  change φ = ψ
  apply Real.strictMonoOn_sin.injOn
  · have hle : φ ≤ P.row.key.angle / 2 := P.frozen_le_half
    have hβ := P.row.key.angleLt
    exact ⟨by linarith, by linarith⟩
  · have hle : ψ ≤ Q.row.key.angle / 2 := Q.frozen_le_half
    have hβ := Q.row.key.angleLt
    exact ⟨by linarith, by linarith⟩
  · exact hsin

/-- Equal paired areas and a common key therefore give the same frozen
value. -/
theorem row_frozen_value_eq_of_areas {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z}
    {L M : ℝ} {hL : 0 < L} {hM : 0 < M}
    (P : PhysicalRow v hv L hL) (Q : PhysicalRow z hz M hM)
    (hkey : P.row.key = Q.row.key)
    (h0 : rowArea P 0 = rowArea Q 0) (h1 : rowArea P 1 = rowArea Q 1)
    (hP0 : 0 ≤ areaFrozenAngle v L hL P.ρ P.row.key)
    (hQ0 : 0 ≤ areaFrozenAngle z M hM Q.ρ Q.row.key) :
    P.row.fixed.value = Q.row.fixed.value := by
  apply frozen_value_eq_of_same_assignment_of_keys hkey
  left
  rw [row_frozen_angle, row_frozen_angle]
  exact (row_frozen_angle_eq_of_areas P Q hkey h0 h1 hP0 hQ0).symm

end HearingTetrahedra.Inverse
