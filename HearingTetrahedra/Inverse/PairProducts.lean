import HearingTetrahedra.ActiveRow.PhysicalRow
import HearingTetrahedra.Inverse.SecondKey
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Paired area products of a physical row

All areas here are lengths of barycentric normals of the period-normalized tetrahedron.  Thus
the active and mirror resultants both have length `key.Q`; the two paired-product identities
follow from the expansion of their squared lengths.  The third identity is their algebraic
consequence and contains the normalized area product.
-/

noncomputable section

namespace HearingTetrahedra.Inverse

open Matrix WithLp TetraGram AreaNormals ActiveRow
open Rigidity
open scoped BigOperators

/-- A normalized face area in the order carried by a physical row. -/
def rowArea {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (i : Face) : ℝ :=
  len (Geometry.baryNormal (periodVertices v L hL) (P.ρ i))

/-- The row area is the face area divided by three volumes. -/
theorem rowArea_eq_face_div {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (i : Face) :
    rowArea P i = faceArea (periodVertices v L hL) (P.ρ i) /
      (3 * volume (periodVertices v L hL)) :=
  Geometry.len_bary _ (affineIndependent_periodVertices hv L hL) _

/-- Normalized face areas are positive. -/
theorem rowArea_pos {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (i : Face) :
    0 < rowArea P i := by
  rw [rowArea_eq_face_div]
  exact div_pos (faceArea_pos _ (affineIndependent_periodVertices hv L hL) _)
    (mul_pos (by norm_num) (volume_pos _ (affineIndependent_periodVertices hv L hL)))

/-- The mirror opening of a physical row. -/
def rowMirrorAngle {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) : ℝ :=
  opening (Geometry.baryNormal (periodVertices v L hL) (P.ρ 2))
    (Geometry.baryNormal (periodVertices v L hL) (P.ρ 3))

/-- The key's resultant is the length of the mirror normal sum. -/
theorem row_key_Q {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    P.row.key.Q = len (Geometry.baryNormal (periodVertices v L hL) (P.ρ 2) +
      Geometry.baryNormal (periodVertices v L hL) (P.ρ 3)) := by
  rw [P.key_computed]
  rfl

/-- The key's opening is the active normal opening. -/
theorem row_key_angle {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    P.row.key.angle = opening (Geometry.baryNormal (periodVertices v L hL) (P.ρ 0))
      (Geometry.baryNormal (periodVertices v L hL) (P.ρ 1)) := by
  rw [P.key_computed]
  rfl

/-- The physical clock identity gives `Q = sin γ` for the mirror opening. -/
theorem row_key_mirror_sin {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    P.row.key.Q = Real.sin (rowMirrorAngle P) := by
  rw [row_key_Q]
  exact (Geometry.tetrahedron_key (periodVertices v L hL)
    (affineIndependent_periodVertices hv L hL) P.ρ P.s P.t P.radial P.measured).1

/-- The active and mirror resultants have the same length by normal balance. -/
theorem row_resultant_active {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    P.row.key.Q = len (Geometry.baryNormal (periodVertices v L hL) (P.ρ 0) +
      Geometry.baryNormal (periodVertices v L hL) (P.ρ 1)) := by
  let w := periodVertices v L hL
  let a := fun i : Face => Geometry.baryNormal w (P.ρ i)
  have hbal : a 0 + a 1 + a 2 + a 3 = 0 := Geometry.bary_balance w P.ρ
  have hsum : a 2 + a 3 = -(a 0 + a 1) := by
    calc
      a 2 + a 3 = (a 0 + a 1 + a 2 + a 3) - (a 0 + a 1) := by abel
      _ = -(a 0 + a 1) := by rw [hbal, zero_sub]
  rw [row_key_Q]
  change len (a 2 + a 3) = len (a 0 + a 1)
  rw [hsum]
  simpa [add_comm] using Geometry.lenScale (-1) (a 0 + a 1)

/-- The paired-product identity for the active pair. -/
theorem row_active_pair_product {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    (rowArea P 0 + rowArea P 1) ^ 2 - P.row.key.Q ^ 2 =
      2 * (rowArea P 0 * rowArea P 1) * (1 + Real.cos P.row.key.angle) := by
  let w := periodVertices v L hL
  let a := fun i : Face => Geometry.baryNormal w (P.ρ i)
  have ha0 : 0 < len (a 0) := rowArea_pos P 0
  have ha1 : 0 < len (a 1) := rowArea_pos P 1
  have hdot := Geometry.dot_cos (a 0) (a 1) ha0 ha1
  rw [row_resultant_active, row_key_angle]
  change (len (a 0) + len (a 1)) ^ 2 - len (a 0 + a 1) ^ 2 = _
  rw [len_sq]
  simp only [add_dotProduct, dotProduct_add, ← len_sq]
  change _ = 2 * (len (a 0) * len (a 1)) *
    (1 + Real.cos (opening (a 0) (a 1)))
  rw [dotProduct_comm (a 1) (a 0)]
  nlinarith [hdot]

/-- The paired-product identity for the mirror pair. -/
theorem row_mirror_pair_product {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    (rowArea P 2 + rowArea P 3) ^ 2 - P.row.key.Q ^ 2 =
      2 * (rowArea P 2 * rowArea P 3) * (1 + Real.cos (rowMirrorAngle P)) := by
  let w := periodVertices v L hL
  let a := fun i : Face => Geometry.baryNormal w (P.ρ i)
  have ha2 : 0 < len (a 2) := rowArea_pos P 2
  have ha3 : 0 < len (a 3) := rowArea_pos P 3
  have hdot := Geometry.dot_cos (a 2) (a 3) ha2 ha3
  rw [row_key_Q]
  change (len (a 2) + len (a 3)) ^ 2 - len (a 2 + a 3) ^ 2 = _
  rw [len_sq]
  simp only [add_dotProduct, dotProduct_add, ← len_sq]
  change _ = 2 * (len (a 2) * len (a 3)) *
    (1 + Real.cos (opening (a 2) (a 3)))
  rw [dotProduct_comm (a 3) (a 2)]
  nlinarith [hdot]

/-- The product of the four normalized areas in a physical row. -/
def rowAreaProduct {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) : ℝ :=
  rowArea P 0 * rowArea P 1 * rowArea P 2 * rowArea P 3

/-- The third identity follows from the two paired-product identities. -/
theorem row_one_one_product_sum {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    let u := rowArea P 2 + rowArea P 3
    let v := rowArea P 0 + rowArea P 1
    (u * v + P.row.key.Q ^ 2) ^ 2 = P.row.key.Q ^ 2 * (u + v) ^ 2 +
      4 * rowAreaProduct P * (1 + Real.cos (rowMirrorAngle P)) *
        (1 + Real.cos P.row.key.angle) := by
  dsimp only
  have hA := row_active_pair_product P
  have hM := row_mirror_pair_product P
  unfold rowAreaProduct
  linear_combination
    ((rowArea P 0 + rowArea P 1) ^ 2 - P.row.key.Q ^ 2) * hM +
      (2 * (rowArea P 2 * rowArea P 3) * (1 + Real.cos (rowMirrorAngle P))) * hA

/-- For an acute mirror opening, the common key determines `cos γ` as well as
`sin γ`. -/
theorem row_mirror_cos_of_acute {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL)
    (h0 : 0 < rowMirrorAngle P) (hπ : rowMirrorAngle P ≤ Real.pi / 2) :
    Real.cos (rowMirrorAngle P) = Real.sqrt (1 - P.row.key.Q ^ 2) := by
  have hsin := row_key_mirror_sin P
  have hs := Real.sin_sq_add_cos_sq (rowMirrorAngle P)
  have hc : 0 ≤ Real.cos (rowMirrorAngle P) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hπ⟩
  have hsq : Real.cos (rowMirrorAngle P) ^ 2 = 1 - P.row.key.Q ^ 2 := by
    rw [hsin]
    nlinarith
  calc
    Real.cos (rowMirrorAngle P) = Real.sqrt (Real.cos (rowMirrorAngle P) ^ 2) :=
      (Real.sqrt_sq hc).symm
    _ = Real.sqrt (1 - P.row.key.Q ^ 2) := congrArg Real.sqrt hsq

/-- Two rows with the same key and acute mirror openings have the same
mirror cosine. -/
theorem row_mirror_cos_eq_of_common_key {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z}
    {L M : ℝ} {hL : 0 < L} {hM : 0 < M}
    (P : PhysicalRow v hv L hL) (Q : PhysicalRow z hz M hM)
    (hkey : P.row.key = Q.row.key)
    (hP0 : 0 < rowMirrorAngle P) (hPπ : rowMirrorAngle P ≤ Real.pi / 2)
    (hQ0 : 0 < rowMirrorAngle Q) (hQπ : rowMirrorAngle Q ≤ Real.pi / 2) :
    Real.cos (rowMirrorAngle P) = Real.cos (rowMirrorAngle Q) := by
  rw [row_mirror_cos_of_acute P hP0 hPπ, row_mirror_cos_of_acute Q hQ0 hQπ, hkey]

/-- The period-normalized row area in original barycentric units. -/
theorem rowArea_eq_original {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (i : Face) :
    rowArea P i = (L / 2) * (faceArea v (P.ρ i) / (3 * volume v)) := by
  rw [rowArea_eq_face_div]
  have hc : 0 < 2 / L := div_pos (by norm_num) hL
  change faceArea (dilate (2 / L) v) (P.ρ i) / (3 * volume (dilate (2 / L) v)) = _
  have hd : dilate (2 / L) v = CumulativeOrders.dilate (2 / L) v := rfl
  rw [hd, CumulativeOrders.faceArea_dilate, CumulativeOrders.volume_dilate hc]
  have hv' : volume v ≠ 0 := (volume_pos v hv).ne'
  field_simp [hL.ne', hv']

/-- The normalized row product from the original normalized area product and
period. -/
theorem rowAreaProduct_eq_original {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    rowAreaProduct P = (L / 2) ^ 4 * normalizedAreaProduct v := by
  simp only [rowAreaProduct, rowArea_eq_original, normalizedAreaProduct,
    CumulativeOrders.faceAreaProduct]
  rw [← Equiv.prod_comp P.ρ (fun i => faceArea v i)]
  simp only [Fin.prod_univ_four]
  ring

/-- Total normalized surface area in a row's face ordering. -/
def rowSurface {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) : ℝ :=
  rowArea P 0 + rowArea P 1 + rowArea P 2 + rowArea P 3

/-- The normalized row surface from original units. -/
theorem rowSurface_eq_original {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) :
    rowSurface P = (L / 2) * (surfaceArea v / (3 * volume v)) := by
  simp only [rowSurface, rowArea_eq_original, surfaceArea]
  rw [← Equiv.sum_comp P.ρ (fun i => faceArea v i)]
  simp only [Fin.sum_univ_four]
  ring

/-- Common period and normalized area product give the same row area
product. -/
theorem rowAreaProduct_eq_of_common {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z}
    {L M : ℝ} {hL : 0 < L} {hM : 0 < M}
    (P : PhysicalRow v hv L hL) (Q : PhysicalRow z hz M hM)
    (hperiod : L = M) (hproduct : normalizedAreaProduct v = normalizedAreaProduct z) :
    rowAreaProduct P = rowAreaProduct Q := by
  rw [rowAreaProduct_eq_original, rowAreaProduct_eq_original, hperiod, hproduct]

/-- Common period, volume, and surface area give the same normalized row
surface. -/
theorem rowSurface_eq_of_common {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z}
    {L M : ℝ} {hL : 0 < L} {hM : 0 < M}
    (P : PhysicalRow v hv L hL) (Q : PhysicalRow z hz M hM)
    (hperiod : L = M) (hV : volume v = volume z) (hS : surfaceArea v = surfaceArea z) :
    rowSurface P = rowSurface Q := by
  rw [rowSurface_eq_original, rowSurface_eq_original, hperiod, hV, hS]

/-- Active sorting in original units also sorts normalized row areas. -/
theorem row_active_sorted {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) : rowArea P 0 ≤ rowArea P 1 := by
  rw [rowArea_eq_original, rowArea_eq_original]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right P.active_sorted
      (mul_pos (by norm_num) (volume_pos v hv)).le) (by positivity)

end HearingTetrahedra.Inverse
