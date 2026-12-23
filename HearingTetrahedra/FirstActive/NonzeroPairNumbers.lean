import HearingTetrahedra.FirstActive.NonzeroPair

/-!
# Scalar comparisons on the type-P star chart

The comparison inequality makes the cross-edge denominator `x*y*U` larger than the other three
denominators. Consequently its reciprocal squared half-length is the smallest.

On the hinge, the value `1/U` belongs to `bd`, whose denominator is
`u*v*U`.  The denominator `x*y*U` instead belongs to `ac`; these two
denominators are distinct on the hinge since the determinant is positive.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram CumulativeOrders
open InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

namespace NonzeroPairChart

variable {v : Face → Point} (C : NonzeroPairChart v)

/-- The comparison inequality implies the strengthened lower bound `uv < 2H`. -/
theorem uv_lt_two_H : C.u * C.v < 2 * C.H := by
  have hu : 0 < C.u := sub_pos.mpr C.hx1
  have hv : 0 < C.v := sub_pos.mpr C.hy1
  have huv : 0 < C.u * C.v := mul_pos hu hv
  have hcomp := C.comparison
  have hge : 0 ≤ (C.x * C.y - C.u * C.v) * (C.u * C.v) :=
    mul_nonneg (sub_nonneg.mpr C.xy_ge_uv) huv.le
  have hsq : (C.u * C.v) ^ 2 ≤ 2 * C.H ^ 2 := by
    dsimp only [NonzeroPairChart.u, NonzeroPairChart.v] at hge ⊢
    nlinarith
  by_contra! hle
  have hsum : 0 < C.u * C.v + 2 * C.H :=
    add_pos huv (mul_pos (by norm_num) C.hH)
  have hprod : 0 ≤ (C.u * C.v - 2 * C.H) * (C.u * C.v + 2 * C.H) :=
    mul_nonneg (sub_nonneg.mpr hle) hsum.le
  nlinarith [mul_pos C.hH C.hH]

/-- The resultant exceeds the first complementary coordinate. -/
theorem U_gt_u : C.u < C.U := by
  have h := C.uv_lt_two_H
  have hxv : 0 < C.x * C.v := mul_pos C.hx0 (sub_pos.mpr C.hy1)
  dsimp only [U, NonzeroPairChart.u, NonzeroPairChart.v] at h hxv ⊢
  nlinarith

/-- The resultant exceeds the second complementary coordinate. -/
theorem U_gt_v : C.v < C.U := by
  have h := C.uv_lt_two_H
  have hyu : 0 < C.y * C.u := mul_pos C.hy0 (sub_pos.mpr C.hx1)
  dsimp only [U, NonzeroPairChart.u, NonzeroPairChart.v] at h hyu ⊢
  nlinarith

/-- The determinant bound also gives the arithmetic-mean upper bound for `H`. -/
theorem two_H_lt_xy_add_uv : 2 * C.H < C.x * C.y + C.u * C.v := by
  have hxyprod : 0 < C.x * C.y := mul_pos C.hx0 C.hy0
  have huv : 0 < C.u * C.v :=
    mul_pos (sub_pos.mpr C.hx1) (sub_pos.mpr C.hy1)
  have hD : C.H ^ 2 < (C.x * C.y) * (C.u * C.v) := by
    have h := C.D_pos
    dsimp only [D] at h
    nlinarith
  by_contra! hle
  have hsum : 0 < 2 * C.H + (C.x * C.y + C.u * C.v) :=
    add_pos (mul_pos (by norm_num) C.hH) (add_pos hxyprod huv)
  have hprod : 0 ≤
      (2 * C.H - (C.x * C.y + C.u * C.v)) *
        (2 * C.H + (C.x * C.y + C.u * C.v)) :=
    mul_nonneg (sub_nonneg.mpr hle) hsum.le
  nlinarith [sq_nonneg (C.x * C.y - C.u * C.v)]

/-- The complementary squared resultant `1-U` is positive. -/
theorem one_sub_U_pos : 0 < 1 - C.U := by
  have h := C.two_H_lt_xy_add_uv
  dsimp only [U]
  dsimp only [NonzeroPairChart.u, NonzeroPairChart.v] at h ⊢
  nlinarith

/-- A larger positive resultant denominator gives a smaller value of `rhoSq`. -/
theorem rhoSq_le_of_denominator_le {S T : ℝ} (hS : 0 < S) (hST : S ≤ T) :
    C.rhoSq T ≤ C.rhoSq S := by
  have hT : 0 < T := hS.trans_le hST
  have hdiv : C.D / T ≤ C.D / S := by
    apply (div_le_div_iff₀ hT hS).mpr
    exact mul_le_mul_of_nonneg_left hST C.D_pos.le
  dsimp only [rhoSq]
  linarith

/-- Strictly larger positive resultant denominators give strictly smaller `rhoSq`. -/
theorem rhoSq_lt_of_denominator_lt {S T : ℝ} (hS : 0 < S) (hST : S < T) :
    C.rhoSq T < C.rhoSq S := by
  have hT : 0 < T := hS.trans hST
  have hdiv : C.D / T < C.D / S := by
    apply (div_lt_div_iff₀ hT hS).mpr
    exact mul_lt_mul_of_pos_left hST C.D_pos
  dsimp only [rhoSq]
  linarith

/-- On positive denominators, `rhoSq` remembers the denominator. -/
theorem rhoSq_eq_iff {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    C.rhoSq S = C.rhoSq T ↔ S = T := by
  constructor
  · intro h
    have hdiv : C.D / S = C.D / T := by
      dsimp only [rhoSq] at h
      linarith
    have hmul : C.D * T = C.D * S := (div_eq_div_iff hS.ne' hT.ne').mp hdiv
    exact (mul_left_cancel₀ C.D_pos.ne' hmul).symm
  · intro h
    rw [h]

/-- Equality of `xy` and `uv` characterizes the normalization boundary `x+y=1`. -/
theorem xy_eq_uv_iff : C.x * C.y = C.u * C.v ↔ C.x + C.y = 1 := by
  dsimp only [NonzeroPairChart.u, NonzeroPairChart.v]
  constructor <;> intro h <;> nlinarith

/-- The off-hinge `ac` value is at most the `bd` value.

The scalar inequality also holds on the hinge, so no case hypothesis is needed. -/
theorem rhoSq_ac_le_bd : C.rhoSq (C.x * C.y * C.U) ≤ C.rhoSq (C.u * C.v * C.U) := by
  have huvU : 0 < C.u * C.v * C.U :=
    mul_pos (mul_pos (sub_pos.mpr C.hx1) (sub_pos.mpr C.hy1)) C.U_pos
  apply C.rhoSq_le_of_denominator_le huvU
  exact mul_le_mul_of_nonneg_right C.xy_ge_uv C.U_pos.le

/-- Equality between the `ac` and `bd` values occurs exactly when `x+y=1`. -/
theorem rhoSq_ac_eq_bd_iff :
    C.rhoSq (C.x * C.y * C.U) = C.rhoSq (C.u * C.v * C.U) ↔ C.x + C.y = 1 := by
  have hxyU : 0 < C.x * C.y * C.U := mul_pos (mul_pos C.hx0 C.hy0) C.U_pos
  have huvU : 0 < C.u * C.v * C.U :=
    mul_pos (mul_pos (sub_pos.mpr C.hx1) (sub_pos.mpr C.hy1)) C.U_pos
  rw [C.rhoSq_eq_iff hxyU huvU]
  constructor
  · intro h
    have hp : C.x * C.y = C.u * C.v := mul_right_cancel₀ C.U_pos.ne' h
    exact C.xy_eq_uv_iff.mp hp
  · intro h
    have hp : C.x * C.y = C.u * C.v := C.xy_eq_uv_iff.mpr h
    rw [hp]

/-- The off-hinge `ac` value is strictly smaller than the `ad` value. -/
theorem rhoSq_ac_lt_ad :
    C.rhoSq (C.x * C.y * C.U) < C.rhoSq (C.x * C.v * (1 - C.U)) := by
  have hbase : C.v * (1 - C.U) < C.y * C.U := by
    have h := C.U_gt_v
    dsimp only [NonzeroPairChart.v] at h ⊢
    nlinarith
  have hdenom : C.x * C.v * (1 - C.U) < C.x * C.y * C.U := by
    have h := mul_lt_mul_of_pos_left hbase C.hx0
    simpa only [mul_assoc] using h
  have hpos : 0 < C.x * C.v * (1 - C.U) :=
    mul_pos (mul_pos C.hx0 (sub_pos.mpr C.hy1)) C.one_sub_U_pos
  exact C.rhoSq_lt_of_denominator_lt hpos hdenom

/-- The off-hinge `ac` value is strictly smaller than the `bc` value. -/
theorem rhoSq_ac_lt_bc :
    C.rhoSq (C.x * C.y * C.U) < C.rhoSq (C.u * C.y * (1 - C.U)) := by
  have hbase : C.u * (1 - C.U) < C.x * C.U := by
    have h := C.U_gt_u
    dsimp only [NonzeroPairChart.u] at h ⊢
    nlinarith
  have hdenom : C.u * C.y * (1 - C.U) < C.x * C.y * C.U := by
    have h := mul_lt_mul_of_pos_left hbase C.hy0
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  have hpos : 0 < C.u * C.y * (1 - C.U) :=
    mul_pos (mul_pos (sub_pos.mpr C.hx1) C.hy0) C.one_sub_U_pos
  exact C.rhoSq_lt_of_denominator_lt hpos hdenom

/-- On the hinge, the determinant is `uv` times the hinge parameter. -/
theorem hinge_D (hh : C.H = C.u * C.v) :
    C.D = C.u * C.v * (1 - C.u - C.v) := by
  dsimp only [D]
  rw [hh]
  dsimp only [NonzeroPairChart.u, NonzeroPairChart.v]
  ring

/-- On the hinge, `1-U` is the hinge parameter. -/
theorem hinge_one_sub_U (hh : C.H = C.u * C.v) : 1 - C.U = 1 - C.u - C.v := by
  rw [C.resultant_hinge hh]
  ring

/-- On the hinge, the first axial coordinate is smaller than the resultant. -/
theorem hinge_x_lt_U (hh : C.H = C.u * C.v) : C.x < C.U := by
  have hz := C.hinge_z_le_uv hh
  have hu : 0 < C.u := sub_pos.mpr C.hx1
  have hv1 : C.v < 1 := sub_lt_self 1 C.hy0
  have huv : C.u * C.v < C.u := by
    simpa using mul_lt_mul_of_pos_left hv1 hu
  have hx : C.x = C.v + (1 - C.u - C.v) := by
    dsimp only [NonzeroPairChart.u, NonzeroPairChart.v]
    ring
  rw [hx, C.resultant_hinge hh]
  linarith

/-- On the hinge, the second axial coordinate is smaller than the resultant. -/
theorem hinge_y_lt_U (hh : C.H = C.u * C.v) : C.y < C.U := by
  have hz := C.hinge_z_le_uv hh
  have hu1 : C.u < 1 := sub_lt_self 1 C.hx0
  have hv : 0 < C.v := sub_pos.mpr C.hy1
  have huv : C.u * C.v < C.v := by
    simpa using mul_lt_mul_of_pos_right hu1 hv
  have hy : C.y = C.u + (1 - C.u - C.v) := by
    dsimp only [NonzeroPairChart.u, NonzeroPairChart.v]
    ring
  rw [hy, C.resultant_hinge hh]
  linarith

/-- On the hinge, the reciprocal squared half-length of `bd` is `1/U`. -/
theorem hinge_rhoSq_bd (hh : C.H = C.u * C.v) :
    C.rhoSq (C.u * C.v * C.U) = 1 / C.U := by
  have huv : C.u * C.v ≠ 0 :=
    mul_ne_zero (sub_pos.mpr C.hx1).ne' (sub_pos.mpr C.hy1).ne'
  have hu : C.u ≠ 0 := (sub_pos.mpr C.hx1).ne'
  have hv : C.v ≠ 0 := (sub_pos.mpr C.hy1).ne'
  have hsum : C.u + C.v ≠ 0 := by
    rw [← C.resultant_hinge hh]
    exact C.U_pos.ne'
  dsimp only [rhoSq]
  rw [C.hinge_D hh, C.resultant_hinge hh]
  field_simp
  ring

/-- On the hinge, the reciprocal squared half-length of `ad` is `1/x`. -/
theorem hinge_rhoSq_ad (hh : C.H = C.u * C.v) :
    C.rhoSq (C.x * C.v * (1 - C.U)) = 1 / C.x := by
  have hv : C.v ≠ 0 := (sub_pos.mpr C.hy1).ne'
  have hz : 0 < 1 - C.u - C.v := C.hinge_z_pos hh
  dsimp only [rhoSq]
  rw [C.hinge_D hh, C.hinge_one_sub_U hh]
  field_simp [C.hx0.ne', hv, hz.ne']
  dsimp only [NonzeroPairChart.u, NonzeroPairChart.v]
  ring

/-- On the hinge, the reciprocal squared half-length of `bc` is `1/y`. -/
theorem hinge_rhoSq_bc (hh : C.H = C.u * C.v) :
    C.rhoSq (C.u * C.y * (1 - C.U)) = 1 / C.y := by
  have hu : C.u ≠ 0 := (sub_pos.mpr C.hx1).ne'
  have hz : 0 < 1 - C.u - C.v := C.hinge_z_pos hh
  dsimp only [rhoSq]
  rw [C.hinge_D hh, C.hinge_one_sub_U hh]
  field_simp [C.hy0.ne', hu, hz.ne']
  dsimp only [NonzeroPairChart.u, NonzeroPairChart.v]
  ring

end NonzeroPairChart

end HearingTetrahedra.FirstActive
