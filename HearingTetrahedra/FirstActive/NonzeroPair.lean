import HearingTetrahedra.FirstActive.MarkedFoot

/-!
# The type `pair false` under the comparison condition

The cross-edge reflection bounds select `ac` away from the hinge and `bd` on the hinge.  The comparison inequality is a hypothesis; it does not hold for every tetrahedron of this type.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram CumulativeOrders
open InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

/-- The normalized P chart used for the first-active comparison. -/
structure NonzeroPairChart (v : Face → Point) where
  /-- The tetrahedron is nondegenerate. -/
  independent : AffineIndependent ℝ v
  /-- A labeling of the two right pairs. -/
  σ : Equiv.Perm Face
  /-- The first axial coordinate. -/
  x : ℝ
  /-- The second axial coordinate. -/
  y : ℝ
  /-- The mixed transverse pairing. -/
  H : ℝ
  /-- The first coordinate is in the open unit interval. -/
  hx0 : 0 < x
  /-- The first coordinate is below one. -/
  hx1 : x < 1
  /-- The second coordinate is positive. -/
  hy0 : 0 < y
  /-- The second coordinate is below one. -/
  hy1 : y < 1
  /-- The comparison normalization has x+y at least one. -/
  hxy : 1 ≤ x + y
  /-- The transverse pairing is positive. -/
  hH : 0 < H
  /-- The comparison inequality of `Rigidity.NonzeroPairComparisonDomain` in a normalized chart. -/
  comparison : (1 / 2 : ℝ) * x * y * (1 - x) * (1 - y) ≤ H ^ 2
  /-- The determinant is positive. -/
  hD : 0 < x * y * (1 - x) * (1 - y) - H ^ 2
  /-- Squared norms of the four outward normals. -/
  norm_a : ‖grad v (σ 0)‖ ^ 2 = x
  /-- The second right-pair norm. -/
  norm_b : ‖grad v (σ 1)‖ ^ 2 = 1 - x
  /-- The third norm. -/
  norm_c : ‖grad v (σ 2)‖ ^ 2 = y
  /-- The fourth norm. -/
  norm_d : ‖grad v (σ 3)‖ ^ 2 = 1 - y
  /-- The mixed normal products. -/
  dot_ac : ⟪grad v (σ 0), grad v (σ 2)⟫ = H - x * y
  /-- The second cross product. -/
  dot_ad : ⟪grad v (σ 0), grad v (σ 3)⟫ = -x * (1 - y) - H
  /-- The third cross product. -/
  dot_bc : ⟪grad v (σ 1), grad v (σ 2)⟫ = -(1 - x) * y - H
  /-- The fourth cross product. -/
  dot_bd : ⟪grad v (σ 1), grad v (σ 3)⟫ = H - (1 - x) * (1 - y)
  /-- The first right pair. -/
  right_ab : ⟪grad v (σ 0), grad v (σ 1)⟫ = 0
  /-- The second right pair. -/
  right_cd : ⟪grad v (σ 2), grad v (σ 3)⟫ = 0
  /-- The squared resultant of a+c. -/
  resultant_ac : ‖grad v (σ 0) + grad v (σ 2)‖ ^ 2 = x + y - 2 * x * y + 2 * H
  /-- The other cross resultant has complementary square. -/
  resultant_ad : ‖grad v (σ 0) + grad v (σ 3)‖ ^ 2 =
    1 - (x + y - 2 * x * y + 2 * H)

namespace NonzeroPairChart

variable {w : Face → Point} (C : NonzeroPairChart w)

/-- The first complementary axial coordinate. -/
def u : ℝ := 1 - C.x

/-- The second complementary axial coordinate. -/
def v : ℝ := 1 - C.y

/-- The squared resultant of a+c. -/
def U : ℝ := C.x + C.y - 2 * C.x * C.y + 2 * C.H

/-- The determinant of the P chart. -/
def D : ℝ := C.x * C.y * C.u * C.v - C.H ^ 2

/-- The reciprocal squared half-length attached to a resultant denominator. -/
def rhoSq (T : ℝ) : ℝ := 1 + C.D / T

/-- The selected off-hinge half-length. -/
def dOff : ℝ := Real.sqrt (C.rhoSq (C.x * C.y * C.U))

/-- The selected hinge half-length. -/
def dHinge : ℝ := 1 / Real.sqrt C.U

/-- Positivity and the unit bounds for the complementary coordinates. -/
theorem uv_bounds : 0 < C.u ∧ C.u < 1 ∧ 0 < C.v ∧ C.v < 1 := by
  exact ⟨sub_pos.mpr C.hx1, sub_lt_self 1 C.hx0,
    sub_pos.mpr C.hy1, sub_lt_self 1 C.hy0⟩

/-- The product `xy` dominates `uv`. -/
theorem xy_ge_uv : C.u * C.v ≤ C.x * C.y := by
  have h := C.hxy
  dsimp only [u, v]
  nlinarith

/-- The determinant in the complementary coordinates is positive. -/
theorem D_pos : 0 < C.D := by
  have h := C.hD
  dsimp only [D, u, v]
  exact h

/-- The squared cross resultant is positive. -/
theorem U_pos : 0 < C.U := by
  have hxv : 0 < C.x * (1 - C.y) := mul_pos C.hx0 (sub_pos.mpr C.hy1)
  have hyu : 0 < C.y * (1 - C.x) := mul_pos C.hy0 (sub_pos.mpr C.hx1)
  dsimp only [U]
  nlinarith [C.hH]

/-- The hinge parameter `z = 1-u-v` is positive on the hinge. -/
theorem hinge_z_pos (hh : C.H = C.u * C.v) : 0 < 1 - C.u - C.v := by
  obtain ⟨hu, -, hv, -⟩ := C.uv_bounds
  have hp : 0 < C.u * C.v := mul_pos hu hv
  have hprod : 0 < (C.u * C.v) * (1 - C.u - C.v) := by
    have hd := C.D_pos
    rw [NonzeroPairChart.D, hh] at hd
    dsimp only [u, v] at hd ⊢
    nlinarith only [hd]
  exact (mul_pos_iff_of_pos_left hp).mp hprod

/-- The hinge resultant is `u+v`. -/
theorem resultant_hinge (hh : C.H = C.u * C.v) : C.U = C.u + C.v := by
  dsimp only [u, v] at hh
  dsimp only [U, u, v]
  rw [hh]
  ring

/-- The hinge parameter satisfies `z ≤ uv`. -/
theorem hinge_z_le_uv (hh : C.H = C.u * C.v) : 1 - C.u - C.v ≤ C.u * C.v := by
  obtain ⟨hu, -, hv, -⟩ := C.uv_bounds
  have hp : 0 < C.u * C.v := mul_pos hu hv
  have hcomp := C.comparison
  rw [hh] at hcomp
  change (1 / 2 : ℝ) * C.x * C.y * C.u * C.v ≤ (C.u * C.v) ^ 2 at hcomp
  rw [show (1 / 2 : ℝ) * C.x * C.y * C.u * C.v =
    (1 / 2) * (C.x * C.y) * (C.u * C.v) by ring] at hcomp
  have hxyz : C.x * C.y = C.u * C.v + (1 - C.u - C.v) := by
    dsimp only [u, v]
    ring
  have hprod : (1 - C.u - C.v) * (C.u * C.v) ≤ (C.u * C.v) * (C.u * C.v) := by
    rw [hxyz] at hcomp
    nlinarith only [hcomp]
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith only [hprod]

/-- The hinge selected half-length exceeds one. -/
theorem dHinge_gt_one (hh : C.H = C.u * C.v) : 1 < C.dHinge := by
  have hz := C.hinge_z_pos hh
  have hU : C.U < 1 := by
    rw [C.resultant_hinge hh]
    linarith
  have hroot : Real.sqrt C.U < 1 := (Real.sqrt_lt' zero_lt_one).2 (by nlinarith)
  exact (lt_div_iff₀ (Real.sqrt_pos.2 C.U_pos)).mpr (by simpa using hroot)

/-- The selected half-length on the hinge has reciprocal square `U`. -/
theorem dHinge_sq : C.dHinge ^ 2 = (C.U)⁻¹ := by
  calc
    C.dHinge ^ 2 = (1 : ℝ) ^ 2 / (Real.sqrt C.U) ^ 2 := by rw [dHinge, div_pow]
    _ = 1 / C.U := by rw [one_pow, Real.sq_sqrt C.U_pos.le]
    _ = (C.U)⁻¹ := one_div C.U

end NonzeroPairChart

end HearingTetrahedra.FirstActive
