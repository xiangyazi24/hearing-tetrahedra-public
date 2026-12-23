import HearingTetrahedra.LowContactFormula.TriangleBall

/-!
# The transverse position of a pair in a triangle

A pair of vectors `u, v` with sum `A` is seen from a triangle with side `A`.  The components of `u`
along the axis from the midpoint of the side to the center of the circle and along the normal of the
triangle are determined by the inner products of the vectors.
-/

noncomputable section

open Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The vector from the midpoint of a side to the center of the circle. -/
def centerShift (A y : V) : V := centerOffset A y - (1 / 2 : ℝ) • A

/-- The vector from the midpoint of a side to the center is orthogonal to the side. -/
theorem centerShift_perp {A y : V} (h : 0 < gramMinor A y) : ⟪centerShift A y, A⟫ = 0 := by
  have h1 := centerOffset_left h
  rw [centerShift, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

/-- The reflected triangle has the opposite shift. -/
theorem centerShift_neg {A y : V} (h : 0 < gramMinor A y) :
    centerShift A (A - y) = -centerShift A y := by
  rw [centerShift, centerShift, centerOffset_sub h]
  module

/-- The component of a vector along the axis. -/
theorem inner_centerShift {A y : V} (h : 0 < gramMinor A y) (u : V) :
    2 * ⟪centerShift A y, u⟫ * gramMinor A y =
      (‖y‖ ^ 2 - ⟪A, y⟫) * (‖A‖ ^ 2 * ⟪y, u⟫ - ⟪A, y⟫ * ⟪A, u⟫) := by
  rw [centerShift, centerOffset, inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left]
  have h1 : gramMinor A y = ‖A‖ ^ 2 * ‖y‖ ^ 2 - ⟪A, y⟫ ^ 2 := rfl
  field_simp
  rw [h1]
  ring

/-- The component of a vector along the normal of a plane. -/
theorem inner_normal_sq [FiniteDimensional ℝ V] (hV : finrank ℝ V = 3) {A y e₀ : V}
    (h : 0 < gramMinor A y) (he₀ : ‖e₀‖ = 1) (h₁ : ⟪e₀, A⟫ = 0) (h₂ : ⟪e₀, y⟫ = 0) (u : V) :
    gramMinor A y * (‖A‖ ^ 2 * ⟪e₀, u⟫ ^ 2) = gramMinor A u * gramMinor A y -
      (‖A‖ ^ 2 * ⟪y, u⟫ - ⟪A, y⟫ * ⟪A, u⟫) ^ 2 := by
  obtain ⟨e₁, -, -, -, h5, h6⟩ := exists_plane_frame hV h he₀ h₁ h₂
  have hA : 0 < ‖A‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    rw [← h0, zero_mul] at h5
    exact (Real.sqrt_pos.mpr h).ne h5
  have h7 (v : V) : ⟪(‖A‖)⁻¹ • A, v⟫ = ⟪A, v⟫ / ‖A‖ := by
    rw [real_inner_smul_left]
    ring
  have hu := h6 u
  have hp := h6 (y + u)
  have hy := h6 y
  rw [norm_add_sq_real] at hp
  simp only [h7] at hu hp hy
  rw [inner_add_right, inner_add_right, inner_add_right, h₂] at hp
  rw [h₂] at hy
  have hpolar : ⟪y, u⟫ = ⟪A, y⟫ * ⟪A, u⟫ / ‖A‖ ^ 2 + ⟪e₁, y⟫ * ⟪e₁, u⟫ := by
    have e1 : (⟪A, y⟫ + ⟪A, u⟫) / ‖A‖ = ⟪A, y⟫ / ‖A‖ + ⟪A, u⟫ / ‖A‖ := add_div _ _ _
    rw [e1] at hp
    have e2 : ⟪A, y⟫ * ⟪A, u⟫ / ‖A‖ ^ 2 = ⟪A, y⟫ / ‖A‖ * (⟪A, u⟫ / ‖A‖) := by
      field_simp
    rw [e2]
    linear_combination (1 / 2 : ℝ) * (hp - hu - hy)
  have h8 : (‖A‖ * ⟪e₁, y⟫) ^ 2 = gramMinor A y := by
    rw [real_inner_comm, h5, Real.sq_sqrt h.le]
  have h9 : ‖A‖ ^ 2 * ⟪y, u⟫ - ⟪A, y⟫ * ⟪A, u⟫ = ‖A‖ ^ 2 * (⟪e₁, y⟫ * ⟪e₁, u⟫) := by
    rw [hpolar]
    field_simp
    ring
  have h10 : gramMinor A u = ‖A‖ ^ 2 * (⟪e₁, u⟫ ^ 2 + ⟪e₀, u⟫ ^ 2) := by
    rw [gramMinor, hu]
    field_simp
    ring
  rw [h9, h10]
  linear_combination ‖A‖ ^ 2 * ⟪e₁, u⟫ ^ 2 * h8

/-- The mixed minor of two pairs of vectors. -/
def crossMinor (a b c d : V) : ℝ := ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫

/-- The Gram minor is homogeneous of degree four. -/
theorem gramMinor_smul (s : ℝ) (x y : V) :
    gramMinor (s • x) (s • y) = s ^ 4 * gramMinor x y := by
  simp only [gramMinor, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- The mixed minor is homogeneous of degree four. -/
theorem crossMinor_smul (s : ℝ) (x y z w : V) :
    crossMinor (s • x) (s • y) (s • z) (s • w) = s ^ 4 * crossMinor x y z w := by
  simp only [crossMinor, real_inner_smul_left, real_inner_smul_right]
  ring

section Sum

variable {a b c d : V}

omit [InnerProductSpace ℝ V] in
/-- The third of four vectors with sum zero. -/
private theorem eq_last (h : a + b + c + d = 0) : c = -(a + b) - d := by
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← h]
  abel

/-- The minor of the triangle in terms of two of its sides. -/
theorem gramMinor_side (h : a + b + c + d = 0) : gramMinor (a + b) (-d) = gramMinor c d := by
  have h1 : a + b = -(c + d) := by
    rw [eq_neg_iff_add_eq_zero, ← h]
    abel
  rw [h1]
  simp only [gramMinor, norm_neg, inner_neg_neg, norm_add_sq_real, inner_add_left,
    real_inner_self_eq_norm_sq]
  ring

/-- The minor is unchanged when one vector is added to the other. -/
theorem gramMinor_sum : gramMinor (a + b) a = gramMinor a b := by
  simp only [gramMinor, norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq,
    real_inner_comm a b]
  ring

/-- The mixed minor in terms of the merged side and the last step. -/
theorem crossMinor_eq (h : a + b + c + d = 0) :
    ‖a + b‖ ^ 2 * ⟪-d, a⟫ - ⟪a + b, -d⟫ * ⟪a + b, a⟫ = -crossMinor a b c d := by
  rw [crossMinor, eq_last h]
  simp only [norm_add_sq_real, inner_add_left, inner_add_right, inner_sub_right, inner_neg_left,
    inner_neg_right, real_inner_self_eq_norm_sq, real_inner_comm a b, real_inner_comm a d]
  ring

/-- The inner product of the last two of four vectors with sum zero. -/
theorem side_sub (h : a + b + c + d = 0) : ‖-d‖ ^ 2 - ⟪a + b, -d⟫ = -⟪c, d⟫ := by
  rw [eq_last h]
  simp only [norm_neg, inner_neg_right, inner_sub_left, inner_neg_left,
    real_inner_self_eq_norm_sq]
  ring

/-- The component of the first vector along the axis. -/
theorem inner_shift_first (h : a + b + c + d = 0) (hm : 0 < gramMinor c d) :
    2 * ⟪centerShift (a + b) (-d), a⟫ * gramMinor c d = ⟪c, d⟫ * crossMinor a b c d := by
  have h1 := inner_centerShift (A := a + b) (y := -d) (by rwa [gramMinor_side h]) a
  rw [gramMinor_side h, side_sub h, crossMinor_eq h] at h1
  rw [h1]
  ring

/-- The component of the first vector along the normal. -/
theorem inner_normal_first [FiniteDimensional ℝ V] (hV : finrank ℝ V = 3)
    (h : a + b + c + d = 0) (hm : 0 < gramMinor c d) {e₀ : V} (he₀ : ‖e₀‖ = 1)
    (h₁ : ⟪e₀, a + b⟫ = 0) (h₂ : ⟪e₀, d⟫ = 0) :
    gramMinor c d * (‖a + b‖ ^ 2 * ⟪e₀, a⟫ ^ 2) =
      gramMinor a b * gramMinor c d - crossMinor a b c d ^ 2 := by
  have h3 := inner_normal_sq hV (A := a + b) (y := -d) (by rwa [gramMinor_side h]) he₀ h₁
    (by rw [inner_neg_right, h₂, neg_zero]) a
  rw [gramMinor_side h, gramMinor_sum, crossMinor_eq h, neg_sq] at h3
  exact h3

/-- A unit normal of a plane in space. -/
theorem exists_normal [FiniteDimensional ℝ V] (hV : finrank ℝ V = 3) {c d : V}
    (hm : 0 < gramMinor c d) : ∃ e₀ : V, ‖e₀‖ = 1 ∧ ⟪e₀, c⟫ = 0 ∧ ⟪e₀, d⟫ = 0 := by
  have h3 : gramMinor c d = ‖c‖ ^ 2 * ‖d‖ ^ 2 - ⟪c, d⟫ ^ 2 := rfl
  have hc : c ≠ 0 := by
    rintro rfl
    rw [h3, norm_zero, inner_zero_left] at hm
    norm_num at hm
  let y : V := ‖c‖ ^ 2 • d - ⟪c, d⟫ • c
  have hcy : ⟪c, y⟫ = 0 := by
    simp only [y]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hy : y ≠ 0 := fun h0 => by
    have h4 : ⟪d, y⟫ = gramMinor c d := by
      simp only [y]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm c d, h3]
      ring
    rw [h0, inner_zero_right] at h4
    exact hm.ne h4
  obtain ⟨b, hb0, hb1⟩ := exists_adapted_basis hV hc hy hcy
  have o (i j : Fin 3) (h : i ≠ j) : ⟪b i, b j⟫ = 0 := b.orthonormal.2 h
  have e0 : ⟪b 2, c⟫ = 0 := by
    have h5 := o 2 0 (by decide)
    rw [hb0, real_inner_smul_right] at h5
    exact (mul_eq_zero.mp h5).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hc))
  have e1 : ⟪b 2, y⟫ = 0 := by
    have h5 := o 2 1 (by decide)
    rw [hb1, real_inner_smul_right] at h5
    exact (mul_eq_zero.mp h5).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hy))
  refine ⟨b 2, b.orthonormal.1 2, e0, ?_⟩
  simp only [y] at e1
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, e0, mul_zero, sub_zero] at e1
  exact (mul_eq_zero.mp e1).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))

end Sum

end HearingTetrahedra.LowContactFormula
