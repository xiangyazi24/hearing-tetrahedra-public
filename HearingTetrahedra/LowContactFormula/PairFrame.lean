import HearingTetrahedra.LowContactFormula.PairValue
import HearingTetrahedra.LowContact.Triple

/-!
# The transverse frame of two complementary pairs

Two pairs of vectors with opposite resultants have projections to the plane orthogonal to
the resultant.  In an adapted orthonormal frame of this plane, the first vector of the
first pair lies on the first axis, and the first vector of the second pair makes the angle
between the planes of the pairs with that axis.
-/

noncomputable section

open Module InnerProductGeometry Set
open scoped RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open TetraGram CumulativeOrders ContactTypes LowContact

section Frame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- An orthonormal frame adapted to two orthogonal vectors in space. -/
theorem exists_adapted_basis (hV : finrank ℝ V = 3) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : ⟪x, y⟫ = 0) : ∃ b : OrthonormalBasis (Fin 3) ℝ V, b 0 = ‖x‖⁻¹ • x ∧ b 1 = ‖y‖⁻¹ • y := by
  let w : Fin 3 → V := ![‖x‖⁻¹ • x, ‖y‖⁻¹ • y, 0]
  have hx' := norm_ne_zero_iff.mpr hx
  have hy' := norm_ne_zero_iff.mpr hy
  have hw : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩
    · change ⟪‖x‖⁻¹ • x, ‖x‖⁻¹ • x⟫ = _
      rw [if_pos rfl, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    · change ⟪‖x‖⁻¹ • x, ‖y‖⁻¹ • y⟫ = _
      rw [if_neg fun h => absurd (congrArg Subtype.val h) (by decide), real_inner_smul_left,
          real_inner_smul_right, hxy, mul_zero, mul_zero]
    · change ⟪‖y‖⁻¹ • y, ‖x‖⁻¹ • x⟫ = _
      rw [if_neg fun h => absurd (congrArg Subtype.val h) (by decide), real_inner_smul_left,
          real_inner_smul_right, real_inner_comm, hxy,
        mul_zero, mul_zero]
    · change ⟪‖y‖⁻¹ • y, ‖y‖⁻¹ • y⟫ = _
      rw [if_pos rfl, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq (by simp [hV])
  exact ⟨b, hb 0 (by simp), hb 1 (by simp)⟩

omit [FiniteDimensional ℝ V] in
/-- The square of a norm in an orthonormal basis of three vectors. -/
theorem norm_sq_basis (b : OrthonormalBasis (Fin 3) ℝ V) (v : V) :
    ‖v‖ ^ 2 = ⟪b 0, v⟫ ^ 2 + (⟪b 1, v⟫ ^ 2 + ⟪b 2, v⟫ ^ 2) := by
  have h := b.sum_sq_norm_inner_right v
  rw [Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  linarith

omit [FiniteDimensional ℝ V] in
/-- An inner product in an orthonormal basis of three vectors. -/
theorem inner_basis (b : OrthonormalBasis (Fin 3) ℝ V) (v w : V) :
    ⟪v, w⟫ = ⟪b 0, v⟫ * ⟪b 0, w⟫ + (⟪b 1, v⟫ * ⟪b 1, w⟫ + ⟪b 2, v⟫ * ⟪b 2, w⟫) := by
  have h := b.sum_inner_mul_inner v w
  rw [Fin.sum_univ_three] at h
  rw [← h, real_inner_comm (b 0) v, real_inner_comm (b 1) v, real_inner_comm (b 2) v]
  ring

omit [FiniteDimensional ℝ V] in
/-- The sign of one vector of an orthonormal family can be chosen. -/
private theorem exists_sign (u w : V) : ∃ s : ℝ, s ^ 2 = 1 ∧ 0 ≤ ⟪s • u, w⟫ := by
  rcases le_total 0 ⟪u, w⟫ with h | h
  · exact ⟨1, by norm_num, by simpa using h⟩
  · refine ⟨-1, by norm_num, ?_⟩
    rw [real_inner_smul_left]
    linarith

end Frame

/-- The transverse frame of two pairs with opposite resultants. -/
structure PairFrame (a : Fin 4 → Point) (e : Fin 2 → Point) (χ : ℝ) : Prop where
  orthonormal : Orthonormal ℝ e
  /-- The frame is orthogonal to the resultant. -/
  perp : ∀ c, ⟪e c, a 0 + a 1⟫ = 0
  /-- The frame completes the resultant. -/
  split : ∀ v : Point, ‖v‖ ^ 2 =
    ⟪(‖a 0 + a 1‖)⁻¹ • (a 0 + a 1), v⟫ ^ 2 + ∑ c, ⟪e c, v⟫ ^ 2
  first_zero : ⟪e 1, a 0⟫ = 0
  first_sq : (‖a 0 + a 1‖ * ⟪e 0, a 0⟫) ^ 2 = ‖a 0‖ ^ 2 * ‖a 1‖ ^ 2 - ⟪a 0, a 1⟫ ^ 2
  second_cos : ‖a 0 + a 1‖ * ⟪e 0, a 2⟫ =
    √(‖a 2‖ ^ 2 * ‖a 3‖ ^ 2 - ⟪a 2, a 3⟫ ^ 2) * Real.cos χ
  second_sin : ‖a 0 + a 1‖ * ⟪e 1, a 2⟫ =
    √(‖a 2‖ ^ 2 * ‖a 3‖ ^ 2 - ⟪a 2, a 3⟫ ^ 2) * Real.sin χ

/-- **The transverse frame exists.** -/
theorem exists_pairFrame {a : Fin 4 → Point} (hsum : a 0 + a 1 + a 2 + a 3 = 0)
    (h₁ : 0 < ‖a 0‖ ^ 2 * ‖a 1‖ ^ 2 - ⟪a 0, a 1⟫ ^ 2)
    (h₂ : 0 < ‖a 2‖ ^ 2 * ‖a 3‖ ^ 2 - ⟪a 2, a 3⟫ ^ 2) :
    ∃ e, PairFrame a e (Real.arccos √(skewCosSq (a 0) (a 1) (a 2) (a 3))) := by
  set A := a 0 + a 1 with hA
  set m₁ := ‖a 0‖ ^ 2 * ‖a 1‖ ^ 2 - ⟪a 0, a 1⟫ ^ 2 with hm₁
  set m₂ := ‖a 2‖ ^ 2 * ‖a 3‖ ^ 2 - ⟪a 2, a 3⟫ ^ 2 with hm₂
  have ha1 : a 1 = A - a 0 := by rw [hA]; abel
  have ha3 : a 3 = -A - a 2 := by
    refine eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left ?_)
    rw [← hsum]
    abel
  have e1 : m₁ = ‖a 0‖ ^ 2 * ‖A‖ ^ 2 - ⟪a 0, A⟫ ^ 2 := by
    rw [hm₁, ha1, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm (a 0) A]
    ring
  have e2 : m₂ = ‖a 2‖ ^ 2 * ‖A‖ ^ 2 - ⟪a 2, A⟫ ^ 2 := by
    rw [hm₂, ha3, norm_sub_sq_real, inner_sub_right, inner_neg_left, inner_neg_right, norm_neg,
      real_inner_self_eq_norm_sq, real_inner_comm (a 2) A]
    ring
  have hA0 : A ≠ 0 := by
    intro h
    rw [e1, h, norm_zero, inner_zero_right] at h₁
    norm_num at h₁
  have hL : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  -- the component of the first vector orthogonal to the resultant
  let y : Point := ‖A‖ ^ 2 • a 0 - ⟪a 0, A⟫ • A
  have hAy : ⟪A, y⟫ = 0 := by
    simp only [y]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (a 0) A]
    ring
  have hy : y ≠ 0 := by
    intro h
    have h1 : ⟪a 0, y⟫ = m₁ := by
      simp only [y]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, e1]
      ring
    rw [h, inner_zero_right] at h1
    exact h₁.ne h1
  obtain ⟨b, hb0, hb1⟩ := exists_adapted_basis (by simp) hA0 hy hAy
  have hbA (i : Fin 3) (hi : i ≠ 0) : ⟪b i, A⟫ = 0 := by
    have h1 : A = ‖A‖ • b 0 := by rw [hb0, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    rw [h1, real_inner_smul_right, b.orthonormal.2 hi, mul_zero]
  have hb20 : ⟪b 2, a 0⟫ = 0 := by
    have h1 : ⟪b 2, y⟫ = 0 := by
      have h2 : y = ‖y‖ • b 1 := by
        rw [hb1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
      rw [h2, real_inner_smul_right, b.orthonormal.2 (by decide), mul_zero]
    simp only [y] at h1
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hbA 2 (by decide),
      mul_zero, sub_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by positivity)
  have hb0' (v : Point) : ‖A‖ * ⟪b 0, v⟫ = ⟪A, v⟫ := by
    rw [hb0, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  -- the transverse components
  have c1 : (‖A‖ * ⟪b 1, a 0⟫) ^ 2 = m₁ := by
    have h1 := norm_sq_basis b (a 0)
    have h2 := hb0' (a 0)
    rw [hb20] at h1
    rw [e1, h1, real_inner_comm A (a 0), ← h2]
    ring
  have c2 : (‖A‖ * ⟪b 1, a 2⟫) ^ 2 + (‖A‖ * ⟪b 2, a 2⟫) ^ 2 = m₂ := by
    have h1 := norm_sq_basis b (a 2)
    have h2 := hb0' (a 2)
    rw [e2, h1, real_inner_comm A (a 2), ← h2]
    ring
  have c3 : skewCosSq (a 0) (a 1) (a 2) (a 3) * m₂ = (‖A‖ * ⟪b 1, a 2⟫) ^ 2 := by
    have h1 : ⟪a 0, a 2⟫ * ⟪a 1, a 3⟫ - ⟪a 0, a 3⟫ * ⟪a 1, a 2⟫ =
        -((‖A‖ * ⟪b 1, a 0⟫) * (‖A‖ * ⟪b 1, a 2⟫)) := by
      have h2 := inner_basis b (a 0) (a 2)
      rw [hb20] at h2
      have h3 := hb0' (a 0)
      have h4 := hb0' (a 2)
      rw [ha1, ha3]
      simp only [inner_sub_left, inner_sub_right, inner_neg_right]
      rw [real_inner_self_eq_norm_sq, real_inner_comm A (a 0), ← h3, ← h4, h2]
      ring
    rw [skewCosSq, h1, ← hm₁, ← hm₂, neg_sq, mul_pow, c1]
    field_simp
  set q := skewCosSq (a 0) (a 1) (a 2) (a 3) with hq
  have hq0 : 0 ≤ q := skewCosSq_nonneg _ _ _ _
  have hq1 : q ≤ 1 := skewCosSq_le_one _ _ _ _
  have hcos : Real.cos (Real.arccos √q) = √q :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg q]) (Real.sqrt_le_one.mpr hq1)
  have hsin : Real.sin (Real.arccos √q) = √(1 - q) := by
    rw [Real.sin_arccos, Real.sq_sqrt hq0]
  obtain ⟨s, hs, hs'⟩ := exists_sign (b 1) (a 2)
  obtain ⟨t, ht, ht'⟩ := exists_sign (b 2) (a 2)
  rw [real_inner_smul_left] at hs' ht'
  let e : Fin 2 → Point := ![s • b 1, t • b 2]
  have b1 : ⟪b 1, b 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1]; norm_num
  have b2 : ⟪b 2, b 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1]; norm_num
  have b12 : ⟪b 1, b 2⟫ = 0 := b.orthonormal.2 (by decide)
  have b21 : ⟪b 2, b 1⟫ = 0 := b.orthonormal.2 (by decide)
  refine ⟨e, ⟨?_, fun c => ?_, fun v => ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change ⟪s • b 1, s • b 1⟫ = 1
      rw [real_inner_smul_left, real_inner_smul_right, b1]
      linarith
    · change ⟪s • b 1, t • b 2⟫ = 0
      rw [real_inner_smul_left, real_inner_smul_right, b12, mul_zero, mul_zero]
    · change ⟪t • b 2, s • b 1⟫ = 0
      rw [real_inner_smul_left, real_inner_smul_right, b21, mul_zero, mul_zero]
    · change ⟪t • b 2, t • b 2⟫ = 1
      rw [real_inner_smul_left, real_inner_smul_right, b2]
      linarith
  · fin_cases c
    · change ⟪s • b 1, A⟫ = 0
      rw [real_inner_smul_left, hbA 1 (by decide), mul_zero]
    · change ⟪t • b 2, A⟫ = 0
      rw [real_inner_smul_left, hbA 2 (by decide), mul_zero]
  · rw [norm_sq_basis b v, ← hb0, Fin.sum_univ_two]
    change _ = _ + (⟪s • b 1, v⟫ ^ 2 + ⟪t • b 2, v⟫ ^ 2)
    rw [real_inner_smul_left, real_inner_smul_left, mul_pow, mul_pow, hs, ht, one_mul, one_mul]
  · change ⟪t • b 2, a 0⟫ = 0
    rw [real_inner_smul_left, hb20, mul_zero]
  · change (‖A‖ * ⟪s • b 1, a 0⟫) ^ 2 = m₁
    rw [real_inner_smul_left, ← c1]
    linear_combination (‖A‖ * ⟪b 1, a 0⟫) ^ 2 * hs
  · change ‖A‖ * ⟪s • b 1, a 2⟫ = √m₂ * _
    rw [real_inner_smul_left, hcos, ← Real.sqrt_mul h₂.le, mul_comm m₂, c3]
    refine (Real.sqrt_eq_iff_mul_self_eq (sq_nonneg _) (mul_nonneg hL.le hs')).mpr ?_ |>.symm
    linear_combination (-(‖A‖ * ⟪b 1, a 2⟫) ^ 2) * hs
  · change ‖A‖ * ⟪t • b 2, a 2⟫ = √m₂ * _
    have c4 : m₂ * (1 - q) = (‖A‖ * ⟪b 2, a 2⟫) ^ 2 := by linear_combination -c2 - c3
    rw [real_inner_smul_left, hsin, ← Real.sqrt_mul h₂.le, c4]
    refine (Real.sqrt_eq_iff_mul_self_eq (sq_nonneg _) (mul_nonneg hL.le ht')).mpr ?_ |>.symm
    linear_combination (-(‖A‖ * ⟪b 2, a 2⟫) ^ 2) * ht

end HearingTetrahedra.LowContactFormula
