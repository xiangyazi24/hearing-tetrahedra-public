import HearingTetrahedra.LowContactFormula.SingletonFrame

/-!
# The numerator along a wall of a singleton

At the wall of the first label the other two labels form a pair with a shifted displacement.  The
argument of the density of the pair is an affine function of the place along the wall.  Its two
coefficients have the squares prescribed by the wall key.
-/

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open TetraGram CumulativeOrders ContactTypes LowContact LowContactGerm

variable {A B C D : Point}

/-- The last of four vectors with sum zero. -/
private theorem eq_last' (h : A + B + C + D = 0) : D = -(A + B + C) :=
  eq_neg_of_add_eq_zero_right h

/-- The offset of the pair at the wall. -/
theorem offset_identity (h : A + B + C + D = 0) :
    ⟪B, C⟫ * gramMinor A B - (‖B‖ ^ 2 + ⟪A, B⟫) * (‖A‖ ^ 2 * ⟪B, C⟫ - ⟪A, B⟫ * ⟪A, C⟫) =
      -(⟪A, B⟫ * crossMinor A B C D) := by
  rw [crossMinor, gramMinor, eq_last' h]
  simp only [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm A B]
  ring

/-- The two forms of the Gram determinant. -/
theorem slope_identity (h : A + B + C + D = 0) :
    ‖A + B‖ ^ 2 * (gramMinor A B * gramMinor A C -
        (‖A‖ ^ 2 * ⟪B, C⟫ - ⟪A, B⟫ * ⟪A, C⟫) ^ 2) =
      ‖A‖ ^ 2 * (gramMinor A B * gramMinor C D - crossMinor A B C D ^ 2) := by
  rw [crossMinor, gramMinor, gramMinor, gramMinor, eq_last' h]
  simp only [norm_neg, inner_neg_right, inner_add_right, inner_add_left, norm_add_sq_real,
    real_inner_self_eq_norm_sq, real_inner_comm A B, real_inner_comm A C, real_inner_comm B C]
  ring

/-- The offset and the slope of the wall key, for four vectors. -/
def keyOffset (A B C D : Point) : ℝ := axialSlope A B ^ 2 * skewCosSq A B C D

/-- The squared slope of the wall key, for four vectors. -/
def keySlope (A B C D : Point) : ℝ :=
  (1 - skewCosSq A B C D) * (1 + axialSlope A B ^ 2) / (1 + singletonWall A B ^ 2)

/-- The square of the cosine of the skew angle in terms of the minors. -/
private theorem skew_eq (A B C D : Point) :
    skewCosSq A B C D = crossMinor A B C D ^ 2 / (gramMinor A B * gramMinor C D) := rfl

/-- **The square of the offset.** -/
theorem keyOffset_eq (h : A + B + C + D = 0) (m₁ : 0 < gramMinor A B) (m₂ : 0 < gramMinor C D) :
    ((singletonWall A B * ((‖A‖ ^ 2 * ⟪B, C⟫ - ⟪A, B⟫ * ⟪A, C⟫) / √(gramMinor A B)) + ⟪B, C⟫) /
      √(gramMinor C D)) ^ 2 = keyOffset A B C D := by
  have s₁ := Real.sqrt_pos.mpr m₁
  have q₁ := Real.sq_sqrt m₁.le
  have q₂ := Real.sq_sqrt m₂.le
  have h1 : singletonWall A B * ((‖A‖ ^ 2 * ⟪B, C⟫ - ⟪A, B⟫ * ⟪A, C⟫) / √(gramMinor A B)) +
      ⟪B, C⟫ = -(⟪A, B⟫ * crossMinor A B C D) / gramMinor A B := by
    rw [← offset_identity h]
    change -(‖B‖ ^ 2 + ⟪A, B⟫) / √(gramMinor A B) * _ + _ = _
    rw [div_mul_div_comm, ← pow_two, q₁]
    field_simp
    ring
  have h2 : axialSlope A B ^ 2 = ⟪A, B⟫ ^ 2 / gramMinor A B := by
    change (-⟪A, B⟫ / √(gramMinor A B)) ^ 2 = _
    rw [div_pow, q₁, neg_sq]
  rw [h1, keyOffset, h2, skew_eq, div_pow, div_pow, q₂]
  field_simp

/-- **The square of the slope.** -/
theorem keySlope_eq (h : A + B + C + D = 0) (m₁ : 0 < gramMinor A B) (m₂ : 0 < gramMinor C D)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hc : ‖A‖ ^ 2 * ⟪B, C⟫ - ⟪A, B⟫ * ⟪A, C⟫ = √(gramMinor A B) * √(gramMinor A C) * c)
    (m₃ : 0 < gramMinor A C) :
    (√(gramMinor A C) * s / √(gramMinor C D)) ^ 2 = keySlope A B C D := by
  have hdef : gramMinor A B = ‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2 := rfl
  have q₁ := Real.sq_sqrt m₁.le
  have q₂ := Real.sq_sqrt m₂.le
  have q₃ := Real.sq_sqrt m₃.le
  have hB : 0 < ‖B‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    have h1 : B = 0 := norm_eq_zero.mp h0.symm
    rw [hdef, h1, norm_zero, inner_zero_right] at m₁
    norm_num at m₁
  have hS : 0 < ‖A + B‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    have h1 : B = -A := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact norm_eq_zero.mp h0.symm
    rw [hdef, h1, norm_neg, inner_neg_right, real_inner_self_eq_norm_sq] at m₁
    ring_nf at m₁
    exact lt_irrefl _ m₁
  have h1 : gramMinor A B * (gramMinor A C * s ^ 2) = gramMinor A B * gramMinor A C -
      (‖A‖ ^ 2 * ⟪B, C⟫ - ⟪A, B⟫ * ⟪A, C⟫) ^ 2 := by
    rw [hc, mul_pow, mul_pow, q₁, q₃]
    linear_combination (gramMinor A B * gramMinor A C) * hcs
  have h2 := slope_identity h
  rw [← h1] at h2
  have h3 : 1 + axialSlope A B ^ 2 = ‖A‖ ^ 2 * ‖B‖ ^ 2 / gramMinor A B := by
    change 1 + (-⟪A, B⟫ / √(gramMinor A B)) ^ 2 = _
    rw [div_pow, q₁, neg_sq, eq_div_iff m₁.ne', add_mul, div_mul_cancel₀ _ m₁.ne', hdef]
    ring
  have h4 : 1 + singletonWall A B ^ 2 = ‖B‖ ^ 2 * ‖A + B‖ ^ 2 / gramMinor A B := by
    change 1 + (-(‖B‖ ^ 2 + ⟪A, B⟫) / √(gramMinor A B)) ^ 2 = _
    rw [div_pow, q₁, neg_sq, eq_div_iff m₁.ne', add_mul, div_mul_cancel₀ _ m₁.ne', hdef,
      norm_add_sq_real]
    ring
  rw [keySlope, h3, h4, skew_eq, div_pow, mul_pow, q₂, q₃]
  have h5 : (1 - crossMinor A B C D ^ 2 / (gramMinor A B * gramMinor C D)) *
      (‖A‖ ^ 2 * ‖B‖ ^ 2 / gramMinor A B) / (‖B‖ ^ 2 * ‖A + B‖ ^ 2 / gramMinor A B) =
        ‖A‖ ^ 2 * (gramMinor A B * gramMinor C D - crossMinor A B C D ^ 2) /
          (‖A + B‖ ^ 2 * (gramMinor A B * gramMinor C D)) := by
    field_simp
  rw [h5, ← h2]
  field_simp

/-- An affine function with prescribed squares, up to one sign. -/
theorem exists_orientation (y₀ y₁ : ℝ) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t,
    y₀ + y₁ * t = √(y₀ ^ 2) + ε * √(y₁ ^ 2) * t ∨
      y₀ + y₁ * t = -(√(y₀ ^ 2) + ε * √(y₁ ^ 2) * t) := by
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  rcases abs_cases y₀ with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases abs_cases y₁ with ⟨h', -⟩ | ⟨h', -⟩ <;>
    rw [h, h']
  · exact ⟨1, Or.inl rfl, fun t => Or.inl (by ring)⟩
  · exact ⟨-1, Or.inr rfl, fun t => Or.inl (by ring)⟩
  · exact ⟨-1, Or.inr rfl, fun t => Or.inr (by ring)⟩
  · exact ⟨1, Or.inl rfl, fun t => Or.inr (by ring)⟩

variable {a : Fin 4 → Point} {e : Fin 2 → Point} {α : Fin 3 → ℝ}

/-- **The density of the pair along the wall.** -/
theorem exists_wall_numerator (F : TripleFrame a e α) (hA : a 0 ≠ 0) (ha : ∑ i, a i = 0)
    (hm : ∀ i, 0 < gramMinor (a 0) (triple a i)) (m₂ : 0 < gramMinor (a 2) (a 3)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ z : ℝ × ℝ,
      z.1 * Real.cos (α 0) + z.2 * Real.sin (α 0) = tripleWall a 0 →
        pairLimit (a 2) (a 3) (frameShift e (unitShift a z) + (1 / 2 : ℝ) • a 1) =
          2 * √(gramMinor (a 2) (a 3)) * pairDensity (a 2) (a 3)
            (√(keyOffset (a 0) (a 1) (a 2) (a 3)) + ε * √(keySlope (a 0) (a 1) (a 2) (a 3)) *
              (z.2 * Real.cos (α 0) - z.1 * Real.sin (α 0))) := by
  have ha' : a 0 + a 1 + a 2 + a 3 = 0 := by rw [← ha, Fin.sum_univ_four]
  have s₁ := Real.sqrt_pos.mpr (hm 0)
  have hc : ‖a 0‖ ^ 2 * ⟪a 1, a 2⟫ - ⟪a 0, a 1⟫ * ⟪a 0, a 2⟫ =
      √(gramMinor (a 0) (a 1)) * √(gramMinor (a 0) (a 2)) * Real.cos (α 1 - α 0) :=
    F.inner_labels hA 0 1
  have k₀ := keyOffset_eq ha' (hm 0) m₂
  have k₁ := keySlope_eq ha' (hm 0) m₂ (Real.cos_sq_add_sin_sq (α 1 - α 0)) hc (hm 1)
  set y₀ := (singletonWall (a 0) (a 1) * ((‖a 0‖ ^ 2 * ⟪a 1, a 2⟫ - ⟪a 0, a 1⟫ * ⟪a 0, a 2⟫) /
    √(gramMinor (a 0) (a 1))) + ⟪a 1, a 2⟫) / √(gramMinor (a 2) (a 3)) with hy₀
  set y₁ := √(gramMinor (a 0) (a 2)) * Real.sin (α 1 - α 0) / √(gramMinor (a 2) (a 3)) with hy₁
  obtain ⟨ε, hε, h⟩ := exists_orientation y₀ y₁
  rw [k₀, k₁] at h
  refine ⟨ε, hε, fun z hz => ?_⟩
  set t := z.2 * Real.cos (α 0) - z.1 * Real.sin (α 0) with ht
  have h1 : 2 * ⟪frameShift e (unitShift a z) + (1 / 2 : ℝ) • a 1, a 2⟫ /
      √(gramMinor (a 2) (a 3)) = y₀ + y₁ * t := by
    have h2 : 2 * ⟪frameShift e (unitShift a z), a 2⟫ = √(gramMinor (a 0) (a 2)) *
        (z.1 * Real.cos (α 1) + z.2 * Real.sin (α 1)) := F.inner_shift z 1
    have h3 : z.1 * Real.cos (α 1) + z.2 * Real.sin (α 1) =
        tripleWall a 0 * Real.cos (α 1 - α 0) + t * Real.sin (α 1 - α 0) := by
      have h4 : α 1 = α 1 - α 0 + α 0 := by ring
      conv_lhs => rw [h4, Real.cos_add, Real.sin_add]
      rw [← hz, ht]
      ring
    have h5 : singletonWall (a 0) (a 1) = tripleWall a 0 := rfl
    have h6 : (‖a 0‖ ^ 2 * ⟪a 1, a 2⟫ - ⟪a 0, a 1⟫ * ⟪a 0, a 2⟫) / √(gramMinor (a 0) (a 1)) =
        √(gramMinor (a 0) (a 2)) * Real.cos (α 1 - α 0) := by
      have s₁' : √(gramMinor (a 0) (a 1)) ≠ 0 := s₁.ne'
      rw [hc]
      field_simp
    rw [hy₀, hy₁, h5, h6, inner_add_left, mul_add, h2, h3, real_inner_smul_left]
    ring
  rw [pairLimit, h1]
  rcases h t with h2 | h2 <;> rw [h2]
  rw [pairDensity_neg]

end HearingTetrahedra.LowContactFormula
