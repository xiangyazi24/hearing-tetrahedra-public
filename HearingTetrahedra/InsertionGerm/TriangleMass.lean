import HearingTetrahedra.InsertionGerm.ExchangedOrders

/-!
# The Gaussian mass of the plane of the full gaps

The Gaussian integral over a plane with two directions is the circle constant divided by the area
of the parallelogram of the directions.  For the directions from one vertex of a triangle this area
does not depend on the vertex.
-/

noncomputable section

open Finset MeasureTheory Real
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Gram determinant of two vectors. -/
def gram (x y : V) : ℝ := ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2

/-- The Gram determinant is symmetric. -/
theorem gram_comm (x y : V) : gram x y = gram y x := by
  rw [gram, gram, real_inner_comm, mul_comm]

/-- The Gram determinant of scaled vectors. -/
theorem gram_smul (c : ℝ) (x y : V) : gram (c • x) (c • y) = (c ^ 2) ^ 2 * gram x y := by
  rw [gram, gram, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow,
    mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- Vectors with positive Gram determinant are independent. -/
theorem linearIndependent_of_gram {b : Fin 2 → V} (h : 0 < gram (b 0) (b 1)) :
    LinearIndependent ℝ b := by
  have hb : b = ![b 0, b 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hb, LinearIndependent.pair_iff]
  intro s t hst
  have h1 : s * ‖b 0‖ ^ 2 + t * ⟪b 0, b 1⟫ = 0 := by
    have h2 := congrArg (fun z => ⟪b 0, z⟫) hst
    simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      inner_zero_right] using h2
  have h3 : s * ⟪b 0, b 1⟫ + t * ‖b 1‖ ^ 2 = 0 := by
    have h2 := congrArg (fun z => ⟪z, b 1⟫) hst
    simpa only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_zero_left] using h2
  have h4 : s * gram (b 0) (b 1) = 0 := by
    rw [gram]
    linear_combination ‖b 1‖ ^ 2 * h1 - ⟪b 0, b 1⟫ * h3
  have h5 : t * gram (b 0) (b 1) = 0 := by
    rw [gram]
    linear_combination ‖b 0‖ ^ 2 * h3 - ⟪b 0, b 1⟫ * h1
  exact ⟨(mul_eq_zero.mp h4).resolve_right h.ne', (mul_eq_zero.mp h5).resolve_right h.ne'⟩

/-- **The Gaussian mass of a plane.** -/
theorem planeMass_eq {b : Fin 2 → V} (h : 0 < gram (b 0) (b 1)) :
    planeMass b = π / √(gram (b 0) (b 1)) := by
  set A := ‖b 0‖ ^ 2 with hA
  set C := ⟪b 0, b 1⟫ with hC
  set G := gram (b 0) (b 1) with hG
  have hGe : G = A * ‖b 1‖ ^ 2 - C ^ 2 := rfl
  have hA0 : 0 < A := by
    rcases (sq_nonneg ‖b 0‖).eq_or_lt with h1 | h1
    · rw [hGe, hA, ← h1] at h
      nlinarith [sq_nonneg C]
    · exact h1
  have hint := integrable_polyGauss (linearIndependent_of_gram h) 1
  have hf (y : Fin 2 → ℝ) : polyGauss b 1 y =
      Real.exp (-A * (y 0 + y 1 * C / A) ^ 2) * Real.exp (-(G / A) * y 1 ^ 2) := by
    rw [polyGauss, map_one, one_mul, ← Real.exp_add, Fin.sum_univ_two, norm_add_sq_real,
      norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← hA, ← hC, hGe]
    congr 1
    field_simp
    ring
  let f : ℝ × ℝ → ℝ := fun z =>
    Real.exp (-A * (z.1 + z.2 * C / A) ^ 2) * Real.exp (-(G / A) * z.2 ^ 2)
  have hmp := volume_preserving_finTwoArrow ℝ
  have hfe : polyGauss b 1 = f ∘ MeasurableEquiv.finTwoArrow := funext hf
  have hintf : Integrable f (volume.prod volume) := by
    rw [hfe] at hint
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp hint
  have horth : orthant (∅ : Finset (Fin 2)) = Set.univ := by
    ext y
    simp [orthant]
  have h1 : planeMass b = ∫ z : ℝ × ℝ, f z := by
    rw [planeMass, coneIntegral, horth, Measure.restrict_univ, hfe]
    exact hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) f
  have h2 (t : ℝ) : ∫ s : ℝ, f (s, t) = √(π / A) * Real.exp (-(G / A) * t ^ 2) := by
    simp only [f]
    rw [integral_mul_const]
    congr 1
    exact (integral_add_right_eq_self (fun s : ℝ => Real.exp (-A * s ^ 2)) (t * C / A)).trans
      (integral_gaussian A)
  rw [h1, Measure.volume_eq_prod, integral_prod_symm f hintf]
  simp only [h2]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity)]
  have h3 : π / A * (π / (G / A)) = π ^ 2 / G := by
    field_simp
  rw [h3, Real.sqrt_div (sq_nonneg π), Real.sqrt_sq pi_pos.le]

/-- The squared area of a triangle does not depend on the vertex. -/
theorem gram_triangle (x y z : V) : gram (y - x) (z - x) = gram (x - z) (y - z) := by
  have h1 (u w : V) : ‖u - w‖ ^ 2 = ⟪u, u⟫ - 2 * ⟪u, w⟫ + ⟪w, w⟫ := by
    rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [gram, h1, inner_sub_left, inner_sub_right, real_inner_comm x y, real_inner_comm x z,
    real_inner_comm y z]
  ring

/-- Among four different indices, an index different from the last is one of the first three. -/
theorem eq_of_ne_last {i j r l₀ u : Fin (3 + 1)} (h : [i, j, r, l₀].Nodup) (hu : u ≠ l₀) :
    u = i ∨ u = j ∨ u = r := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h
  omega

/-- **The Gaussian mass of the full gaps of an order of four labels** is given by the triangle of
the three points outside the exceptional gap. -/
theorem planeMass_frame {a : Fin 4 → V} {σ : Equiv.Perm (Fin 3)} {k l₀ : Fin (3 + 1)} {d : ℕ}
    (F : NormalFrame a σ k l₀ d) (hk : k ≠ l₀) {i j r : Fin (3 + 1)}
    (h : [i, j, r, l₀].Nodup) {G : ℝ} (hG : 0 < G)
    (hg : gram (orderPoint a σ i - orderPoint a σ r) (orderPoint a σ j - orderPoint a σ r) = G) :
    planeMass F.dir = π / √G := by
  obtain rfl : d = 2 := by have := F.dim; omega
  have h0 := F.gap_ne 0
  have h1 := F.gap_ne 1
  have h2 : (F.gap 0 : Fin (3 + 1)) ≠ F.gap 1 := fun h3 =>
    absurd (F.gap.injective (Subtype.ext h3)) (by decide)
  have hgram : gram (F.dir 0) (F.dir 1) = G := by
    rw [← hg]
    change gram (orderPoint a σ (F.gap 0 : Fin (3 + 1)) - orderPoint a σ k)
      (orderPoint a σ (F.gap 1 : Fin (3 + 1)) - orderPoint a σ k) = _
    generalize (F.gap 0 : Fin (3 + 1)) = u at h0 h2 ⊢
    generalize (F.gap 1 : Fin (3 + 1)) = w at h1 h2 ⊢
    have hcase : (u = i ∧ w = j ∧ k = r) ∨ (u = i ∧ w = r ∧ k = j) ∨ (u = j ∧ w = i ∧ k = r) ∨
        (u = j ∧ w = r ∧ k = i) ∨ (u = r ∧ w = i ∧ k = j) ∨ (u = r ∧ w = j ∧ k = i) := by
      rcases eq_of_ne_last h h0.2 with e1 | e1 | e1 <;>
        rcases eq_of_ne_last h h1.2 with e2 | e2 | e2 <;>
        rcases eq_of_ne_last h hk with e3 | e3 | e3 <;>
        first
          | exact absurd (e1.trans e2.symm) h2
          | exact absurd (e1.trans e3.symm) h0.1
          | exact absurd (e2.trans e3.symm) h1.1
          | simp only [e1, e2, e3, true_and, true_or, or_true]
    rcases hcase with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
      ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> rw [e1, e2, e3]
    · exact (gram_triangle _ _ _).trans (gram_comm _ _)
    · exact gram_comm _ _
    · exact gram_triangle _ _ _
    · exact (gram_triangle _ _ _).trans (gram_triangle _ _ _)
    · exact (gram_comm _ _).trans (gram_triangle _ _ _)
  rw [planeMass_eq (by rw [hgram]; exact hG), hgram]

end HearingTetrahedra.InsertionGerm
