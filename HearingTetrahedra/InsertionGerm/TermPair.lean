import HearingTetrahedra.InsertionGerm.GaussianTowers
import HearingTetrahedra.InsertionGerm.VarianceFactor

/-!
# The Gaussian side and the exponential side

A Gaussian summand in the mesh corresponds to an exponential summand in the drift.  The even powers
of the displacement give the coefficients of odd index of both sides, for one summand as well as for
the sum over a half-line, and with a correction of the variance.
-/

noncomputable section

open Finset
open scoped Nat

namespace HearingTetrahedra.InsertionGerm

/-- Taylor's formula for the exponential of a nonpositive number. -/
theorem abs_exp_neg_sub_le (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - ∑ j ∈ range M, (-x) ^ j / j !| ≤ x ^ M := by
  induction M generalizing x with
  | zero => simpa using hx
  | succ M ih =>
    have hd (y : ℝ) : HasDerivAt (fun y => ∑ j ∈ range (M + 1), (-y) ^ j / (j ! : ℝ))
        (-∑ j ∈ range M, (-y) ^ j / j !) y := by
      have h1 : HasDerivAt (fun y => ∑ j ∈ range (M + 1), (-y) ^ j / (j ! : ℝ))
          (∑ j ∈ range (M + 1), j * (-y) ^ (j - 1) * -1 / (j ! : ℝ)) y :=
        HasDerivAt.fun_sum fun j _ => ((hasDerivAt_neg y).pow j).div_const _
      refine h1.congr_deriv ?_
      rw [Finset.sum_range_succ', ← Finset.sum_neg_distrib]
      simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.factorial_succ]
      have h2 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.succ_ne_zero
      have h3 : ((j ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      push_cast at h2 ⊢
      field_simp
    have h2 := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => Real.exp (-y) - ∑ j ∈ range (M + 1), (-y) ^ j / (j ! : ℝ))
      (f' := fun y => Real.exp (-y) * -1 - -∑ j ∈ range M, (-y) ^ j / (j ! : ℝ)) (C := x ^ M)
      (fun y _ => ((hasDerivAt_neg y).exp.sub (hd y)).hasDerivWithinAt)
      (fun y hy => ?_) (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx)
    · have h3 : Real.exp (-0) - ∑ j ∈ range (M + 1), (-(0 : ℝ)) ^ j / (j ! : ℝ) = 0 := by
        rw [Finset.sum_range_succ']
        simp
      rw [h3, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx] at h2
      exact h2.trans (le_of_eq (pow_succ x M).symm)
    · rw [Real.norm_eq_abs, show Real.exp (-y) * -1 - -∑ j ∈ range M, (-y) ^ j / (j ! : ℝ) =
        -(Real.exp (-y) - ∑ j ∈ range M, (-y) ^ j / (j ! : ℝ)) by ring, abs_neg]
      exact (ih hy.1).trans (pow_le_pow_left₀ hy.1 hy.2 M)

/-- The mesh divided by the standard deviation. -/
def scaledMesh (P t : ℝ) : ℝ := t * (√(1 - P * t ^ 2))⁻¹

/-- Odd powers of the scaled mesh. -/
theorem scaledMesh_pow (P t : ℝ) (j : ℕ) :
    scaledMesh P t ^ (2 * j + 1) = t ^ (2 * j + 1) * sigmaPow j (P * t ^ 2) := by
  rw [scaledMesh, mul_pow, sigmaPow]

/-- The scaled mesh is at most twice the mesh. -/
theorem scaledMesh_le {P t : ℝ} (ht : 0 ≤ t) (h : P * t ^ 2 ≤ 1 / 2) :
    0 ≤ scaledMesh P t ∧ scaledMesh P t ≤ 2 * t := by
  have h1 := sigmaPow_le 0 h
  have h2 : 0 ≤ (√(1 - P * t ^ 2))⁻¹ := by positivity
  simp only [sigmaPow, mul_zero, zero_add, pow_one] at h1
  rw [abs_of_nonneg h2] at h1
  exact ⟨mul_nonneg ht h2, by rw [scaledMesh, mul_comm 2]; exact mul_le_mul_of_nonneg_left h1 ht⟩

/-- **Change of the variance.**  A combination of odd powers of the scaled mesh is a combination of
odd powers of the mesh. -/
theorem exists_reexpansion (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P t Z : ℝ) (z : ℕ → ℝ), 0 ≤ P →
    t ∈ Set.Icc (0 : ℝ) 1 → P * t ^ 2 ≤ 1 / 2 → 0 ≤ Z → (∀ j ∈ range M, |z j| ≤ Z) →
      |∑ j ∈ range M, (-1) ^ j / j ! * z j * scaledMesh P t ^ (2 * j + 1) -
        ∑ n ∈ range M, heatFactor n * evenCoeff P z n * t ^ (2 * n + 1)| ≤
          C * Z * (1 + P) ^ M * t ^ (2 * M + 1) := by
  choose C hC h1 using fun j => exists_sigmaPow_expansion (M - j) j
  refine ⟨∑ j ∈ range M, C j, Finset.sum_nonneg fun j _ => hC j,
    fun P t Z z hP ht hPt hZ hz => ?_⟩
  have h2 : ∑ n ∈ range M, heatFactor n * evenCoeff P z n * t ^ (2 * n + 1) =
      ∑ j ∈ range M, (-1) ^ j / j ! * z j * (t ^ (2 * j + 1) *
        sigmaPoly j (M - j) (P * t ^ 2)) := by
    have h3 := Finset.sum_range_diag_flip M fun j i =>
      (-1) ^ j / j ! * z j * (sigmaCoeff j i * P ^ i) * t ^ (2 * (j + i) + 1)
    calc _ = ∑ n ∈ range M, ∑ j ∈ range (n + 1), (-1) ^ j / j ! * z j *
          (sigmaCoeff j (n - j) * P ^ (n - j)) * t ^ (2 * (j + (n - j)) + 1) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [heatFactor_mul_evenCoeff, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hj))]
      _ = _ := h3
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sigmaPoly, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, ← pow_mul]
          ring
  rw [h2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjM := mem_range.mp hj
  have hx0 : 0 ≤ P * t ^ 2 := by positivity
  have h4 := h1 j (P * t ^ 2) ⟨hx0, hPt⟩
  have h5 : |(-1 : ℝ) ^ j / j !| ≤ 1 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
    exact div_le_one_of_le₀ (by exact_mod_cast j.factorial_pos) (by positivity)
  rw [scaledMesh_pow, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg ht.1 _)]
  have h6 : (P * t ^ 2) ^ (M - j) * t ^ (2 * j + 1) ≤ (1 + P) ^ M * t ^ (2 * M + 1) := by
    have h7 : t ^ (2 * M + 1) = (t ^ 2) ^ (M - j) * t ^ (2 * j + 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [h7, mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (pow_nonneg ht.1 _)
    exact (pow_le_pow_left₀ hP (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (Nat.sub_le M j))
  calc |(-1 : ℝ) ^ j / j !| * |z j| * (t ^ (2 * j + 1) * _) ≤
        1 * Z * (t ^ (2 * j + 1) * (C j * (P * t ^ 2) ^ (M - j))) := by
        refine mul_le_mul (mul_le_mul h5 (hz j hj) (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left h4 (pow_nonneg ht.1 _))
          (mul_nonneg (pow_nonneg ht.1 _) (abs_nonneg _)) (by positivity)
    _ = C j * Z * ((P * t ^ 2) ^ (M - j) * t ^ (2 * j + 1)) := by ring
    _ ≤ C j * Z * ((1 + P) ^ M * t ^ (2 * M + 1)) :=
        mul_le_mul_of_nonneg_left h6 (mul_nonneg (hC j) hZ)
    _ = _ := by ring

/-- The coefficients of the product with the exponential of a square. -/
def quadCoeff (M : ℕ) (P : ℝ) (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ (range (M + 1) ×ˢ range (2 * M + 1)) with 2 * p.1 + p.2 = k, (-P) ^ p.1 / p.1 ! * h p.2

/-- The coefficients of odd index. -/
theorem quadCoeff_odd {M n : ℕ} (hn : n < M) (P : ℝ) {h z : ℕ → ℝ}
    (hh : ∀ j ∈ range M, h (2 * j + 1) = 4 ^ j / (2 * j)! * z j) :
    quadCoeff M P h (2 * n + 1) = evenCoeff P z n := by
  rw [quadCoeff, evenCoeff]
  symm
  refine Finset.sum_nbij' (fun j => (n - j, 2 * j + 1)) (fun p => p.2 / 2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_range.mp hj
    simp only [mem_filter, mem_product, mem_range]
    omega
  · intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp ⊢
    omega
  · intro j _
    omega
  · intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp
    ext <;> dsimp only <;> omega
  · intro j hj
    have := mem_range.mp hj
    rw [hh j (mem_range.mpr (by omega))]
    ring

/-- Bounds for the coefficients of the product. -/
theorem abs_quadCoeff_le (M : ℕ) {P E : ℝ} (hP : 0 ≤ P) {h : ℕ → ℝ}
    (hh : ∀ b ∈ range (2 * M + 1), |h b| ≤ E) (k : ℕ) :
    |quadCoeff M P h k| ≤ (M + 1) * (2 * M + 1) * ((1 + P) ^ M * E) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 (p : ℕ × ℕ) (hp : p ∈ range (M + 1) ×ˢ range (2 * M + 1)) :
      |(-P) ^ p.1 / p.1 ! * h p.2| ≤ (1 + P) ^ M * E := by
    have h2 := mem_product.mp hp
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg hP, Nat.abs_cast]
    refine mul_le_mul ?_ (hh _ h2.2) (abs_nonneg _) (by positivity)
    refine (div_le_self (by positivity) (by exact_mod_cast p.1.factorial_pos)).trans ?_
    exact (pow_le_pow_left₀ hP (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (mem_range.mp h2.1)))
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => abs_nonneg _).trans ((Finset.sum_le_sum h1).trans_eq ?_)
  rw [Finset.sum_const, card_product, card_range, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **Product with the exponential of a square.** -/
theorem abs_exp_mul_sub_le (M : ℕ) {P E l f : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hl : 0 ≤ l)
    (hPl : (1 + P) * l ≤ 1) {h : ℕ → ℝ} (hh : ∀ b ∈ range (2 * M + 1), |h b| ≤ E)
    (hf : |f - ∑ b ∈ range (2 * M + 1), h b * l ^ b| ≤ E * l ^ (2 * M + 1)) :
    |Real.exp (-(P * l ^ 2)) * f - ∑ k ∈ range (2 * M + 1), quadCoeff M P h k * l ^ k| ≤
      ((M + 1) * (2 * M + 1) + 2 * M + 2) * ((1 + P) ^ (M + 1) * E) * l ^ (2 * M + 1) := by
  have hl1 : l ≤ 1 := by nlinarith
  set A := ∑ a ∈ range (M + 1), (-(P * l ^ 2)) ^ a / a ! with hA
  set F := ∑ b ∈ range (2 * M + 1), h b * l ^ b with hF
  have h1 := abs_exp_neg_sub_le (M + 1) (x := P * l ^ 2) (by positivity)
  have hFb : |F| ≤ (2 * M + 1) * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b hb => ?_).trans_eq
      (by rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; rfl))
    rw [abs_mul, abs_of_nonneg (pow_nonneg hl _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hl hl1)).trans (hh b hb)
  have hAF : A * F = ∑ p ∈ range (M + 1) ×ˢ range (2 * M + 1),
      (-P) ^ p.1 / p.1 ! * h p.2 * l ^ (2 * p.1 + p.2) := by
    rw [hA, hF, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show -(P * l ^ 2) = -P * l ^ 2 by ring, mul_pow, ← pow_mul, pow_add]
    ring
  have hq : ∑ k ∈ range (2 * M + 1), quadCoeff M P h k * l ^ k =
      ∑ p ∈ (range (M + 1) ×ˢ range (2 * M + 1)) with 2 * p.1 + p.2 ∈ range (2 * M + 1),
        (-P) ^ p.1 / p.1 ! * h p.2 * l ^ (2 * p.1 + p.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := range (2 * M + 1))
      (g := fun p : ℕ × ℕ => 2 * p.1 + p.2) fun p hp => (mem_filter.mp hp).2]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [quadCoeff, Finset.sum_mul, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · refine Finset.filter_congr fun p _ => ⟨fun h => ⟨h ▸ hk, h⟩, fun h => h.2⟩
    · rw [(mem_filter.mp hp).2.2]
  have hrest : |A * F - ∑ k ∈ range (2 * M + 1), quadCoeff M P h k * l ^ k| ≤
      (M + 1) * (2 * M + 1) * ((1 + P) ^ (M + 1) * E) * l ^ (2 * M + 1) := by
    rw [hAF, hq, ← Finset.sum_filter_add_sum_filter_not (range (M + 1) ×ˢ range (2 * M + 1))
      (fun p => 2 * p.1 + p.2 ∈ range (2 * M + 1)), add_sub_cancel_left]
    have h2 (p : ℕ × ℕ) (hp : p ∈ (range (M + 1) ×ˢ range (2 * M + 1)).filter
        fun p => ¬ (2 * p.1 + p.2 ∈ range (2 * M + 1))) :
        |(-P) ^ p.1 / p.1 ! * h p.2 * l ^ (2 * p.1 + p.2)| ≤
          (1 + P) ^ (M + 1) * E * l ^ (2 * M + 1) := by
      have h3 := mem_filter.mp hp
      have h4 := mem_product.mp h3.1
      have h5 : 2 * M + 1 ≤ 2 * p.1 + p.2 := not_lt.mp fun h => h3.2 (mem_range.mpr h)
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg hP, Nat.abs_cast,
        abs_of_nonneg (pow_nonneg hl _)]
      refine mul_le_mul (mul_le_mul ?_ (hh _ h4.2) (abs_nonneg _) (by positivity))
        (pow_le_pow_of_le_one hl hl1 h5) (pow_nonneg hl _) (by positivity)
      refine (div_le_self (by positivity) (by exact_mod_cast p.1.factorial_pos)).trans ?_
      exact (pow_le_pow_left₀ hP (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (mem_range.mp h4.1).le)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc ((M + 1 : ℝ) * (2 * M + 1))]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h6 := Finset.card_filter_le (range (M + 1) ×ˢ range (2 * M + 1))
      fun p => ¬ (2 * p.1 + p.2 ∈ range (2 * M + 1))
    rw [card_product, card_range, card_range] at h6
    exact_mod_cast h6
  have h7 : |Real.exp (-(P * l ^ 2)) - A| ≤ (1 + P) ^ (M + 1) * l ^ (2 * M + 1) := by
    refine h1.trans ?_
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ hP (by linarith) _)
      (pow_le_pow_of_le_one hl hl1 (by omega)) (by positivity) (by positivity)
  have h8 : |Real.exp (-(P * l ^ 2))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h9 : 1 ≤ (1 + P) ^ (M + 1) := one_le_pow₀ (by linarith)
  have h10 : Real.exp (-(P * l ^ 2)) * f - ∑ k ∈ range (2 * M + 1), quadCoeff M P h k * l ^ k =
      Real.exp (-(P * l ^ 2)) * (f - F) + (Real.exp (-(P * l ^ 2)) - A) * F +
        (A * F - ∑ k ∈ range (2 * M + 1), quadCoeff M P h k * l ^ k) := by ring
  rw [h10]
  have hlp := pow_nonneg hl (2 * M + 1)
  calc _ ≤ 1 * (E * l ^ (2 * M + 1)) + (1 + P) ^ (M + 1) * l ^ (2 * M + 1) * ((2 * M + 1) * E) +
        (M + 1) * (2 * M + 1) * ((1 + P) ^ (M + 1) * E) * l ^ (2 * M + 1) := by
        refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) hrest)
        · rw [abs_mul]
          exact mul_le_mul h8 hf (abs_nonneg _) zero_le_one
        · rw [abs_mul]
          exact mul_le_mul h7 hFb (abs_nonneg _) (by positivity)
    _ ≤ (1 + P) ^ (M + 1) * (E * l ^ (2 * M + 1)) +
        (1 + P) ^ (M + 1) * l ^ (2 * M + 1) * ((2 * M + 1) * E) +
        (M + 1) * (2 * M + 1) * ((1 + P) ^ (M + 1) * E) * l ^ (2 * M + 1) := by
        gcongr
    _ = _ := by ring

end HearingTetrahedra.InsertionGerm
