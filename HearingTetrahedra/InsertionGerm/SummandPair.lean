import HearingTetrahedra.InsertionGerm.TermPair

/-!
# Expansions of one summand and of a half-line of summands

For one displacement and for the half-line of displacements the Gaussian side is expanded in the
mesh and the exponential side in the drift.  The coefficients of odd index correspond.
-/

noncomputable section

open Finset
open scoped Nat

namespace HearingTetrahedra.InsertionGerm

/-- The Gaussian summand of a displacement with a corrected variance. -/
def nearGauss (P y t : ℝ) : ℝ := scaledMesh P t * Real.exp (-(scaledMesh P t * y) ^ 2)

/-- The exponential summand of a displacement with a corrected variance. -/
def nearExp (P y l : ℝ) : ℝ := Real.exp (-(P * l ^ 2)) * Real.exp (-(2 * l * y))

/-- The sum of the Gaussian summands over a half-line. -/
def farGauss (ℓ P s t : ℝ) : ℝ := ∑' g : ℕ, nearGauss P (ℓ * (g + s)) t

/-- The sum of the exponential summands over a half-line. -/
def farExp (ℓ P s l : ℝ) : ℝ := ∑' g : ℕ, nearExp P (ℓ * (g + s)) l

/-- The coefficients of the exponential summand times the drift. -/
def nearCoeff (M : ℕ) (P y : ℝ) : ℕ → ℝ :=
  quadCoeff M P fun b => if b = 0 then 0 else (-(2 * y)) ^ (b - 1) / (b - 1)!

/-- The coefficients of the sum of the exponential summands times the drift. -/
def farCoeff (M : ℕ) (ℓ P s : ℝ) : ℕ → ℝ :=
  quadCoeff M P fun b =>
    (2 * ℓ)⁻¹ * (2 * ℓ) ^ b * (-expTower (0 + b) 0 * (bernoulliFun b s / b !))

/-- The odd coefficients of one summand. -/
theorem nearCoeff_odd {M n : ℕ} (hn : n < M) (P y : ℝ) :
    nearCoeff M P y (2 * n + 1) = evenCoeff P (fun j => y ^ (2 * j)) n := by
  refine quadCoeff_odd hn P fun j _ => ?_
  rw [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, neg_pow, mul_pow, pow_mul (-1 : ℝ),
    pow_mul (2 : ℝ)]
  norm_num
  ring

/-- The odd coefficients of the sum over a half-line. -/
theorem farCoeff_odd {M n : ℕ} (hn : n < M) {ℓ : ℝ} (hℓ : 0 < ℓ) (P s : ℝ) :
    farCoeff M ℓ P s (2 * n + 1) = evenCoeff P (fun j => ℓ ^ (2 * j) * zetaMoment j s) n := by
  refine quadCoeff_odd hn P fun j _ => ?_
  rw [expTower_coeff, pow_succ, pow_mul, mul_pow]
  have h1 : ℓ ≠ 0 := hℓ.ne'
  rw [mul_pow, ← pow_mul ℓ]
  norm_num
  field_simp

/-- Bernoulli polynomials grow at most like powers. -/
theorem exists_bernoulliFun_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |bernoulliFun n s| ≤ C * (1 + |s|) ^ n := by
  induction n with
  | zero => exact ⟨1, zero_le_one, fun s => by simp⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨|bernoulliFun (n + 1) 0| + (n + 1) * C, by positivity, fun s => ?_⟩
    have h1 := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := bernoulliFun (n + 1)) (C := (n + 1) * (C * (1 + |s|) ^ n))
      (fun x _ => (hasDerivAt_bernoulliFun (n + 1) x).hasDerivWithinAt)
      (fun x hx => ?_) Set.left_mem_uIcc Set.right_mem_uIcc
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h1
      have h2 : |bernoulliFun (n + 1) s| ≤ |bernoulliFun (n + 1) 0| +
          |bernoulliFun (n + 1) s - bernoulliFun (n + 1) 0| := by
        have := abs_add_le (bernoulliFun (n + 1) 0)
          (bernoulliFun (n + 1) s - bernoulliFun (n + 1) 0)
        rwa [add_sub_cancel] at this
      have h3 : 1 ≤ (1 + |s|) ^ (n + 1) := one_le_pow₀ (by linarith [abs_nonneg s])
      have h4 : (1 + |s|) ^ n * |s| ≤ (1 + |s|) ^ (n + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc _ ≤ |bernoulliFun (n + 1) 0| * 1 + (n + 1) * C * ((1 + |s|) ^ n * |s|) :=
            (h2.trans (add_le_add_right h1 _)).trans (le_of_eq (by ring))
        _ ≤ |bernoulliFun (n + 1) 0| * (1 + |s|) ^ (n + 1) +
            (n + 1) * C * (1 + |s|) ^ (n + 1) := by gcongr
        _ = _ := by ring
    · have hx1 : |x| ≤ |s| := by simpa using Set.abs_sub_left_of_mem_uIcc hx
      rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, Nat.add_sub_cancel]
      push_cast
      refine mul_le_mul_of_nonneg_left ((h x).trans ?_) (by positivity)
      gcongr

/-- **Expansion of one Gaussian summand.** -/
theorem exists_nearGauss_expansion (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ P y t : ℝ, 0 ≤ P →
    t ∈ Set.Icc (0 : ℝ) 1 → P * t ^ 2 ≤ 1 / 2 →
      |nearGauss P y t - ∑ n ∈ range M, heatFactor n * nearCoeff M P y (2 * n + 1) *
        t ^ (2 * n + 1)| ≤ C * ((1 + P) ^ M * (1 + |y|) ^ (2 * M)) * t ^ (2 * M + 1) := by
  obtain ⟨C, hC, h1⟩ := exists_reexpansion M
  refine ⟨C + 2 ^ (2 * M + 1), by positivity, fun P y t hP ht hPt => ?_⟩
  have h0 : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have h2 := h1 P t ((1 + |y|) ^ (2 * M)) (fun j => y ^ (2 * j)) hP ht hPt (by positivity)
    fun j hj => by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg y) (by linarith) _).trans
        (pow_le_pow_right₀ h0 (by have := mem_range.mp hj; omega))
  obtain ⟨hs0, hs1⟩ := scaledMesh_le ht.1 hPt
  set τ := scaledMesh P t
  have h3 := abs_exp_neg_sub_le M (x := (τ * y) ^ 2) (sq_nonneg _)
  have h4 : ∑ j ∈ range M, (-1) ^ j / j ! * y ^ (2 * j) * τ ^ (2 * j + 1) =
      τ * ∑ j ∈ range M, (-(τ * y) ^ 2) ^ j / j ! := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h5 : (-(τ * y) ^ 2) ^ j = (-1) ^ j * (τ ^ (2 * j) * y ^ (2 * j)) := by
      rw [neg_pow, ← pow_mul, mul_pow]
    rw [h5]
    ring
  have h5 : |nearGauss P y t - ∑ j ∈ range M, (-1) ^ j / j ! * y ^ (2 * j) * τ ^ (2 * j + 1)| ≤
      2 ^ (2 * M + 1) * (1 + |y|) ^ (2 * M) * t ^ (2 * M + 1) := by
    rw [h4, nearGauss, ← mul_sub, abs_mul, abs_of_nonneg hs0]
    refine (mul_le_mul_of_nonneg_left h3 hs0).trans ?_
    have h6 : τ * ((τ * y) ^ 2) ^ M = τ ^ (2 * M + 1) * |y| ^ (2 * M) := by
      rw [← pow_mul, mul_pow, pow_succ, pow_mul |y|, sq_abs, ← pow_mul]
      ring
    rw [h6]
    calc τ ^ (2 * M + 1) * |y| ^ (2 * M) ≤ (2 * t) ^ (2 * M + 1) * (1 + |y|) ^ (2 * M) := by
          have := ht.1
          gcongr
          linarith
      _ = _ := by rw [mul_pow]; ring
  have h7 : ∑ n ∈ range M, heatFactor n * nearCoeff M P y (2 * n + 1) * t ^ (2 * n + 1) =
      ∑ n ∈ range M, heatFactor n * evenCoeff P (fun j => y ^ (2 * j)) n * t ^ (2 * n + 1) :=
    Finset.sum_congr rfl fun n hn => by rw [nearCoeff_odd (mem_range.mp hn)]
  rw [h7]
  refine (abs_sub_le _ _ _).trans ((add_le_add h5 h2).trans ?_)
  have h8 : 1 ≤ (1 + P) ^ M := one_le_pow₀ (by linarith)
  have h9 := pow_nonneg ht.1 (2 * M + 1)
  calc _ ≤ 2 ^ (2 * M + 1) * ((1 + P) ^ M * (1 + |y|) ^ (2 * M)) * t ^ (2 * M + 1) +
        C * (1 + |y|) ^ (2 * M) * (1 + P) ^ M * t ^ (2 * M + 1) := by
        gcongr
        exact le_mul_of_one_le_left (by positivity) h8
    _ = _ := by ring

/-- **Expansion of one exponential summand.** -/
theorem exists_nearExp_expansion (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ P y l : ℝ, 0 ≤ P → 0 ≤ l →
    (1 + P) * l ≤ 1 →
      (∀ k, |nearCoeff M P y k| ≤ C * ((1 + P) ^ (M + 1) * (1 + |y|) ^ (2 * M + 1))) ∧
      |l * nearExp P y l - ∑ k ∈ range (2 * M + 1), nearCoeff M P y k * l ^ k| ≤
        C * ((1 + P) ^ (M + 1) * ((1 + |y|) ^ (2 * M + 1) * Real.exp (2 * l * |y|))) *
          l ^ (2 * M + 1) := by
  obtain ⟨A, hA, h1⟩ := temperedTower_exp.exists_taylor (2 * M) 1
  set D : ℝ := (A + 1) * 2 ^ (2 * M + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  set F : ℝ := (M + 1) * (2 * M + 1) + 2 * M + 2 with hF
  refine ⟨F * D, by positivity, fun P y l hP hl hPl => ?_⟩
  set Y := (1 + |y|) ^ (2 * M + 1) with hY
  have h0 : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hY1 : 1 ≤ Y := one_le_pow₀ h0
  let h : ℕ → ℝ := fun b => if b = 0 then 0 else (-(2 * y)) ^ (b - 1) / (b - 1)!
  have hh : ∀ b ∈ range (2 * M + 1), |h b| ≤ D * Y := by
    intro b hb
    have hb' := mem_range.mp hb
    simp only [h]
    split_ifs with hb0
    · rw [abs_zero]
      positivity
    · rw [abs_div, abs_pow, abs_neg, Nat.abs_cast]
      refine (div_le_self (by positivity) (by exact_mod_cast (b - 1).factorial_pos)).trans ?_
      calc |2 * y| ^ (b - 1) ≤ (2 * (1 + |y|)) ^ (b - 1) := by
            rw [abs_mul, abs_two]
            gcongr
            linarith
        _ ≤ (2 * (1 + |y|)) ^ (2 * M + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        _ = 1 * 2 ^ (2 * M + 1) * Y := by rw [mul_pow]; ring
        _ ≤ D * Y := by rw [hD]; gcongr; linarith
  set X := Real.exp (2 * l * |y|) with hX
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hf : |l * Real.exp (-(2 * l * y)) - ∑ b ∈ range (2 * M + 1), h b * l ^ b| ≤
      D * (Y * X) * l ^ (2 * M + 1) := by
    have h2 := h1 (2 * l * y)
    have h3 : expTower 1 (2 * l * y) = Real.exp (-(2 * l * y)) := by simp [expTower]
    have h4 : ∑ b ∈ range (2 * M + 1), h b * l ^ b =
        l * towerPoly expTower 1 (2 * M) (2 * l * y) := by
      rw [Finset.sum_range_succ', towerPoly, Finset.mul_sum]
      simp only [h, if_pos rfl, zero_mul, add_zero, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [expTower, neg_pow (2 * y) b, show (1 + b + 1) = b + 2 by ring, pow_add (-1 : ℝ),
        mul_pow, mul_pow, mul_pow]
      simp
      ring
    rw [h4, ← h3, ← mul_sub, abs_mul, abs_of_nonneg hl]
    refine (mul_le_mul_of_nonneg_left h2 hl).trans ?_
    have h5 : |2 * l * y| = 2 * l * |y| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    rw [h5, ← hX]
    calc l * (A * (2 * l * |y|) ^ (2 * M) * X) =
          A * 2 ^ (2 * M) * (|y| ^ (2 * M) * X) * l ^ (2 * M + 1) := by
          rw [mul_pow, mul_pow]
          ring
      _ ≤ (A + 1) * 2 ^ (2 * M + 1) * (Y * X) * l ^ (2 * M + 1) := by
          have h6 : |y| ^ (2 * M) ≤ Y := (pow_le_pow_left₀ (abs_nonneg y) (by linarith) _).trans
            (pow_le_pow_right₀ h0 (by omega))
          have h7 : (2 : ℝ) ^ (2 * M) ≤ 2 ^ (2 * M + 1) :=
            pow_le_pow_right₀ one_le_two (by omega)
          gcongr
          linarith
  have hE : D * Y ≤ D * (Y * X) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hX1) hD0
  constructor
  · intro k
    refine (abs_quadCoeff_le M hP hh k).trans ?_
    have h8 : (1 + P) ^ M ≤ (1 + P) ^ (M + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc (M + 1) * (2 * M + 1) * ((1 + P) ^ M * (D * Y)) ≤ F * ((1 + P) ^ (M + 1) * (D * Y)) := by
          gcongr
          rw [hF]
          have : (0 : ℝ) ≤ M := M.cast_nonneg
          linarith
      _ = _ := by ring
  · have h9 := abs_exp_mul_sub_le M (f := l * Real.exp (-(2 * l * y))) hP
      (by positivity : 0 ≤ D * (Y * X)) hl hPl (fun b hb => (hh b hb).trans hE) hf
    have h10 : l * nearExp P y l = Real.exp (-(P * l ^ 2)) * (l * Real.exp (-(2 * l * y))) := by
      rw [nearExp]
      ring
    rw [h10]
    refine h9.trans (le_of_eq ?_)
    rw [hF]
    ring

end HearingTetrahedra.InsertionGerm
