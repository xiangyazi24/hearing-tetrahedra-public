import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Powers of the variance factor

The odd powers of the inverse square root of one minus a small number have expansions whose
coefficients match the product of an even series with the exponential of a square.
-/

noncomputable section

open Finset
open scoped Nat

namespace HearingTetrahedra.InsertionGerm

/-- The odd powers of the inverse standard deviation. -/
def sigmaPow (j : ℕ) (x : ℝ) : ℝ := (√(1 - x))⁻¹ ^ (2 * j + 1)

/-- The coefficients of the odd powers of the inverse standard deviation. -/
def sigmaCoeff (j i : ℕ) : ℝ := (∏ k ∈ range i, ((j : ℝ) + k + 1 / 2)) / i !

/-- The partial sums of the series. -/
def sigmaPoly (j m : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range m, sigmaCoeff j i * x ^ i

/-- The derivative of an odd power. -/
theorem hasDerivAt_sigmaPow (j : ℕ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (sigmaPow j) ((j + 1 / 2) * sigmaPow (j + 1) x) x := by
  have h0 : 0 < 1 - x := by linarith
  have h1 := Real.sqrt_pos.mpr h0
  have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h4 : HasDerivAt (fun x : ℝ => √(1 - x)) (-1 / (2 * √(1 - x))) x := h2.sqrt h0.ne'
  have h5 : HasDerivAt (fun x : ℝ => (√(1 - x))⁻¹) (-(-1 / (2 * √(1 - x))) / √(1 - x) ^ 2) x :=
    HasDerivAt.inv h4 h1.ne'
  have h3 := h5.pow (2 * j + 1)
  refine h3.congr_deriv ?_
  rw [sigmaPow, show 2 * (j + 1) + 1 = 2 * j + 3 by ring, Nat.add_sub_cancel]
  simp only [inv_pow]
  field_simp
  push_cast
  ring

/-- The coefficients of the derivative. -/
theorem sigmaCoeff_succ (j i : ℕ) :
    sigmaCoeff j (i + 1) * (i + 1) = (j + 1 / 2) * sigmaCoeff (j + 1) i := by
  rw [sigmaCoeff, sigmaCoeff, Finset.prod_range_succ', Nat.factorial_succ]
  have h1 : ((i : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((i ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have h3 : ∏ k ∈ range i, ((j : ℝ) + ((k + 1 : ℕ) : ℝ) + 1 / 2) =
      ∏ k ∈ range i, (((j + 1 : ℕ) : ℝ) + k + 1 / 2) :=
    Finset.prod_congr rfl fun k _ => by push_cast; ring
  rw [h3]
  generalize ∏ k ∈ range i, (((j + 1 : ℕ) : ℝ) + k + 1 / 2) = p
  push_cast
  field_simp
  ring

/-- The derivative of the partial sums. -/
theorem hasDerivAt_sigmaPoly (j m : ℕ) (x : ℝ) :
    HasDerivAt (sigmaPoly j (m + 1)) ((j + 1 / 2) * sigmaPoly (j + 1) m x) x := by
  have h1 : HasDerivAt (sigmaPoly j (m + 1))
      (∑ i ∈ range (m + 1), sigmaCoeff j i * (i * x ^ (i - 1))) x :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow i x).const_mul _
  refine h1.congr_deriv ?_
  rw [Finset.sum_range_succ', sigmaPoly, Finset.mul_sum]
  simp only [CharP.cast_eq_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← sigmaCoeff_succ]
  push_cast
  ring

/-- The odd powers are bounded away from one. -/
theorem sigmaPow_le (j : ℕ) {x : ℝ} (hx : x ≤ 1 / 2) : |sigmaPow j x| ≤ 2 ^ (2 * j + 1) := by
  have h1 : 1 / 2 ≤ √(1 - x) := by
    refine (Real.le_sqrt (by norm_num) (by linarith)).mpr ?_
    linarith
  have h2 : (√(1 - x))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  rw [sigmaPow, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) h2 _

/-- **The expansion of the odd powers.** -/
theorem exists_sigmaPow_expansion (m j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), |sigmaPow j x - sigmaPoly j m x| ≤ C * x ^ m := by
  induction m generalizing j with
  | zero => exact ⟨2 ^ (2 * j + 1), by positivity, fun x hx => by
      simpa [sigmaPoly] using sigmaPow_le j hx.2⟩
  | succ m ih =>
    obtain ⟨C, hC, h1⟩ := ih (j + 1)
    refine ⟨(j + 1 / 2) * C, by positivity, fun x hx => ?_⟩
    have h2 := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => sigmaPow j y - sigmaPoly j (m + 1) y)
      (f' := fun y => (j + 1 / 2) * sigmaPow (j + 1) y - (j + 1 / 2) * sigmaPoly (j + 1) m y)
      (C := (j + 1 / 2) * C * x ^ m)
      (fun y hy => ((hasDerivAt_sigmaPow j (by linarith [hy.2, hx.2])).sub
        (hasDerivAt_sigmaPoly j m y)).hasDerivWithinAt)
      (fun y hy => ?_) (Set.left_mem_Icc.mpr hx.1) (Set.right_mem_Icc.mpr hx.1)
    · have h3 : sigmaPow j 0 - sigmaPoly j (m + 1) 0 = 0 := by
        rw [sigmaPoly, Finset.sum_range_succ']
        simp [sigmaPow, sigmaCoeff]
      rw [h3, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1] at h2
      refine h2.trans (le_of_eq ?_)
      ring
    · rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((h1 y ⟨hy.1, hy.2.trans hx.2⟩).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 m) hC

/-- The factor that turns an even coefficient of the exponential side into a coefficient of the
Gaussian side. -/
def heatFactor (n : ℕ) : ℝ := (-1) ^ n * (2 * n)! / (4 ^ n * n !)

/-- The products of half integers as quotients of factorials. -/
theorem sigmaCoeff_eq (j i : ℕ) : sigmaCoeff j i =
    (2 * (j + i))! / (4 ^ (j + i) * (j + i)!) * (4 ^ j * j ! / (2 * j)!) / i ! := by
  rw [sigmaCoeff]
  congr 1
  induction i with
  | zero =>
    have h1 : ((j ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have h2 : (((2 * j)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * j).factorial_ne_zero
    simp only [range_zero, prod_empty, add_zero]
    field_simp
  | succ i ih =>
    rw [Finset.prod_range_succ, ih, show 2 * (j + (i + 1)) = 2 * (j + i) + 1 + 1 by ring,
      show j + (i + 1) = j + i + 1 by ring, Nat.factorial_succ, Nat.factorial_succ (2 * (j + i)),
      Nat.factorial_succ (j + i)]
    have h1 : (((j + i)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j + i).factorial_ne_zero
    have h2 : (((2 * j)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * j).factorial_ne_zero
    have h3 : (j : ℝ) + i + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- The coefficients of the exponential side with a quadratic correction. -/
def evenCoeff (P : ℝ) (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), 4 ^ j / (2 * j)! * z j * ((-P) ^ (n - j) / (n - j)!)

/-- **Matching of the two sides.** -/
theorem heatFactor_mul_evenCoeff (P : ℝ) (z : ℕ → ℝ) (n : ℕ) :
    heatFactor n * evenCoeff P z n =
      ∑ j ∈ range (n + 1), (-1) ^ j / j ! * z j * (sigmaCoeff j (n - j) * P ^ (n - j)) := by
  rw [evenCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))
  rw [Nat.add_sub_cancel_left, sigmaCoeff_eq, heatFactor, neg_pow P i, pow_add (-1 : ℝ)]
  have h1 : ((j ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have h2 : (((2 * j)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * j).factorial_ne_zero
  have h3 : (((j + i)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j + i).factorial_ne_zero
  have h4 : ((i ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have h5 : (-1 : ℝ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
  field_simp
  linear_combination (z j * P ^ i) * h5

end HearingTetrahedra.InsertionGerm
