import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sums of a displaced Gaussian over the integers

The sum of a Gaussian over all integers differs from its integral by a relative
error which is exponentially small in the inverse of the exponent, uniformly in
the displacement.
-/

noncomputable section

open Real

namespace HearingTetrahedra.LowContactFormula

/-- A two-sided geometric sum without its central term. -/
theorem hasSum_two_sided {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℤ => if n = 0 then 0 else r ^ n.natAbs) (2 * (r * (1 - r)⁻¹)) := by
  have hg : HasSum (fun n : ℕ => r ^ (n + 1)) (r * (1 - r)⁻¹) := by
    simpa only [pow_succ'] using (hasSum_geometric_of_lt_one h0 h1).mul_left r
  rw [two_mul]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, if_true, sub_zero]
    refine hg.congr_fun fun n => ?_
    rw [if_neg (by omega)]
    congr 1
  · refine hg.congr_fun fun n => ?_
    rw [if_neg (by omega)]
    congr 1

/-- The absolute value of an integer is at most its square. -/
theorem natAbs_le_sq (n : ℤ) : ((n.natAbs : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h : |n| ≤ n ^ 2 := by
    rw [← Int.natCast_natAbs]
    exact Int.natAbs_le_self_sq n
  rw [Nat.cast_natAbs]
  exact_mod_cast h

/-- The two-sided geometric series is summable. -/
theorem summable_pow_natAbs {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun n : ℤ => r ^ n.natAbs := by
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · simpa using summable_geometric_of_lt_one h0 h1
  · have := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 h1)
    refine this.congr fun n => ?_
    congr 1

/-- **Sums of a displaced Gaussian.** -/
theorem abs_tsum_gaussian_sub_le {A : ℝ} (hA : 0 < A) (hA1 : A ≤ π ^ 2) (v : ℝ) :
    |∑' j : ℤ, exp (-(A * (j + v) ^ 2)) - √(π / A)| ≤ √(π / A) * (4 * exp (-(π ^ 2 / A))) := by
  have hπ := pi_pos
  let a : ℝ := A / π
  have ha : 0 < a := by positivity
  have haA : π * a = A := by simp only [a]; field_simp
  have h := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha) ((-(a * v) : ℝ) : ℂ)
  let r := exp (-(π ^ 2 / A))
  have hr1 : r ≤ 1 / 2 := by
    have h1 : 1 ≤ π ^ 2 / A := (one_le_div hA).mpr hA1
    have h2 : exp (-(π ^ 2 / A)) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
    have h3 := exp_neg_one_lt_half
    linarith
  have hr0 : 0 ≤ r := (exp_pos _).le
  let f : ℤ → ℂ := fun n => Complex.exp (((-(π / a * n ^ 2) : ℝ) : ℂ) + ((2 * π * v * n : ℝ) : ℂ) *
      Complex.I)
  have hf (n : ℤ) : ‖f n‖ = exp (-(π / a * n ^ 2)) := by
    simp only [f]
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hle (n : ℤ) : ‖f n‖ ≤ r ^ n.natAbs := by
    rw [hf, ← exp_nat_mul]
    refine exp_le_exp.mpr ?_
    have h1 := natAbs_le_sq n
    have h2 : π / a = π ^ 2 / A := by rw [← haA]; field_simp
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ π ^ 2 / A)
    linarith
  have hsum : Summable f := by
    refine Summable.of_norm_bounded (summable_pow_natAbs hr0 (by linarith)) hle
  have h0 : f 0 = 1 := by simp [f]
  have herr : ‖∑' n, f n - 1‖ ≤ 4 * r := by
    rw [hsum.tsum_eq_add_tsum_ite 0, h0, add_sub_cancel_left]
    refine (tsum_of_norm_bounded (hasSum_two_sided hr0 (by linarith)) fun n => ?_).trans ?_
    · split_ifs with hn
      · simp
      · exact hle n
    · have h1 : (1 - r)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) two_pos]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hr0]
  have hleft : (∑' n : ℤ, Complex.exp (-π * a * n ^ 2 + 2 * π * ((-(a * v) : ℝ) : ℂ) * n)) =
      ((exp (A * v ^ 2) * ∑' j : ℤ, exp (-(A * (j + v) ^ 2)) : ℝ) : ℂ) := by
    rw [← tsum_mul_left, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [← exp_add, Complex.ofReal_exp]
    congr 1
    rw [← haA]
    push_cast
    ring
  have hright : (∑' n : ℤ, Complex.exp (-π / a * (n + Complex.I * ((-(a * v) : ℝ) : ℂ)) ^ 2)) =
      ((exp (A * v ^ 2) : ℝ) : ℂ) * ∑' n, f n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [f]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [← haA]
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    push_cast
    field_simp
    linear_combination (-(a : ℂ) ^ 2 * v ^ 2) * Complex.I_sq
  rw [hleft, hright] at h
  have hroot : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = ((√(π / A) : ℝ) : ℂ) := by
    have h1 : (a : ℂ) ^ (1 / 2 : ℂ) = ((√a : ℝ) : ℂ) := by
      rw [sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
      norm_num
    have h2 : √(π / A) = 1 / √a := by
      rw [one_div, ← sqrt_inv]
      congr 1
      simp [a]
    rw [h1, h2]
    push_cast
    rfl
  rw [hroot] at h
  have hE : ((exp (A * v ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (exp_pos _).ne'
  have hfin : ((∑' j : ℤ, exp (-(A * (j + v) ^ 2)) : ℝ) : ℂ) = ((√(π / A) : ℝ) : ℂ) * ∑' n, f n :=
      by
    refine mul_left_cancel₀ hE ?_
    rw [← Complex.ofReal_mul, h]
    ring
  have h5 : ((∑' j : ℤ, exp (-(A * (j + v) ^ 2)) - √(π / A) : ℝ) : ℂ) =
      ((√(π / A) : ℝ) : ℂ) * (∑' n, f n - 1) := by
    rw [Complex.ofReal_sub, hfin]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h5, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left herr (sqrt_nonneg _)

/-- The terms of a displaced Gaussian are summable. -/
theorem summable_gaussian {A : ℝ} (hA : 0 < A) (v : ℝ) :
    Summable fun j : ℤ => exp (-(A * (j + v) ^ 2)) := by
  by_contra h
  have h1 : Summable fun j : ℤ => exp (-(A / 2 * j ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun n => ?_)
      (summable_pow_natAbs (r := exp (-(A / 2))) (exp_pos _).le
        (exp_lt_one_iff.mpr (by linarith)))
    rw [← exp_nat_mul]
    refine exp_le_exp.mpr ?_
    have h2 : ((n.natAbs : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := natAbs_le_sq n
    nlinarith
  refine h (Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun j => ?_)
    (h1.mul_left (exp (A * v ^ 2))))
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  nlinarith [mul_nonneg hA.le (sq_nonneg ((j : ℝ) + 2 * v))]

end HearingTetrahedra.LowContactFormula
