import HearingTetrahedra.BridgeGerm.ScheduleExponent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomials times a Gaussian

The functions which are a polynomial times the exponential of a fixed negative definite quadratic
form are closed under partial derivatives.  They and their derivatives decay like a Gaussian.
-/

noncomputable section

open Filter MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A polynomial times the Gaussian of the quadratic form of the directions. -/
def polyGauss (b : Fin d → V) (p : MvPolynomial (Fin d) ℝ) (y : Fin d → ℝ) : ℝ :=
  eval y p * Real.exp (-‖∑ j, y j • b j‖ ^ 2)

/-- The polynomial factor of a partial derivative. -/
def gaussDeriv (b : Fin d → V) (i : Fin d) (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  pderiv i p - p * ∑ j, C (2 * ⟪b i, b j⟫) * X j

/-- Partial derivatives of polynomials commute. -/
theorem pderiv_comm (i l : Fin d) (p : MvPolynomial (Fin d) ℝ) :
    pderiv i (pderiv l p) = pderiv l (pderiv i p) := by
  have h : ⁅(pderiv i : Derivation ℝ (MvPolynomial (Fin d) ℝ) (MvPolynomial (Fin d) ℝ)),
      (pderiv l : Derivation ℝ (MvPolynomial (Fin d) ℝ) (MvPolynomial (Fin d) ℝ))⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun j => ?_
    rw [Derivation.commutator_apply]
    simp only [pderiv_X, Derivation.zero_apply]
    rcases eq_or_ne j l with rfl | h1 <;> rcases eq_or_ne j i with rfl | h2 <;>
      simp [*]
  have h1 := congrArg (fun D => D p) h
  rw [Derivation.commutator_apply] at h1
  exact sub_eq_zero.mp h1

/-- The derivatives of polynomials times the Gaussian commute. -/
theorem gaussDeriv_comm (b : Fin d → V) (i l : Fin d) (p : MvPolynomial (Fin d) ℝ) :
    gaussDeriv b i (gaussDeriv b l p) = gaussDeriv b l (gaussDeriv b i p) := by
  have h (i l : Fin d) : pderiv i (∑ j, C (2 * ⟪b l, b j⟫) * X j : MvPolynomial (Fin d) ℝ) =
      C (2 * ⟪b l, b i⟫) := by
    rw [map_sum, Finset.sum_eq_single i]
    · rw [pderiv_C_mul, pderiv_X_self, mul_one]
    · intro j _ hj
      rw [pderiv_C_mul, pderiv_X_of_ne hj, mul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  simp only [gaussDeriv, map_sub, pderiv_mul, h, pderiv_comm i l, real_inner_comm (b i) (b l)]
  ring

/-- The derivative of a polynomial along a line. -/
theorem hasDerivAt_eval_line (p : MvPolynomial (Fin d) ℝ) (y v : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun t => eval (fun j => y j + t * v j) p)
      (∑ i, v i * eval (fun j => y j + t * v j) (pderiv i p)) t := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const t r
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p l hp =>
    have h1 : HasDerivAt (fun t => y l + t * v l) (v l) t := by
      simpa using ((hasDerivAt_id t).mul_const (v l)).const_add (y l)
    have h2 := hp.mul h1
    simp only [map_mul, eval_X, pderiv_mul, map_add]
    refine h2.congr_deriv ?_
    have h3 : ∑ i, v i * (eval (fun j => y j + t * v j) p *
        eval (fun j => y j + t * v j) (pderiv i (X l))) =
          eval (fun j => y j + t * v j) p * v l := by
      rw [Finset.sum_eq_single l]
      · rw [pderiv_X_self, map_one]
        ring
      · intro j _ hj
        rw [pderiv_X_of_ne hj.symm]
        simp
      · exact fun h => absurd (Finset.mem_univ l) h
    rw [← h3, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The derivative of a polynomial times the Gaussian along a line. -/
theorem hasDerivAt_polyGauss_line (b : Fin d → V) (p : MvPolynomial (Fin d) ℝ) (y v : Fin d → ℝ)
    (t : ℝ) : HasDerivAt (fun t => polyGauss b p fun j => y j + t * v j)
      (∑ i, v i * polyGauss b (gaussDeriv b i p) fun j => y j + t * v j) t := by
  have h1 : HasDerivAt (fun t : ℝ => ∑ j, (y j + t * v j) • b j) (∑ j, v j • b j) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h2 : HasDerivAt (fun t => y j + t * v j) (v j) t := by
      simpa using ((hasDerivAt_id t).mul_const (v j)).const_add (y j)
    exact h2.smul_const (b j)
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-‖∑ j, (y j + t * v j) • b j‖ ^ 2))
      (Real.exp (-‖∑ j, (y j + t * v j) • b j‖ ^ 2) *
        -(2 * ⟪∑ j, (y j + t * v j) • b j, ∑ j, v j • b j⟫)) t := h1.norm_sq.neg.exp
  have h2 := (hasDerivAt_eval_line p y v t).mul hE
  refine h2.congr_deriv ?_
  simp only [polyGauss, gaussDeriv, map_sub, map_mul, map_sum, eval_C, eval_X]
  have h3 : ⟪∑ j, (y j + t * v j) • b j, ∑ i, v i • b i⟫ =
      ∑ i, v i * ∑ j, ⟪b i, b j⟫ * (y j + t * v j) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_comm, mul_comm]
  rw [h3]
  have h4 (i : Fin d) : ∑ j, 2 * ⟪b i, b j⟫ * (y j + t * v j) =
      2 * ∑ j, ⟪b i, b j⟫ * (y j + t * v j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h4]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A polynomial times the Gaussian is continuous. -/
theorem continuous_polyGauss (b : Fin d → V) (p : MvPolynomial (Fin d) ℝ) :
    Continuous (polyGauss b p) := by
  unfold polyGauss
  have := MvPolynomial.continuous_eval p
  fun_prop

/-- A polynomial grows slower than any Gaussian. -/
theorem exists_abs_eval_le (p : MvPolynomial (Fin d) ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin d → ℝ, |eval y p| ≤ C * Real.exp (κ * ∑ j, y j ^ 2) := by
  induction p using MvPolynomial.induction_on generalizing κ with
  | C r =>
    refine ⟨|r|, abs_nonneg _, fun y => ?_⟩
    rw [eval_C]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  | add p q hp hq =>
    obtain ⟨A, hA, h1⟩ := hp hκ
    obtain ⟨B, hB, h2⟩ := hq hκ
    refine ⟨A + B, add_nonneg hA hB, fun y => ?_⟩
    rw [map_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h1 y) (h2 y))
  | mul_X p l hp =>
    obtain ⟨A, hA, h1⟩ := hp (half_pos hκ)
    refine ⟨A * (1 + 2 / κ), by positivity, fun y => ?_⟩
    have h2 : y l ^ 2 ≤ ∑ j, y j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ l)
    have h3 : |y l| ≤ (1 + 2 / κ) * Real.exp (κ / 2 * ∑ j, y j ^ 2) := by
      have h4 : |y l| ≤ 1 + y l ^ 2 := by nlinarith [sq_abs (y l), abs_nonneg (y l)]
      have h5 := Real.add_one_le_exp (κ / 2 * ∑ j, y j ^ 2)
      have h6 : 1 ≤ Real.exp (κ / 2 * ∑ j, y j ^ 2) := Real.one_le_exp (by positivity)
      have h7 : y l ^ 2 ≤ 2 / κ * Real.exp (κ / 2 * ∑ j, y j ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
        nlinarith
      nlinarith
    rw [map_mul, eval_X, abs_mul]
    calc |eval y p| * |y l| ≤ A * Real.exp (κ / 2 * ∑ j, y j ^ 2) *
          ((1 + 2 / κ) * Real.exp (κ / 2 * ∑ j, y j ^ 2)) :=
          mul_le_mul (h1 y) h3 (abs_nonneg _) (by positivity)
      _ = A * (1 + 2 / κ) * Real.exp (κ * ∑ j, y j ^ 2) := by
          rw [show κ * ∑ j, y j ^ 2 = κ / 2 * ∑ j, y j ^ 2 + κ / 2 * ∑ j, y j ^ 2 by ring,
            Real.exp_add]
          ring

/-- Polynomials times the Gaussian of independent directions have Gaussian decay with a rate that
does not depend on the polynomial. -/
theorem exists_polyGauss_decay {b : Fin d → V} (hb : LinearIndependent ℝ b) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ p : MvPolynomial (Fin d) ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y, |polyGauss b p y| ≤ C * Real.exp (-(κ * ∑ j, y j ^ 2)) := by
  obtain ⟨κ, hκ, h⟩ := exists_coercive hb
  refine ⟨κ / 2, half_pos hκ, fun p => ?_⟩
  obtain ⟨C, hC, h1⟩ := exists_abs_eval_le p (half_pos hκ)
  refine ⟨C, hC, fun y => ?_⟩
  rw [polyGauss, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |eval y p| * Real.exp (-‖∑ j, y j • b j‖ ^ 2) ≤
        C * Real.exp (κ / 2 * ∑ j, y j ^ 2) * Real.exp (-(κ * ∑ j, y j ^ 2)) :=
        mul_le_mul (h1 y) (Real.exp_le_exp.mpr (neg_le_neg (h y))) (Real.exp_pos _).le
          (by positivity)
    _ = C * Real.exp (-(κ / 2 * ∑ j, y j ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- The Gaussian of the sum of squares is integrable. -/
theorem integrable_exp_neg_sum_sq {κ : ℝ} (hκ : 0 < κ) :
    Integrable fun y : Fin d → ℝ => Real.exp (-(κ * ∑ j, y j ^ 2)) := by
  have h : Integrable fun y : Fin d → ℝ => ∏ j, Real.exp (-κ * y j ^ 2) :=
    Integrable.fintype_prod (f := fun _ s => Real.exp (-κ * s ^ 2))
      fun _ => integrable_exp_neg_mul_sq hκ
  refine h.congr (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [← Real.exp_sum, ← Finset.mul_sum, neg_mul]

end HearingTetrahedra.BridgeGerm
