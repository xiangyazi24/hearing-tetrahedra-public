import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-! # Monic radial polynomials for the killed Ornstein–Uhlenbeck cone

In the radial variable x = r²/2 the angular mode of order m gives
2x p'' + 2(m+1-x)p' - m p. Its matrix on ascending powers is triangular.
We construct the polynomial with leading term x^j directly. No positivity
of m, special-function identity, or spectral completeness is needed here.
-/

noncomputable section

namespace HearingTetrahedra.CrossMoment.OUPolynomial

open Polynomial
open scoped BigOperators Polynomial

/-- Coefficients measured downwards from the leading term. Only the
positive integer descent step occurs in a denominator. -/
def descending (m : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 1
  | d+1 => - ((j-d : ℕ) : ℝ) * (((j-d : ℕ) : ℝ) + m) *
      descending m j d / ((d : ℝ) + 1)

/-- Coefficient of x^k, extended by zero above the prescribed degree. -/
def coefficient (m : ℝ) (j k : ℕ) : ℝ :=
  if k ≤ j then descending m j (j-k) else 0

@[simp] theorem coefficient_top (m : ℝ) (j : ℕ) : coefficient m j j = 1 := by
  simp [coefficient,descending]

theorem coefficient_above (m : ℝ) {j k : ℕ} (h : j < k) : coefficient m j k = 0 := by
  simp [coefficient,not_le.mpr h]

/-- Cancellation of the two adjacent coefficients in the radial equation. -/
theorem coefficient_step (m : ℝ) (j k : ℕ) :
    ((k : ℝ)+1) * ((k : ℝ)+1+m) * coefficient m j (k+1) =
      ((k : ℝ)-(j : ℝ)) * coefficient m j k := by
  rcases lt_trichotomy k j with hk | rfl | hk
  · let d := j-(k+1)
    have hd : j-k=d+1 := by dsimp [d]; omega
    have hd' : j-d=k+1 := by dsimp [d]; omega
    have hj : k + 1 + d = j := by dsimp [d]; omega
    have hj' : (k:ℝ)+1+(d:ℝ)=(j:ℝ) := by exact_mod_cast hj
    have hh : (d:ℝ)+1 ≠ 0 := by positivity
    simp only [coefficient,if_pos (Nat.succ_le_of_lt hk),if_pos hk.le,hd]
    change ((k:ℝ)+1)*((k:ℝ)+1+m)*descending m j d =
      ((k:ℝ)-(j:ℝ))*descending m j (d+1)
    rw [descending,hd',Nat.cast_add,Nat.cast_one,← hj']
    field_simp [hh]; ring
  · rw [coefficient_above m (Nat.lt_succ_self _),sub_self,zero_mul,mul_zero]
  · rw [coefficient_above m (by omega : j < k+1),coefficient_above m hk,mul_zero,mul_zero]

/-- The finite polynomial obtained from the coefficient recursion. -/
def eigenpoly (m : ℝ) (j : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (j+1), monomial k (coefficient m j k)

@[simp] theorem eigenpoly_coeff (m : ℝ) (j k : ℕ) :
    (eigenpoly m j).coeff k = coefficient m j k := by
  classical
  rw [eigenpoly,finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hk : k ≤ j
  · simp [Finset.mem_range,hk]
  · simp [Finset.mem_range,hk,coefficient_above m (lt_of_not_ge hk)]

@[simp] theorem eigenpoly_natDegree (m : ℝ) (j : ℕ) : (eigenpoly m j).natDegree=j := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr
      (fun k hk => (eigenpoly_coeff m j k).trans (coefficient_above m hk))
  · rw [eigenpoly_coeff,coefficient_top]
    exact one_ne_zero

theorem eigenpoly_monic (m : ℝ) (j : ℕ) : (eigenpoly m j).Monic := by
  change (eigenpoly m j).coeff (eigenpoly m j).natDegree = 1
  simp

/-- Algebraic radial Ornstein–Uhlenbeck operator on polynomials; the two
x-multiplications are kept explicit for the coefficient calculation. -/
def radialOp (m : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C 2 * (X * p.derivative.derivative) + C (2*(m+1)) * p.derivative -
    C 2 * (X * p.derivative) - C m * p

/-- Complete matrix row of the radial operator, including the constant row. -/
theorem radialOp_coeff (m : ℝ) (p : ℝ[X]) (k : ℕ) :
    (radialOp m p).coeff k =
      2*((k:ℝ)+1)*((k:ℝ)+1+m)*p.coeff (k+1) - (m+2*(k:ℝ))*p.coeff k := by
  cases k with
  | zero =>
      simp only [radialOp, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_zero,
        coeff_derivative, Nat.cast_zero]
      ring
  | succ k =>
      simp only [radialOp,coeff_sub,coeff_add,coeff_C_mul,coeff_X_mul,coeff_derivative,Nat.cast_add,Nat.cast_one]
      ring

/-- Polynomial eigenvalue equation in every degree. -/
theorem radialOp_eigenpoly (m : ℝ) (j : ℕ) :
    radialOp m (eigenpoly m j) = C (-(m+2*(j:ℝ))) * eigenpoly m j := by
  ext k
  simp only [radialOp_coeff,coeff_C_mul,eigenpoly_coeff]
  linear_combination 2 * coefficient_step m j k

end HearingTetrahedra.CrossMoment.OUPolynomial
