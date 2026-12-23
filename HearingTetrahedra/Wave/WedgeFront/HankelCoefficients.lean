import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic

/-!
# Factorial and Gamma coefficients in the radial Hankel transform

This module proves the finite identity between the coefficients of the Hankel integral. The
proof uses generalized Vandermonde for `Ring.choose`, so the angular order `μ` need not be an
integer. No large-order Bessel asymptotic is involved. The series and integral interchange is a
separate analytic step.
-/

noncomputable section

open Real
open scoped BigOperators

namespace HearingTetrahedra.Wave.WedgeFront

/-- The factorial form of a generalized binomial coefficient at a positive
Gamma argument. -/
theorem gamma_choose_factorial {μ : ℝ} (hμ : -1 < μ) (n : ℕ) :
    (n.factorial : ℝ) * Ring.choose (μ + n) n * Real.Gamma (μ + 1) =
      Real.Gamma (μ + n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let r := μ + (n + 1 : ℕ)
    have h1 := Ring.choose_smul_choose r (n := n + 1) (k := 1) (by omega)
    have hsub : r - 1 = μ + (n : ℕ) := by
      dsimp [r]
      push_cast
      ring
    simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      Ring.choose_one_right, Nat.add_sub_cancel, hsub] at h1
    have hpos : 0 < μ + (n : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hG : Real.Gamma (μ + (n + 1 : ℕ) + 1) =
        r * Real.Gamma (μ + (n : ℕ) + 1) := by
      rw [show μ + (n + 1 : ℕ) + 1 = (μ + (n : ℝ) + 1) + 1 by
        push_cast
        ring, Real.Gamma_add_one hpos.ne']
      dsimp [r]
      push_cast
      ring
    rw [hG, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← ih]
    dsimp [r] at h1 ⊢
    push_cast at h1 ⊢
    linear_combination ((n.factorial : ℝ) * Real.Gamma (μ + 1)) * h1

/-- A generalized binomial coefficient is the corresponding ratio of Gamma
values and a factorial. -/
theorem gamma_choose {μ : ℝ} (hμ : -1 < μ) (n : ℕ) :
    Ring.choose (μ + n) n =
      Real.Gamma (μ + n + 1) / ((n.factorial : ℝ) * Real.Gamma (μ + 1)) := by
  have hG : Real.Gamma (μ + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  apply (eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hG)).2
  calc
    Ring.choose (μ + n) n * ((n.factorial : ℝ) * Real.Gamma (μ + 1)) =
        (n.factorial : ℝ) * Ring.choose (μ + n) n * Real.Gamma (μ + 1) := by ring
    _ = Real.Gamma (μ + n + 1) := gamma_choose_factorial hμ n

/-- Generalized Vandermonde restricted to the indices occurring in the Weber
coefficient. Terms omitted on the left vanish because `k > a`. -/
theorem hankelVandermonde (μ : ℝ) (a b : ℕ) :
    (∑ k ∈ Finset.range (min a b + 1),
      (a.choose k : ℝ) * Ring.choose (μ + b) (b - k)) =
        Ring.choose (μ + a + b) b := by
  have hv := Ring.add_choose_eq (r := (a : ℝ)) (s := μ + (b : ℝ)) b (Commute.all _ _)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun p q => Ring.choose (a : ℝ) p * Ring.choose (μ + (b : ℝ)) q)] at hv
  simp only [Ring.choose_natCast] at hv
  have harg : (a : ℝ) + (μ + (b : ℝ)) = μ + (a : ℝ) + (b : ℝ) := by ring
  rw [← harg]
  by_cases hab : a ≤ b
  · rw [min_eq_left hab]
    calc
      _ = ∑ k ∈ Finset.range (b + 1),
          (a.choose k : ℝ) * Ring.choose (μ + (b : ℝ)) (b - k) := by
        apply Finset.sum_subset
        · intro k hk
          simp only [Finset.mem_range] at hk ⊢
          omega
        · intro k hk hka
          simp only [Finset.mem_range] at hk hka
          have hlt : a < k := by omega
          simp [Nat.choose_eq_zero_of_lt hlt]
      _ = _ := hv.symm
  · have hba : b ≤ a := by omega
    rw [min_eq_right hba]
    exact hv.symm

/-- One summand of the factorial--Gamma coefficient in the Weber series. -/
def weberSummand (μ : ℝ) (a b k : ℕ) : ℝ :=
  (((a - k).factorial : ℝ) * ((b - k).factorial : ℝ) * (k.factorial : ℝ) *
    Real.Gamma (μ + k + 1))⁻¹

/-- Multiplying the Weber coefficient sum by `a! Γ(μ+b+1)` gives exactly the
generalized Vandermonde sum. -/
theorem weberSummand_mul (μ : ℝ) (a b k : ℕ) (hμ : -1 < μ) (hka : k ≤ a)
    (hkb : k ≤ b) :
    ((a.factorial : ℝ) * Real.Gamma (μ + b + 1)) * weberSummand μ a b k =
      (a.choose k : ℝ) * Ring.choose (μ + b) (b - k) := by
  have hmk : -1 < μ + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc := gamma_choose hmk (b - k)
  have hsum : μ + (k : ℝ) + (b - k : ℕ) = μ + (b : ℝ) := by
    rw [Nat.cast_sub hkb]
    ring
  rw [hsum] at hc
  rw [hc]
  have hfac : (a.choose k : ℝ) * (k.factorial : ℝ) * ((a - k).factorial : ℝ) =
      (a.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hka
  have hGk : 0 < Real.Gamma (μ + k + 1) := Real.Gamma_pos_of_pos (by
    linarith [Nat.cast_nonneg (α := ℝ) k])
  unfold weberSummand
  field_simp [hGk.ne', Nat.factorial_ne_zero]
  linear_combination -Real.Gamma (μ + b + 1) * hfac

/-- The multiplied Weber coefficient is generalized Vandermonde. -/
theorem weberCoefficient_vandermonde {μ : ℝ} (hμ : -1 < μ) (a b : ℕ) :
    ((a.factorial : ℝ) * Real.Gamma (μ + b + 1)) *
        (∑ k ∈ Finset.range (min a b + 1), weberSummand μ a b k) =
      Ring.choose (μ + a + b) b := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ k ∈ Finset.range (min a b + 1),
        (a.choose k : ℝ) * Ring.choose (μ + b) (b - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_range] at hk
      exact weberSummand_mul μ a b k hμ (by omega) (by omega)
    _ = _ := hankelVandermonde μ a b

/-- The exact factorial--Gamma coefficient identity obtained by expanding two Bessel series
under the Gaussian radial integral. -/
theorem weberCoefficient {μ : ℝ} (hμ : -1 < μ) (a b : ℕ) :
    (∑ k ∈ Finset.range (min a b + 1), weberSummand μ a b k) =
      Real.Gamma (μ + a + b + 1) /
        ((a.factorial : ℝ) * (b.factorial : ℝ) * Real.Gamma (μ + a + 1) *
          Real.Gamma (μ + b + 1)) := by
  have hma : -1 < μ + (a : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hGa : 0 < Real.Gamma (μ + a + 1) := Real.Gamma_pos_of_pos (by
    linarith [Nat.cast_nonneg (α := ℝ) a])
  have hGb : 0 < Real.Gamma (μ + b + 1) := Real.Gamma_pos_of_pos (by
    linarith [Nat.cast_nonneg (α := ℝ) b])
  have hfactor : (a.factorial : ℝ) * Real.Gamma (μ + b + 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)) hGb.ne'
  apply mul_left_cancel₀ hfactor
  calc
    ((a.factorial : ℝ) * Real.Gamma (μ + b + 1)) *
        (∑ k ∈ Finset.range (min a b + 1), weberSummand μ a b k) =
      Ring.choose (μ + a + b) b := weberCoefficient_vandermonde hμ a b
    _ = ((a.factorial : ℝ) * Real.Gamma (μ + b + 1)) *
        (Real.Gamma (μ + a + b + 1) /
          ((a.factorial : ℝ) * (b.factorial : ℝ) * Real.Gamma (μ + a + 1) *
            Real.Gamma (μ + b + 1))) := by
      rw [gamma_choose hma b]
      field_simp [hGa.ne', hGb.ne', Nat.factorial_ne_zero]

end HearingTetrahedra.Wave.WedgeFront
