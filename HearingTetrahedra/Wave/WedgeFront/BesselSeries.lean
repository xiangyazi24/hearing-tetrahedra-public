import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Fixed-order Bessel series used by the radial wedge kernel

The ordinary and modified Bessel series are defined with a real order `μ`.
For nonnegative `μ` and nonnegative argument, elementary Gamma/factorial
bounds dominate their terms by a constant times the exponential series for
`z² / 4`. This proves convergence without any order-uniform asymptotic.
-/

noncomputable section

open Real
open scoped BigOperators

namespace HearingTetrahedra.Wave.WedgeFront

/-- The Gamma lower bound `Γ(μ+1) k! ≤ Γ(μ+k+1)` for `μ ≥ 0`. -/
theorem gamma_factorial_le {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    Real.Gamma (μ + 1) * (k.factorial : ℝ) ≤ Real.Gamma (μ + k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < μ + (k : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [show μ + (k + 1 : ℕ) + 1 = (μ + (k : ℝ) + 1) + 1 by
      push_cast
      ring, Real.Gamma_add_one hpos.ne']
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfactor : (k : ℝ) + 1 ≤ μ + (k : ℝ) + 1 := by linarith
    have hG0 : 0 ≤ Real.Gamma (μ + 1) * (k.factorial : ℝ) := by
      have hp : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
      positivity
    have hGk : 0 ≤ μ + (k : ℝ) + 1 := hpos.le
    calc
      Real.Gamma (μ + 1) * (((k : ℝ) + 1) * (k.factorial : ℝ)) =
          ((k : ℝ) + 1) * (Real.Gamma (μ + 1) * (k.factorial : ℝ)) := by ring
      _ ≤ (μ + (k : ℝ) + 1) * (Real.Gamma (μ + 1) * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hfactor hG0
      _ ≤ (μ + (k : ℝ) + 1) * Real.Gamma (μ + (k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left ih hGk
      _ = _ := by ring

/-- One term of the modified Bessel series. -/
def modifiedBesselTerm (μ z : ℝ) (k : ℕ) : ℝ :=
  (z / 2) ^ (μ + 2 * (k : ℝ)) /
    ((k.factorial : ℝ) * Real.Gamma (μ + k + 1))

/-- One term of the ordinary Bessel series. -/
def besselTerm (μ z : ℝ) (k : ℕ) : ℝ := (-1) ^ k * modifiedBesselTerm μ z k

/-- The modified Bessel function of the first kind at real order. -/
def modifiedBesselI (μ z : ℝ) : ℝ := ∑' k : ℕ, modifiedBesselTerm μ z k

/-- The ordinary Bessel function of the first kind at real order. -/
def besselJ (μ z : ℝ) : ℝ := ∑' k : ℕ, besselTerm μ z k

/-- Modified Bessel terms are nonnegative for nonnegative argument and order
greater than `-1`. -/
theorem modifiedBesselTerm_nonneg {μ z : ℝ} (hμ : -1 < μ) (hz : 0 ≤ z) (k : ℕ) :
    0 ≤ modifiedBesselTerm μ z k := by
  unfold modifiedBesselTerm
  have hG : 0 < Real.Gamma (μ + k + 1) := Real.Gamma_pos_of_pos (by
    linarith [Nat.cast_nonneg (α := ℝ) k])
  positivity

/-- The radial power in one Bessel term factors into its leading power and an
exponential-series power. -/
theorem bessel_radial_factor {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 ≤ z) (k : ℕ) :
    (z / 2) ^ (μ + 2 * (k : ℝ)) = (z / 2) ^ μ * (z ^ 2 / 4) ^ k := by
  rw [Real.rpow_add_of_nonneg (by positivity : 0 ≤ z / 2) hμ (by positivity)]
  congr 1
  rw [show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_mul]
  congr 1
  ring

/-- Every modified Bessel term is bounded by a fixed leading factor times the
corresponding exponential-series term. -/
theorem modifiedBesselTerm_le {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 ≤ z) (k : ℕ) :
    modifiedBesselTerm μ z k ≤
      ((z / 2) ^ μ / Real.Gamma (μ + 1)) * ((z ^ 2 / 4) ^ k / (k.factorial : ℝ)) := by
  have hG : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGk : 0 < Real.Gamma (μ + k + 1) := Real.Gamma_pos_of_pos (by
    linarith [Nat.cast_nonneg (α := ℝ) k])
  have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hden : (k.factorial : ℝ) * Real.Gamma (μ + 1) ≤
      (k.factorial : ℝ) * Real.Gamma (μ + k + 1) := by
    calc
      (k.factorial : ℝ) * Real.Gamma (μ + 1) =
          Real.Gamma (μ + 1) * (k.factorial : ℝ) := by ring
      _ ≤ Real.Gamma (μ + k + 1) := gamma_factorial_le hμ k
      _ ≤ (k.factorial : ℝ) * Real.Gamma (μ + k + 1) :=
        le_mul_of_one_le_left hGk.le hfac1
  rw [modifiedBesselTerm, bessel_radial_factor hμ hz]
  have hA : 0 ≤ (z / 2) ^ μ * (z ^ 2 / 4) ^ k := by positivity
  have hD0 : 0 < (k.factorial : ℝ) * Real.Gamma (μ + 1) := by positivity
  apply (div_le_div_of_nonneg_left hA hD0 hden).trans_eq
  field_simp [hG.ne', Nat.factorial_ne_zero]

/-- The modified Bessel series converges absolutely for nonnegative argument
and order. -/
theorem summable_modifiedBesselTerm {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 ≤ z) :
    Summable (modifiedBesselTerm μ z) := by
  let C : ℝ := (z / 2) ^ μ / Real.Gamma (μ + 1)
  have hs : Summable (fun k : ℕ => C * ((z ^ 2 / 4) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (z ^ 2 / 4)).mul_left C
  apply Summable.of_nonneg_of_le (fun k => modifiedBesselTerm_nonneg (by linarith) hz k)
    (fun k => ?_) hs
  exact modifiedBesselTerm_le hμ hz k

/-- The ordinary Bessel series converges absolutely for nonnegative argument
and order. -/
theorem summable_besselTerm {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 ≤ z) :
    Summable (besselTerm μ z) := by
  apply Summable.of_abs
  apply Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_)
    ((Real.summable_pow_div_factorial (z ^ 2 / 4)).mul_left
      ((z / 2) ^ μ / Real.Gamma (μ + 1)))
  rw [besselTerm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (modifiedBesselTerm_nonneg (by linarith) hz k)]
  exact modifiedBesselTerm_le hμ hz k

end HearingTetrahedra.Wave.WedgeFront
