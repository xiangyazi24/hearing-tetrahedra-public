import HearingTetrahedra.CrossMoment.OUWedgeGenerator
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Mode bounds at the inner and outer radial boundaries

These estimates hold for every pointwise dominated cutoff. They do not bound the probability of reaching a boundary.
-/
noncomputable section
namespace HearingTetrahedra.CrossMoment.OUWedgeGrowth
open Polynomial OUStopped OUWedgeGenerator OUPolynomial
open scoped BigOperators Polynomial

/-- The sum of absolute monomial coefficients is a usable uniform constant. -/
def mass (p : ℝ[X]) : ℝ := ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|

theorem mass_nonneg (p : ℝ[X]) : 0 ≤ mass p := Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem eval_bound (p : ℝ[X]) {s B : ℝ} (hs : 0 ≤ s) (hb : 1 ≤ B) (hle : s ≤ B) :
    |p.eval s| ≤ mass p * B^p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, mass, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hn : i ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [abs_mul, abs_pow, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hs hle i).trans
    (pow_le_pow_right₀ hb hn)) (abs_nonneg _)

/-- Here the radius is Euclidean, unlike the ambient finite-product sup norm. -/
theorem radiusVar_eq (x : Plane) : radiusVar x = ‖coord x‖^2/2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, coord_re, coord_im]
  unfold radiusVar
  ring

private theorem common_bound (m : ℝ) (j : ℕ) (x : Plane) {B : ℝ}
    (hb : 1 ≤ B) (h : radiusVar x ≤ B) :
    |mode m j x| ≤ mass (eigenpoly m j) * ‖coord x‖^m * B^j := by
  have hs : 0 ≤ radiusVar x := by rw [radiusVar_eq]; positivity
  have he := eval_bound (eigenpoly m j) hs hb h
  rw [eigenpoly_natDegree] at he
  have hr := Real.rpow_nonneg (norm_nonneg (coord x)) m
  rw [mode_polar, abs_mul, abs_mul, abs_of_nonneg hr]
  have st := Real.abs_sin_le_one ((coord x).arg*m)
  calc
    _ ≤ (‖coord x‖^m * 1) * (mass (eigenpoly m j) * B^j) :=
      mul_le_mul (mul_le_mul_of_nonneg_left st hr) he (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Uniform absolute bound throughout a small disk, including the apex. -/
theorem inner_bound {m eps : ℝ} (hm : 0 ≤ m) (j : ℕ) (x : Plane)
    (hx : ‖coord x‖ ≤ eps) (he : eps ≤ 1) :
    |mode m j x| ≤ mass (eigenpoly m j) * eps^m := by
  have hs : ‖coord x‖^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) (hx.trans he) 2
  have h : radiusVar x ≤ 1 := by rw [radiusVar_eq]; nlinarith
  have H := common_bound m j x (B:=1) le_rfl h
  simp only [one_pow, mul_one] at H
  exact H.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx hm) (mass_nonneg _))

/-- Pointwise polynomial growth at and beyond unit radius; the exponent is
m+2j, left in product form to keep natural powers separate. -/
theorem outer_bound (m : ℝ) (j : ℕ) (x : Plane) (hx : 1 ≤ ‖coord x‖) :
    |mode m j x| ≤ mass (eigenpoly m j) * ‖coord x‖^m * ‖coord x‖^(2*j) := by
  have hb : 1 ≤ ‖coord x‖^2 := one_le_pow₀ hx
  have h : radiusVar x ≤ ‖coord x‖^2 := by rw [radiusVar_eq]; nlinarith only [sq_nonneg ‖coord x‖]
  simpa only [pow_mul] using common_bound m j x hb h

/-- At strictly positive angular order the mode vanishes at the tip. -/
theorem apex_zero {m : ℝ} (hm : 0 < m) (j : ℕ) {x : Plane} (hx : coord x = 0) :
    mode m j x = 0 := by
  have H := inner_bound hm.le j x (eps:=0) (by simp [hx]) (by norm_num)
  rw [Real.zero_rpow hm.ne', mul_zero] at H
  exact abs_eq_zero.mp (le_antisymm H (abs_nonneg _))

end HearingTetrahedra.CrossMoment.OUWedgeGrowth
