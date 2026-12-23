import HearingTetrahedra.LowContactFormula.BlockGerm
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Gaussian means on the line

The local Gaussian mean of a function on the line which is analytic at the origin has a complete
expansion, with the Taylor coefficients multiplied by the Gaussian moments.
-/

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace HearingTetrahedra.LowContactFormula

open BridgeGerm

/-- The moments of the normalized Gaussian weight on the line. -/
def lineMoment (j : ℕ) : ℝ := (√π)⁻¹ * ∫ t : ℝ, exp (-t ^ 2) * t ^ j

/-- The moments of the Gaussian on the line converge absolutely. -/
private theorem integrable_moment (j : ℕ) : Integrable fun t : ℝ => exp (-t ^ 2) * t ^ j := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (j : ℝ))
    (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)
  refine h.congr (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [rpow_natCast, neg_one_mul, mul_comm]

/-- The even moments. -/
theorem lineMoment_even (k : ℕ) :
    lineMoment (2 * k) = (Nat.factorial (2 * k) : ℝ) / (4 ^ k * Nat.factorial k) := by
  have h1 : ∫ t : ℝ, exp (-t ^ 2) * t ^ (2 * k) = Gamma (k + 1 / 2) := by
    have h2 := integral_comp_abs (f := fun t : ℝ => t ^ (((2 * k : ℕ) : ℝ)) * exp (-t ^ (2 : ℝ)))
    have h3 : ∀ t : ℝ, |t| ^ (((2 * k : ℕ) : ℝ)) * exp (-|t| ^ (2 : ℝ)) =
        exp (-t ^ 2) * t ^ (2 * k) := fun t => by
      rw [rpow_natCast, rpow_two, sq_abs, pow_mul, sq_abs, ← pow_mul, mul_comm]
    simp only [h3] at h2
    rw [h2, integral_rpow_mul_exp_neg_rpow two_pos (by
      have : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)]
    have h4 : (((2 * k : ℕ) : ℝ) + 1) / 2 = k + 1 / 2 := by push_cast; ring
    rw [h4]
    ring
  have h5 : (Nat.factorial (2 * k) : ℝ) =
      (Nat.doubleFactorial (2 * k - 1) : ℝ) * (2 ^ k * Nat.factorial k) := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · have h6 := Nat.factorial_eq_mul_doubleFactorial (2 * k - 1)
      rw [show 2 * k - 1 + 1 = 2 * k by omega, Nat.doubleFactorial_two_mul] at h6
      rw [h6]
      push_cast
      ring
  have hs := Real.sqrt_pos.mpr pi_pos
  have h7 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [lineMoment, h1, Gamma_nat_add_half, h5, h7]
  field_simp

/-- **Expansion of the local mean on the line.** -/
theorem expandsThrough_lineMean {H : EuclideanSpace ℝ (Fin 1) → ℝ} {F : ℝ → ℝ}
    (hF : Measurable F) (hHF : ∀ g, H g = F (g 0)) {δ E : ℝ}
    (hδ : 0 < δ) (hHb : ∀ g, ‖g‖ ≤ δ → |H g| ≤ E) {c : ℕ → ℝ} {J : ℕ}
    (hM : ∃ C r : ℝ, 0 < r ∧ ∀ s, |s| < r →
      |F s - ∑ j ∈ Finset.range (J + 1), c j * s ^ j| ≤ C * |s| ^ (J + 1))
    (κ : ℝ) : ExpandsThrough (fun N => κ * localMean δ H (mesh N))
      (fun j => κ * (lineMoment j * c j)) J := by
  classical
  have hs := Real.sqrt_pos.mpr pi_pos
  have hE : 0 ≤ E := (abs_nonneg _).trans (hHb 0 (by simpa using hδ.le))
  have hFb (t : ℝ) (ht : |t| ≤ δ) : |F t| ≤ E := by
    have h := hHb (WithLp.toLp 2 fun _ => t) (by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
      exact ht)
    rwa [hHF] at h
  let P : ℝ → ℝ := fun s => ∑ j ∈ Finset.range (J + 1), c j * s ^ j
  let G : ℝ → ℝ := fun s => if |s| ≤ δ then F s else 0
  obtain ⟨C, r, hr, hC⟩ : ∃ C r : ℝ, 0 < r ∧ ∀ s, |s| < r → |F s - P s| ≤ C * |s| ^ (J + 1) := hM
  have hlocal (x : ℝ) : localMean δ H x = (√π)⁻¹ * ∫ t : ℝ, exp (-t ^ 2) * G (x * t) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 1)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding
      fun g : EuclideanSpace ℝ (Fin 1) => exp (-‖g‖ ^ 2) *
        (if ‖x • g‖ ≤ δ then H (x • g) else 0)
    have h2 := (volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
      fun y : Fin 1 → ℝ => exp (-‖WithLp.toLp 2 y‖ ^ 2) *
        (if ‖x • WithLp.toLp 2 y‖ ≤ δ then H (x • WithLp.toLp 2 y) else 0)
    have h3 : (π ^ (((1 : ℕ) : ℝ) / 2))⁻¹ = (√π)⁻¹ := by
      rw [Nat.cast_one, ← Real.sqrt_eq_rpow]
    rw [localMean, h3]
    congr 1
    refine h1.symm.trans (h2.symm.trans ?_)
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have h4 : ‖WithLp.toLp 2 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t)‖ = |t| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
      rfl
    beta_reduce
    rw [norm_smul, h4, sq_abs, Real.norm_eq_abs, ← abs_mul, hHF]
    rfl
  -- the bound on the whole line
  set s₀ := min r δ / 2 with hs₀
  have hrδ := lt_min hr hδ
  have hs0 : 0 < s₀ := by positivity
  have hs1 : s₀ < r := by linarith [min_le_left r δ]
  have hs2 : s₀ ≤ δ := by linarith [min_le_right r δ]
  have hG (s : ℝ) : |G s| ≤ E := by
    simp only [G]
    split_ifs with h
    · exact hFb s h
    · rwa [abs_zero]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ s, |G s - P s| ≤ D * |s| ^ (J + 1) := by
    refine ⟨|C| + (E / s₀ ^ (J + 1) + ∑ j ∈ Finset.range (J + 1), |c j| / s₀ ^ (J + 1 - j)),
      fun s => ?_⟩
    have hsJ : 0 ≤ |s| ^ (J + 1) := pow_nonneg (abs_nonneg s) _
    rcases lt_or_ge |s| s₀ with h | h
    · have h1 : G s = F s := if_pos (h.le.trans hs2)
      rw [h1]
      refine (hC s (h.trans hs1)).trans ?_
      rw [add_mul]
      have h3 := mul_le_mul_of_nonneg_right (le_abs_self C) hsJ
      have h4 : 0 ≤ (E / s₀ ^ (J + 1) + ∑ j ∈ Finset.range (J + 1), |c j| / s₀ ^ (J + 1 - j)) *
        |s| ^ (J + 1) := by positivity
      linarith
    · have h1 : E ≤ E / s₀ ^ (J + 1) * |s| ^ (J + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le h _) hE
      have h2 : |P s| ≤ ∑ j ∈ Finset.range (J + 1),
          |c j| / s₀ ^ (J + 1 - j) * |s| ^ (J + 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hj' : j ≤ J + 1 := (Finset.mem_range.mp hj).le
        rw [abs_mul, abs_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |s| ^ j * s₀ ^ (J + 1 - j) ≤ |s| ^ j * |s| ^ (J + 1 - j) := by gcongr
          _ = |s| ^ (J + 1) := by rw [← pow_add, Nat.add_sub_cancel' hj']
      rw [← Finset.sum_mul] at h2
      have h3 : 0 ≤ |C| * |s| ^ (J + 1) := by positivity
      refine (abs_sub _ _).trans ?_
      rw [add_mul, add_mul]
      linarith [hG s]
  have habs : Integrable fun t : ℝ => exp (-t ^ 2) * |t| ^ (J + 1) := by
    refine (integrable_moment (J + 1)).abs.congr (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [abs_mul, abs_of_pos (exp_pos _), abs_pow]
  refine expandsThrough_of_bound
    (C := |κ| * ((√π)⁻¹ * (D * ∫ t : ℝ, exp (-t ^ 2) * |t| ^ (J + 1)))) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  set x := mesh N
  have hx : 0 < x := mesh_pos hN
  have hPI : Integrable (fun t : ℝ => exp (-t ^ 2) * P (x * t)) ∧
      ∫ t : ℝ, exp (-t ^ 2) * P (x * t) =
        ∑ j ∈ Finset.range (J + 1), c j * x ^ j * ∫ t : ℝ, exp (-t ^ 2) * t ^ j := by
    have h1 (t : ℝ) : exp (-t ^ 2) * P (x * t) = ∑ j ∈ Finset.range (J + 1),
        c j * x ^ j * (exp (-t ^ 2) * t ^ j) := by
      simp only [P]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
    simp only [h1]
    refine ⟨integrable_finsetSum _ fun j _ => (integrable_moment j).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun j _ => (integrable_moment j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hGm : Measurable G := Measurable.ite (measurableSet_le (by fun_prop) measurable_const) hF
    measurable_const
  have hGI : Integrable fun t : ℝ => exp (-t ^ 2) * G (x * t) := by
    refine ((integrable_moment 0).const_mul E).mono'
      (by have := hGm.comp (measurable_const_mul x); fun_prop) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), pow_zero, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hG _) (exp_pos _).le
  have h1 : ∑ j ∈ Finset.range (J + 1), κ * (lineMoment j * c j) * x ^ j =
      κ * ((√π)⁻¹ * ∫ t : ℝ, exp (-t ^ 2) * P (x * t)) := by
    rw [hPI.2, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [lineMoment]; ring
  rw [h1, hlocal, ← mul_sub, ← mul_sub, ← integral_sub hGI hPI.1, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hs), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hs).le)
    (abs_nonneg κ)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (habs.const_mul (D * x ^ (J + 1)))
    (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
  · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    have h2 := hD (x * t)
    rw [abs_mul, abs_of_pos hx, mul_pow] at h2
    calc _ ≤ exp (-t ^ 2) * (D * (x ^ (J + 1) * |t| ^ (J + 1))) :=
          mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = _ := by ring
  · rw [integral_const_mul]
    ring

end HearingTetrahedra.LowContactFormula
