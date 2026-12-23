import HearingTetrahedra.Wave.HalfSeries
import HearingTetrahedra.Wave.FirstArrival.FiniteExpansion
import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Symbols without half-integer coefficients

Rapidly decaying functions and polynomials have complete expansions whose selected half-integer
coefficients all vanish.
-/

noncomputable section

open Filter
open scoped Topology
open HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- Rapid decay is preserved by addition. -/
theorem RapidDecay.add {f g : ℝ → ℂ} (hf : RapidDecay f) (hg : RapidDecay g) :
    RapidDecay (fun k => f k + g k) := by
  intro N
  obtain ⟨C, hC⟩ := hf N
  obtain ⟨D, hD⟩ := hg N
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with k h1 h2
  rw [add_div]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Rapid decay is preserved by finite sums. -/
theorem RapidDecay.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, RapidDecay (f i)) : RapidDecay (fun k => ∑ i ∈ s, f i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun N => ⟨0, .of_forall fun k => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Multiplication by a unimodular oscillation preserves rapid decay. -/
theorem RapidDecay.demodulate {f : ℝ → ℂ} (h : RapidDecay f) (L : ℝ) :
    RapidDecay (fun k => Complex.exp (-(Complex.I * ((k * L : ℝ) : ℂ))) * f k) := by
  intro N
  obtain ⟨C, hC⟩ := h N
  refine ⟨C, ?_⟩
  filter_upwards [hC] with k hk
  have he : ‖Complex.exp (-(Complex.I * ((k * L : ℝ) : ℂ)))‖ = 1 := by
    rw [show -(Complex.I * ((k * L : ℝ) : ℂ)) = ((-(k * L) : ℝ) : ℂ) * Complex.I by
      push_cast
      ring, Complex.norm_exp_ofReal_mul_I]
  rwa [norm_mul, he, one_mul]

private theorem residual_zero_coeffs (f : ℝ → ℂ) (j : ℕ) (k : ℝ) :
    halfResidualFrom 0 f 0 j k = (Real.sqrt k : ℂ) ^ j * f k := by
  induction j with
  | zero => simp [halfResidualFrom]
  | succ j ih =>
    simp only [halfResidualFrom, ih, Pi.zero_apply, sub_zero, pow_succ']
    exact (mul_assoc _ _ _).symm

/-- A rapidly decaying function has zero selected coefficients. -/
theorem RapidDecay.selected {f : ℝ → ℂ} (h : RapidDecay f) : SelectedExpansion f 0 := by
  refine ⟨0, 0, by simp, by simp, fun m j _ => ?_⟩
  obtain ⟨C, hC⟩ := h (j + 1)
  change Tendsto (halfResidualFrom 0 f 0 j) atTop (𝓝 (0 : ℂ))
  apply squeeze_zero_norm' (a := fun k : ℝ => C * k⁻¹)
  · filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with k hk hk1
    have kp : 0 < k := lt_of_lt_of_le zero_lt_one hk1
    have hs : Real.sqrt k ≤ k := Real.sqrt_le_iff.mpr ⟨kp.le, by nlinarith⟩
    rw [residual_zero_coeffs, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg k)]
    calc
      Real.sqrt k ^ j * ‖f k‖ ≤ k ^ j * (C / k ^ (j + 1)) :=
        mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg k) hs j) hk (norm_nonneg _) (by positivity)
      _ = C * k⁻¹ := by
        rw [pow_succ]
        field_simp
  · simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))

private theorem selected_monomial (n : ℕ) (a : ℂ) :
    SelectedExpansion (fun k : ℝ => a * (k : ℂ) ^ n) 0 := by
  let d : ℕ → ℂ := fun j => if j = 0 then a else 0
  have hr (j : ℕ) : halfResidualFrom (2 * n) (fun k : ℝ => a * (k : ℂ) ^ n) d j
      =ᶠ[atTop] fun _ => d j := by
    induction j with
    | zero =>
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
      have h1 : (k ^ (-((2 * n : ℕ) : ℝ) / 2) : ℝ) = (k ^ n)⁻¹ := by
        rw [show -((2 * n : ℕ) : ℝ) / 2 = -(n : ℝ) by push_cast; ring,
          Real.rpow_neg hk.le, Real.rpow_natCast]
      have h2 : (k : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hk.ne')
      simp only [halfResidualFrom, d, if_true]
      rw [h1]
      push_cast
      field_simp
    | succ j ih =>
      filter_upwards [ih] with k hk
      simp only [halfResidualFrom, hk, sub_self, mul_zero, d, Nat.succ_ne_zero, if_false]
  refine ⟨2 * n, d, fun h => ?_, fun j => ?_, fun m j _ => ?_⟩
  · simp only [d]
    rw [if_neg (by omega)]
  · simp only [d, Pi.zero_apply]
    rw [if_neg (by omega)]
  · exact tendsto_const_nhds.congr' (hr j).symm

/-- A polynomial has zero selected coefficients. -/
theorem selectedExpansion_polynomial (p : Polynomial ℂ) :
    SelectedExpansion (fun k : ℝ => p.eval (k : ℂ)) 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval_add, Pi.zero_def] using hp.add hq
  | monomial n a => simpa only [Polynomial.eval_monomial] using selected_monomial n a

/-- Selected expansions add over finite sums. -/
theorem selectedExpansion_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {c : ι → ℕ → ℂ}
    (h : ∀ i ∈ s, SelectedExpansion (f i) (c i)) :
    SelectedExpansion (fun k => ∑ i ∈ s, f i k) (fun j => ∑ i ∈ s, c i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : RapidDecay (fun _ : ℝ => (0 : ℂ)) := fun N => ⟨0, .of_forall fun k => by simp⟩
    simpa only [Finset.sum_empty] using! h0.selected
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end HearingTetrahedra.Wave.PeriodicTrace
