import HearingTetrahedra.BridgeGerm.ExponentTaylor
import HearingTetrahedra.InsertionGerm.HalfLinePair

/-!
# Averages of expansions

An expansion with an error controlled by an exponential moment can be averaged against a weight.
The powers and exponentials which occur in the expansions of the one-dimensional sums are absorbed
by the exponential moment, with a constant that is polynomial in the length of the path.
-/

noncomputable section

open Finset MeasureTheory
open scoped Nat

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm

/-- **Absorption of powers and exponentials.** -/
theorem growth_mul_exp_le (k : ℕ) {P B D u x s q : ℝ} (hP : 1 ≤ P) (hu : 0 ≤ u)
    (huP : 1 + u ≤ B * P) (hD : 0 ≤ D) (hxP : x * P ≤ D) (hs : s ^ 2 ≤ P / 2 * q) :
    (1 + u + |s|) ^ k * Real.exp (x * (u + |s|)) ≤
      k ! * Real.exp ((1 + D) * B + 3 / 2 * (1 + D) ^ 2) * P ^ k * Real.exp (q / 6) := by
  have hP0 : 0 < P := by linarith
  set z := 1 + u + |s| with hz
  have hz0 : 0 ≤ z := by positivity
  have h1 : z ^ k ≤ k ! * P ^ k * Real.exp (z / P) := by
    have h2 := Real.pow_div_factorial_le_exp (z / P) (by positivity) k
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h2
    linarith
  have h3 : x ≤ D / P := (le_div_iff₀ hP0).mpr hxP
  have h4 : z / P + x * (u + |s|) ≤ (1 + D) * B + 3 / 2 * (1 + D) ^ 2 + q / 6 := by
    have h5 : z / P + x * (u + |s|) ≤ (1 + D) * (z / P) := by
      have h6 : x * (u + |s|) ≤ D / P * z :=
        mul_le_mul h3 (by linarith) (by positivity) (by positivity)
      calc _ ≤ z / P + D / P * z := by linarith
        _ = _ := by ring
    refine h5.trans ?_
    have h7 : z / P ≤ B + |s| / P := by
      rw [hz, add_div]
      have : (1 + u) / P ≤ B := (div_le_iff₀ hP0).mpr huP
      linarith
    have h8 : (1 + D) * (|s| / P) ≤ 3 / 2 * (1 + D) ^ 2 + q / 12 := by
      have h9 : (1 + D) * |s| ≤ s ^ 2 / 6 + 3 / 2 * (1 + D) ^ 2 := by
        rw [← sq_abs s]
        nlinarith [sq_nonneg (|s| - 3 * (1 + D))]
      have h10 : 3 / 2 * (1 + D) ^ 2 ≤ 3 / 2 * (1 + D) ^ 2 * P :=
        le_mul_of_one_le_right (by positivity) hP
      rw [← mul_div_assoc, div_le_iff₀ hP0]
      nlinarith
    have hq : 0 ≤ q := by
      by_contra h
      have : P / 2 * q < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.mp h)
      linarith [sq_nonneg s]
    nlinarith [mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ 1 + D)]
  calc z ^ k * Real.exp (x * (u + |s|)) ≤
        k ! * P ^ k * Real.exp (z / P) * Real.exp (x * (u + |s|)) := by gcongr
    _ = k ! * P ^ k * Real.exp (z / P + x * (u + |s|)) := by rw [Real.exp_add]; ring
    _ ≤ k ! * P ^ k * Real.exp ((1 + D) * B + 3 / 2 * (1 + D) ^ 2 + q / 6) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {D : ℕ} {C : ℝ}

/-- **Averages of expansions.** -/
theorem abs_mean_sub_le (W : WeightData μ D C) {ι : Type*} (s : Finset ι) {f : Ω → ℝ}
    {κ : ι → Ω → ℝ} (c : ι → ℝ) (hf : Measurable f) (hκ : ∀ i ∈ s, Measurable (κ i)) {A A' : ℝ}
    (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (h1 : ∀ i ∈ s, ∀ ω, |κ i ω| ≤ A' * Real.exp (∑ c, W.vec ω c ^ 2 / 6))
    (h2 : ∀ ω, |f ω - ∑ i ∈ s, c i * κ i ω| ≤ A * Real.exp (∑ c, W.vec ω c ^ 2 / 6)) :
    |∫ ω, W.weight ω * f ω ∂μ - ∑ i ∈ s, c i * ∫ ω, W.weight ω * κ i ω ∂μ| ≤ A * C := by
  have h3 (i) (hi : i ∈ s) := (W.integrable_mul (hκ i hi) hA' (h1 i hi)).1
  have hsm : Measurable fun ω => ∑ i ∈ s, c i * κ i ω :=
    Finset.measurable_fun_sum _ fun i hi => (hκ i hi).const_mul _
  obtain ⟨h4, h5⟩ := W.integrable_mul (hf.sub hsm) hA h2
  have h6 : Integrable (fun ω => ∑ i ∈ s, c i * (W.weight ω * κ i ω)) μ :=
    integrable_finsetSum _ fun i hi => (h3 i hi).const_mul _
  have h7 : Integrable (fun ω => W.weight ω * f ω) μ := by
    refine (h4.add h6).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, mul_sub, mul_sum]
    rw [sub_add, sub_eq_self, sub_eq_zero]
    exact sum_congr rfl fun i _ => by ring
  have h8 : ∫ ω, W.weight ω * f ω ∂μ - ∑ i ∈ s, c i * ∫ ω, W.weight ω * κ i ω ∂μ =
      ∫ ω, W.weight ω * (f ω - ∑ i ∈ s, c i * κ i ω) ∂μ := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i hi => (h3 i hi).const_mul _, ← integral_sub h7 h6]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [mul_sub, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [h8]
  exact h5

/-- The coefficients of one summand are measurable in the displacement. -/
@[fun_prop]
theorem measurable_nearCoeff (M : ℕ) (P : ℝ) (k : ℕ) : Measurable fun y => nearCoeff M P y k := by
  unfold nearCoeff quadCoeff
  refine Finset.measurable_fun_sum _ fun p _ => Measurable.const_mul ?_ _
  beta_reduce
  split_ifs
  · exact measurable_const
  · fun_prop

/-- The coefficients of a half-line are measurable in the shift. -/
@[fun_prop]
theorem measurable_farCoeff (M : ℕ) (ℓ P : ℝ) (k : ℕ) :
    Measurable fun s => farCoeff M ℓ P s k := by
  unfold farCoeff quadCoeff
  refine Finset.measurable_fun_sum _ fun p _ => Measurable.const_mul (Measurable.const_mul
    (Measurable.const_mul (Measurable.div_const ?_ _) _) _) _
  exact (Polynomial.continuous _).measurable

/-- One exponential summand is measurable in the displacement. -/
@[fun_prop]
theorem measurable_nearExp (P l : ℝ) : Measurable fun y => nearExp P y l := by
  unfold nearExp
  fun_prop

/-- The exponential sum over a half-line is a geometric series. -/
theorem hasSum_farExp {ℓ l : ℝ} (hℓ : 0 < ℓ) (hl : 0 < l) (P s : ℝ) :
    HasSum (fun g : ℕ => nearExp P (ℓ * (g + s)) l)
      (Real.exp (-(P * l ^ 2)) * Real.exp (-(2 * l * (ℓ * s))) *
        (1 - Real.exp (-(2 * l * ℓ)))⁻¹) := by
  have h1 : Real.exp (-(2 * l * ℓ)) < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < 2 * l * ℓ := by positivity
    linarith)
  have h2 := (hasSum_geometric_of_lt_one (Real.exp_pos _).le h1).mul_left
    (Real.exp (-(P * l ^ 2)) * Real.exp (-(2 * l * (ℓ * s))))
  refine h2.congr_fun fun g => ?_
  rw [nearExp, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The value of the exponential sum over a half-line. -/
theorem farExp_eq {ℓ l : ℝ} (hℓ : 0 < ℓ) (hl : 0 < l) (P s : ℝ) :
    farExp ℓ P s l = Real.exp (-(P * l ^ 2)) * Real.exp (-(2 * l * (ℓ * s))) *
      (1 - Real.exp (-(2 * l * ℓ)))⁻¹ := (hasSum_farExp hℓ hl P s).tsum_eq

/-- The exponential sum over a half-line is measurable in the shift. -/
theorem measurable_farExp {ℓ l : ℝ} (hℓ : 0 < ℓ) (hl : 0 < l) (P : ℝ) :
    Measurable fun s => farExp ℓ P s l := by
  simp only [farExp_eq hℓ hl]
  fun_prop

end HearingTetrahedra.InsertionGerm
