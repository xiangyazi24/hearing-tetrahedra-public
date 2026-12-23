import HearingTetrahedra.HeatPairs.PairSingletonPositivity
import HearingTetrahedra.EdgeHeat.Stieltjes
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The singleton–partition Stieltjes comparison

The angular function here uses `θ = arccos z`, the reflection of the variable of `edgeFunction`.
This file proves its derivative formulas and the exact rational-transform comparison behind
the strict edge-heat separation.  The remaining sections connect the curvature integral, the
Taylor transform, and the comparison of the types `pair true` and `single true`.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open Real Set Filter MeasureTheory
open scoped BigOperators Topology

/-- The angular heat profile with `θ = arccos z`. -/
def pairFunction (z : ℝ) : ℝ := EdgeHeat.edgeFunction (-z)

/-- The shape function `z(F(z)-3π/2)` summed over nonright cosines. -/
def pairShape (z : ℝ) : ℝ := z * (pairFunction z - 3 * π / 2)

/-- The angular profile has the removable value `3π/2` at zero. -/
theorem pairFunction_zero : pairFunction 0 = 3 * π / 2 := by
  simp only [pairFunction, EdgeHeat.edgeFunction, neg_zero, arccos_zero, sin_pi_div_two]
  field_simp [pi_ne_zero]
  ring

/-- The angular slope at zero is five. -/
theorem pairSlope_zero : PairedAreas.edgeSlope 0 = 5 := by
  simp only [PairedAreas.edgeSlope, PairedAreas.arcDifference, PairedAreas.arcSine, arccos_zero,
    sin_pi_div_two, div_one]
  field_simp [pi_ne_zero]
  ring

/-- The four transformed values attached to a partition cosine vector. -/
def transformSum (z : Fin 4 → ℝ) (t : ℝ) : ℝ := ∑ i, z i ^ 3 / (t + z i)

/-- The reciprocal sum appearing in the logarithmic derivative of a product. -/
def reciprocalSum (z : Fin 4 → ℝ) (t : ℝ) : ℝ := ∑ i, 1 / (t + z i)

/-- Polynomial division reduces the cubic transform to a reciprocal sum. -/
theorem transformSum_eq_sub_reciprocalSum {z : Fin 4 → ℝ} {t : ℝ}
    (hne : ∀ i, t + z i ≠ 0) :
    transformSum z t = (∑ i, z i ^ 2 - t * ∑ i, z i + 4 * t ^ 2) -
      t ^ 3 * reciprocalSum z t := by
  unfold transformSum reciprocalSum
  simp only [Fin.sum_univ_four]
  field_simp [hne]
  ring

/-- The singleton product is the product of `t+a`, `t+b`, `t+c`, and `t`. -/
theorem singletonProduct_eq_factor {a b c k v t : ℝ}
    (hk : a + b + c = k) (hv : a * b * c = v) (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    singletonProduct k v t = (t + a) * (t + b) * (t + c) * t := by
  unfold singletonProduct
  rw [← hk, ← hv, ← hn]
  ring

/-- The partition product is the product of the four translated cosine nodes. -/
theorem pairProduct_eq_factor {z : Fin 4 → ℝ} {k d v t : ℝ}
    (h₁ : z 0 + z 1 + z 2 + z 3 = k + d)
    (h₂ : z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3 =
      (k ^ 2 - 1) / 2 + k * d + d ^ 2 / 2)
    (h₃ : z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3 =
      (k + d) * v)
    (h₄ : z 0 * z 1 * z 2 * z 3 = v ^ 2) :
    pairProduct k d v t = ∏ i, (t + z i) := by
  have hd : d = z 0 + z 1 + z 2 + z 3 - k := by linarith
  unfold pairProduct
  rw [← h₂, ← h₃, ← h₄, hd]
  simp only [Fin.prod_univ_four]
  ring

/-- The reciprocal sum for the partition nodes is the logarithmic derivative of
its product polynomial. -/
theorem reciprocalSum_pair {z : Fin 4 → ℝ} {k d v t : ℝ}
    (h₁ : z 0 + z 1 + z 2 + z 3 = k + d)
    (h₂ : z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3 =
      (k ^ 2 - 1) / 2 + k * d + d ^ 2 / 2)
    (h₃ : z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3 =
      (k + d) * v)
    (h₄ : z 0 * z 1 * z 2 * z 3 = v ^ 2)
    (hne : ∀ i, t + z i ≠ 0) :
    reciprocalSum z t = pairProductDeriv k d v t / pairProduct k d v t := by
  have hd : d = z 0 + z 1 + z 2 + z 3 - k := by linarith
  rw [pairProduct_eq_factor h₁ h₂ h₃ h₄]
  simp only [reciprocalSum, Fin.sum_univ_four]
  unfold pairProductDeriv
  have hder : k ^ 2 - 1 + 2 * k * d + d ^ 2 =
      2 * ((k ^ 2 - 1) / 2 + k * d + d ^ 2 / 2) := by ring
  rw [hder, ← h₂, ← h₃, hd]
  simp only [Fin.prod_univ_four]
  field_simp [hne]
  ring

/-- The reciprocal sum for the singleton nodes is the logarithmic derivative of
its product polynomial. -/
theorem reciprocalSum_singleton {a b c k v t : ℝ}
    (hk : a + b + c = k) (hv : a * b * c = v) (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (ha : t + a ≠ 0) (hb : t + b ≠ 0) (hc : t + c ≠ 0) (ht : t ≠ 0) :
    reciprocalSum ![a, b, c, 0] t = singletonProductDeriv k v t / singletonProduct k v t := by
  rw [singletonProduct_eq_factor hk hv hn]
  simp only [reciprocalSum, Fin.sum_univ_four, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_zero]
  unfold singletonProductDeriv
  have hp : k ^ 2 - 1 = 2 * (a * b + a * c + b * c) := by
    rw [← hk, ← hn]
    ring
  rw [hp, ← hk, ← hv]
  field_simp [ha, hb, hc, ht]
  ring

/-- Polynomial division identifies the difference of the two cubic Stieltjes
transforms as the exact comparison numerator divided by the two products. -/
theorem transformSum_sub_transformSum {z : Fin 4 → ℝ} {a b c k d v t : ℝ}
    (ht : 1 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hz : ∀ i, 0 ≤ z i)
    (hk : a + b + c = k) (hv : a * b * c = v) (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (h₁ : z 0 + z 1 + z 2 + z 3 = k + d)
    (h₂ : z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3 =
      (k ^ 2 - 1) / 2 + k * d + d ^ 2 / 2)
    (h₃ : z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3 =
      (k + d) * v)
    (h₄ : z 0 * z 1 * z 2 * z 3 = v ^ 2) :
    transformSum z t - transformSum ![a, b, c, 0] t =
      t * rawComparisonNumerator k d v t / (singletonProduct k v t * pairProduct k d v t) := by
  have hX : singletonProduct k v t ≠ 0 := by
    have hp : 0 < singletonProduct k v t := by
      rw [singletonProduct_eq_factor hk hv hn]
      positivity
    exact hp.ne'
  have hY : pairProduct k d v t ≠ 0 := by
    rw [pairProduct_eq_factor h₁ h₂ h₃ h₄]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact (by have := hz i; positivity : t + z i ≠ 0)
  have hneZ : ∀ i, t + z i ≠ 0 := fun i => by have := hz i; positivity
  have hneS : ∀ i, t + ![a, b, c, 0] i ≠ 0 := by
    intro i
    fin_cases i
    · change t + a ≠ 0
      positivity
    · change t + b ≠ 0
      positivity
    · change t + c ≠ 0
      positivity
    · change t + 0 ≠ 0
      positivity
  have hsumZ : ∑ i, z i = k + d := by
    simpa only [Fin.sum_univ_four] using h₁
  have hsqZ : ∑ i, z i ^ 2 =
      (k + d) ^ 2 - 2 * ((k ^ 2 - 1) / 2 + k * d + d ^ 2 / 2) := by
    have he : (∑ i, z i ^ 2) = (z 0 + z 1 + z 2 + z 3) ^ 2 -
        2 * (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [he, h₁, h₂]
  have hsumS : ∑ i, ![a, b, c, 0] i = k := by
    simpa only [Fin.sum_univ_four, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_zero] using hk
  have hsqS : ∑ i, ![a, b, c, 0] i ^ 2 = 1 := by
    simpa only [Fin.sum_univ_four, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] using hn
  have hA : (∑ i, z i ^ 2 - t * ∑ i, z i + 4 * t ^ 2) -
      (∑ i, ![a, b, c, 0] i ^ 2 - t * ∑ i, ![a, b, c, 0] i + 4 * t ^ 2) = -t * d := by
    rw [hsumZ, hsqZ, hsumS, hsqS]
    ring
  rw [transformSum_eq_sub_reciprocalSum hneZ, transformSum_eq_sub_reciprocalSum hneS,
    reciprocalSum_pair h₁ h₂ h₃ h₄ hneZ,
    reciprocalSum_singleton hk hv hn (by positivity) (by positivity) (by positivity) (by positivity)]
  have hdiff : (∑ i, z i ^ 2 - t * ∑ i, z i + 4 * t ^ 2) -
      t ^ 3 * (pairProductDeriv k d v t / pairProduct k d v t) -
      ((∑ i, ![a, b, c, 0] i ^ 2 - t * ∑ i, ![a, b, c, 0] i + 4 * t ^ 2) -
        t ^ 3 * (singletonProductDeriv k v t / singletonProduct k v t)) =
      -t * d - t ^ 3 * (pairProductDeriv k d v t / pairProduct k d v t -
        singletonProductDeriv k v t / singletonProduct k v t) := by
    linear_combination hA
  rw [hdiff]
  unfold rawComparisonNumerator
  field_simp [hX, hY]
  ring

/-- The partition's cubic Stieltjes transform strictly exceeds the singleton's
throughout the physical parameter box. -/
theorem transformSum_sub_pos {z : Fin 4 → ℝ} {a b c k d v t : ℝ}
    (hk₀ : 1 < k) (hk₁ : k < 7 / 4) (hd₀ : 0 < d) (hd₁ : d < 1 / 5)
    (hv : v = d * (2 + 2 * k + d) / 4) (ht : 1 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hz : ∀ i, 0 ≤ z i)
    (hk : a + b + c = k) (hvc : a * b * c = v) (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (h₁ : z 0 + z 1 + z 2 + z 3 = k + d)
    (h₂ : z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3 =
      (k ^ 2 - 1) / 2 + k * d + d ^ 2 / 2)
    (h₃ : z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3 =
      (k + d) * v)
    (h₄ : z 0 * z 1 * z 2 * z 3 = v ^ 2) :
    0 < transformSum z t - transformSum ![a, b, c, 0] t := by
  rw [transformSum_sub_transformSum ht ha hb hc hz hk hvc hn h₁ h₂ h₃ h₄]
  have hN := rawComparisonNumerator_pos hk₀ hk₁ hd₀ hd₁ hv ht
  have hX : 0 < singletonProduct k v t := by
    rw [singletonProduct_eq_factor hk hvc hn]
    positivity
  have hY : 0 < pairProduct k d v t := by
    rw [pairProduct_eq_factor h₁ h₂ h₃ h₄]
    apply Finset.prod_pos
    intro i _
    have := hz i
    positivity
  exact div_pos (mul_pos (lt_of_lt_of_le zero_lt_one ht) hN) (mul_pos hX hY)

end HearingTetrahedra.HeatPairs
