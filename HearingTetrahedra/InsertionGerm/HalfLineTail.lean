import HearingTetrahedra.InsertionGerm.SummandPair
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Truncation of the half-line of Gaussian summands

The Gaussian summands over a half-line decay fast enough that the sum over a long initial segment
differs from the complete sum by a Gaussian tail, with a growth in the displacement that an
exponential moment absorbs.
-/

noncomputable section

open Filter Finset MeasureTheory
open scoped Topology

namespace HearingTetrahedra.InsertionGerm

/-- One summand is bounded by a Gaussian in its index. -/
theorem nearGauss_le {P ℓ t x A : ℝ} (hP : 0 ≤ P) (ht0 : 0 ≤ t) (hPt : P * t ^ 2 ≤ 1 / 2)
    (hℓ : 0 < ℓ) (hA : 0 ≤ A) {s : ℝ} (hs : A ≤ s) :
    nearGauss P (ℓ * s - x) t ≤
      2 * t * (Real.exp (x ^ 2 * t ^ 2) * Real.exp (-((t * ℓ * A) ^ 2 / 2))) := by
  obtain ⟨h0, h1⟩ := scaledMesh_le ht0 hPt
  have h2 : t ≤ scaledMesh P t := by
    have h3 : 0 ≤ P * t ^ 2 := by positivity
    rw [scaledMesh]
    refine le_mul_of_one_le_right ht0 (one_le_inv_iff₀.mpr
      ⟨Real.sqrt_pos.mpr (by linarith), Real.sqrt_le_one.mpr (by linarith)⟩)
  rw [nearGauss, ← Real.exp_add]
  refine mul_le_mul h1 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  have h4 : t ^ 2 ≤ scaledMesh P t ^ 2 := pow_le_pow_left₀ ht0 h2 2
  have h5 : t ^ 2 * (ℓ * s - x) ^ 2 ≤ (scaledMesh P t * (ℓ * s - x)) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  have h6 : (ℓ * A) ^ 2 ≤ (ℓ * s) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs hℓ.le) 2
  have h7 : (ℓ * A) ^ 2 / 2 - x ^ 2 ≤ (ℓ * s - x) ^ 2 := by
    nlinarith [sq_nonneg (ℓ * s - 2 * x)]
  have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg t)
  nlinarith

/-- A Gaussian is bounded by the inverse square. -/
theorem exp_neg_sq_le_inv {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    Real.exp (-(κ * ((j : ℝ) + 1) ^ 2)) ≤ κ⁻¹ * (((j : ℝ) + 1) ^ 2)⁻¹ := by
  have h1 : 0 < κ * ((j : ℝ) + 1) ^ 2 := by positivity
  rw [Real.exp_neg, ← mul_inv]
  exact inv_anti₀ h1 (by linarith [Real.add_one_le_exp (κ * ((j : ℝ) + 1) ^ 2)])

/-- The sum of the inverse squares. -/
def inverseSquares : ℝ := ∑' j : ℕ, (((j : ℝ) + 1) ^ 2)⁻¹

/-- The inverse squares are summable. -/
theorem summable_inverseSquares : Summable fun j : ℕ => (((j : ℝ) + 1) ^ 2)⁻¹ := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  simpa using h

/-- The sum of the inverse squares is nonnegative. -/
theorem inverseSquares_nonneg : 0 ≤ inverseSquares := tsum_nonneg fun _ => by positivity

/-- **Tails of the Gaussian summands.** -/
theorem summable_nearGauss {P ℓ t x κ : ℝ} (hP : 0 ≤ P) (ht0 : 0 < t) (hPt : P * t ^ 2 ≤ 1 / 2)
    (hℓ : 0 < ℓ) {s : ℕ → ℝ} (hs : ∀ j : ℕ, (j : ℝ) + 1 ≤ s j) {L : ℝ} (hL : 0 ≤ L)
    (hL' : ∀ j : ℕ, L ≤ t * s j) (hκ : κ = t ^ 2 * ℓ ^ 2 / 4) :
    Summable (fun j : ℕ => nearGauss P (ℓ * s j - x) t) ∧
      |∑' j, nearGauss P (ℓ * s j - x) t| ≤ 2 * t * (Real.exp (x ^ 2 * t ^ 2) *
        (Real.exp (-(ℓ ^ 2 / 4 * L ^ 2)) * (κ⁻¹ * inverseSquares))) := by
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  set D := 2 * t * (Real.exp (x ^ 2 * t ^ 2) * (Real.exp (-(ℓ ^ 2 / 4 * L ^ 2)) * κ⁻¹)) with hD
  have h0 (j : ℕ) : 0 ≤ nearGauss P (ℓ * s j - x) t :=
    mul_nonneg (scaledMesh_le ht0.le hPt).1 (Real.exp_pos _).le
  have h1 (j : ℕ) : nearGauss P (ℓ * s j - x) t ≤ D * (((j : ℝ) + 1) ^ 2)⁻¹ := by
    have hsj : 0 ≤ s j := le_trans (by positivity) (hs j)
    refine (nearGauss_le hP ht0.le hPt hℓ hsj le_rfl).trans ?_
    have h2 : Real.exp (-((t * ℓ * s j) ^ 2 / 2)) ≤
        Real.exp (-(ℓ ^ 2 / 4 * L ^ 2)) * Real.exp (-(κ * ((j : ℝ) + 1) ^ 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp, hκ]
      have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL (hL' j) 2) (sq_nonneg ℓ)
      have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hs j) 2)
        (by positivity : 0 ≤ t ^ 2 * ℓ ^ 2)
      nlinarith
    rw [hD]
    calc _ ≤ 2 * t * (Real.exp (x ^ 2 * t ^ 2) * (Real.exp (-(ℓ ^ 2 / 4 * L ^ 2)) *
          (κ⁻¹ * (((j : ℝ) + 1) ^ 2)⁻¹))) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left (exp_neg_sq_le_inv hκ0 j) (Real.exp_pos _).le)
      _ = _ := by ring
  have h2 := summable_inverseSquares.mul_left D
  have h3 : Summable fun j => nearGauss P (ℓ * s j - x) t := h2.of_nonneg_of_le h0 h1
  refine ⟨h3, ?_⟩
  rw [abs_of_nonneg (tsum_nonneg h0)]
  refine (h3.tsum_le_tsum h1 h2).trans (le_of_eq ?_)
  rw [tsum_mul_left, ← inverseSquares, hD]
  ring

/-- **Truncation of the sum over a half-line.** -/
theorem farGauss_sub_sum_le {P ℓ t x : ℝ} (hP : 0 ≤ P) (ht0 : 0 < t) (hPt : P * t ^ 2 ≤ 1 / 2)
    (hℓ : 0 < ℓ) {A : ℝ} (hA : 1 ≤ A) {L : ℝ} (hL : 0 ≤ L) {T : ℕ} (hT : L ≤ t * T) :
    |∑ j ∈ range T, nearGauss P (ℓ * (A + j) - x) t - farGauss ℓ P (A - x / ℓ) t| ≤
      8 * inverseSquares / (ℓ ^ 2 * t) *
        (Real.exp (-(ℓ ^ 2 / 4 * L ^ 2)) * Real.exp (x ^ 2 * t ^ 2)) := by
  have h1 := (summable_nearGauss (x := x) (s := fun j : ℕ => A + (j : ℝ)) hP ht0 hPt hℓ
    (fun j => by linarith) le_rfl (fun j => by positivity) rfl).1
  have h2 := (summable_nearGauss (x := x) (s := fun j : ℕ => A + ((j + T : ℕ) : ℝ)) hP ht0 hPt hℓ
    (fun j => by push_cast; linarith [T.cast_nonneg (α := ℝ)]) hL (fun j => by
      refine hT.trans (mul_le_mul_of_nonneg_left ?_ ht0.le)
      push_cast
      linarith [j.cast_nonneg (α := ℝ)]) rfl).2
  have h3 : farGauss ℓ P (A - x / ℓ) t = ∑' j : ℕ, nearGauss P (ℓ * (A + j) - x) t := by
    rw [farGauss]
    refine tsum_congr fun j => ?_
    congr 1
    field_simp
    ring
  rw [h3, ← h1.sum_add_tsum_nat_add T, sub_add_cancel_left, abs_neg]
  refine h2.trans (le_of_eq ?_)
  field_simp
  ring

/-- The sum over a half-line depends measurably on the displacement. -/
theorem measurable_farGauss {P ℓ t A : ℝ} (hP : 0 ≤ P) (ht0 : 0 < t) (hPt : P * t ^ 2 ≤ 1 / 2)
    (hℓ : 0 < ℓ) (hA : 1 ≤ A) : Measurable fun x => farGauss ℓ P (A - x / ℓ) t := by
  refine measurable_of_tendsto_metrizable (f := fun T x => ∑ j ∈ range T,
    nearGauss P (ℓ * (A + j) - x) t) (fun T => ?_) (tendsto_pi_nhds.mpr fun x => ?_)
  · unfold nearGauss
    fun_prop
  · have h1 := (summable_nearGauss (x := x) (s := fun j : ℕ => A + (j : ℝ)) hP ht0 hPt hℓ
      (fun j => by linarith) le_rfl (fun j => by positivity) rfl).1
    have h3 : farGauss ℓ P (A - x / ℓ) t = ∑' j : ℕ, nearGauss P (ℓ * (A + j) - x) t := by
      rw [farGauss]
      refine tsum_congr fun j => ?_
      congr 1
      field_simp
      ring
    rw [h3]
    exact h1.hasSum.tendsto_sum_nat

end HearingTetrahedra.InsertionGerm
