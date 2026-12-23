import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-!
# A root on a period

A step that is constant at either end gives a compactly supported root
cutoff. Its translates sum to one, and it integrates a periodic function
over exactly one period.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

namespace HearingTetrahedra.Wave.OrbitCover

/-- A smooth step with two constant tails. -/
structure StepProfile where
  value : ℝ → ℝ
  left : ℝ
  right : ℝ
  smooth : ContDiff ℝ ∞ value
  zero : ∀ x ≤ left, value x = 0
  one : ∀ x, right ≤ x → value x = 1

/-- The difference of a step and its translate by one period. -/
def rootCut (H : StepProfile) (L : ℝ) (x : ℝ) : ℝ :=
  H.value (x + L) - H.value x

/-- On the left constant tail the root cutoff vanishes. -/
theorem rootCut_zero_left (H : StepProfile) {L x : ℝ} (hL : 0 ≤ L)
    (hx : x + L ≤ H.left) : rootCut H L x = 0 := by
  unfold rootCut
  rw [H.zero _ hx, H.zero _ (by linarith), sub_self]

/-- On the right constant tail the root cutoff vanishes. -/
theorem rootCut_zero_right (H : StepProfile) {L x : ℝ} (hL : 0 ≤ L)
    (hx : H.right ≤ x) : rootCut H L x = 0 := by
  unfold rootCut
  rw [H.one _ (by linarith), H.one _ hx, sub_self]

/-- A finite block of integer translates. -/
def translateBlock (N : ℕ) : Finset ℤ :=
  (Finset.range (2 * N)).map
    ⟨fun k : ℕ => (k : ℤ) - (N : ℤ), fun i j hij => by
      change (i : ℤ) - (N : ℤ) = (j : ℤ) - (N : ℤ) at hij
      omega⟩

/-- Membership in the finite block is the half-open interval from -N to N. -/
theorem mem_translateBlock {N : ℕ} {r : ℤ} :
    r ∈ translateBlock N ↔ -(N : ℤ) ≤ r ∧ r < (N : ℤ) := by
  unfold translateBlock
  constructor
  · intro h
    obtain ⟨k, hk, hk'⟩ := Finset.mem_map.mp h
    have hk0 := Finset.mem_range.mp hk
    change (k : ℤ) - (N : ℤ) = r at hk'
    omega
  · rintro ⟨hl, hu⟩
    refine Finset.mem_map.mpr ⟨(r + (N : ℤ)).toNat, ?_, ?_⟩
    · apply Finset.mem_range.mpr
      omega
    · change ((r + (N : ℤ)).toNat : ℤ) - (N : ℤ) = r
      omega

/-- Rewrite a sum over a block as a sum over natural indices. -/
theorem sum_translateBlock (N : ℕ) (f : ℤ → ℝ) :
    (∑ r ∈ translateBlock N, f r) =
      ∑ k ∈ Finset.range (2 * N), f ((k : ℤ) - (N : ℤ)) := by
  exact Finset.sum_map _ _ _

/-- The sum of consecutive differences is its two endpoint values. -/
theorem sum_consecutive_differences (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f (k + 1) - f k)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- A positive period can be multiplied past any given bound. -/
theorem exists_large_multiple {L : ℝ} (hL : 0 < L) (R : ℝ) :
    ∃ N : ℕ, R < (N : ℝ) * L := by
  obtain ⟨N, hN⟩ := exists_nat_gt (R / L)
  exact ⟨N, (div_lt_iff₀ hL).mp hN⟩

/-- The translates of the root cutoff sum exactly to one. -/
theorem tsum_rootCut (H : StepProfile) {L : ℝ} (hL : 0 < L) (S : ℝ) :
    (∑' r : ℤ, rootCut H L (S + (r : ℝ) * L)) = 1 := by
  obtain ⟨N, hN⟩ :=
    exists_large_multiple hL (|S| + |H.left| + |H.right| + L + 1)
  have hl : S - (N : ℝ) * L + L ≤ H.left := by
    linarith [le_abs_self S, neg_abs_le H.left, abs_nonneg H.right]
  have hr : H.right ≤ S + (N : ℝ) * L := by
    linarith [neg_abs_le S, le_abs_self H.right, abs_nonneg H.left]
  have hz : ∀ r ∉ translateBlock N, rootCut H L (S + (r : ℝ) * L) = 0 := by
    intro r h
    have hn : ¬ (-(N : ℤ) ≤ r ∧ r < (N : ℤ)) := by
      simpa only [mem_translateBlock] using h
    by_cases h₁ : r < -(N : ℤ)
    · have h₂ : (r : ℝ) ≤ -(N : ℝ) := by exact_mod_cast h₁.le
      apply rootCut_zero_left H hL.le
      have hm := mul_le_mul_of_nonneg_right h₂ hL.le
      linarith
    · have h₂ : (N : ℤ) ≤ r := le_of_not_gt fun h2 => hn ⟨le_of_not_gt h₁, h2⟩
      have h₃ : (N : ℝ) ≤ (r : ℝ) := by exact_mod_cast h₂
      apply rootCut_zero_right H hL.le
      have hm := mul_le_mul_of_nonneg_right h₃ hL.le
      linarith
  rw [tsum_eq_sum (s := translateBlock N) hz, sum_translateBlock]
  let F : ℕ → ℝ := fun k => H.value (S + ((k : ℝ) - (N : ℝ)) * L)
  have he : ∀ k : ℕ,
      rootCut H L (S + (((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * L) =
        F (k + 1) - F k := by
    intro k
    unfold rootCut F
    push_cast
    congr 1
    congr 1
    ring
  simp_rw [he]
  rw [sum_consecutive_differences]
  have hF₁ : F (2 * N) = 1 := by
    unfold F
    apply H.one
    push_cast
    linarith
  have hF₀ : F 0 = 0 := by
    unfold F
    apply H.zero
    push_cast
    linarith
  rw [hF₁, hF₀, sub_zero]

end HearingTetrahedra.Wave.OrbitCover
