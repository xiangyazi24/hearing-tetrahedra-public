import HearingTetrahedra.Wave.ForbiddenTrace.CutBox.ContactCells
import HearingTetrahedra.Wave.ContactMesh.CyclicGrid

/-!
# Retained marks inside a sampled tuple

Inserting a mark splits one delay and leaves every other mark at its old
cumulative time.  A sampling therefore has a retained index map which
preserves positions, cumulative times, and the total period.
-/

noncomputable section

namespace HearingTetrahedra.Wave.ContactMesh

open TetraGram FourFacePaths
open PeriodicTrace ImageEvaluation
open ForbiddenTrace.CutBox
open Set
open scoped BigOperators

/-- The cumulative-time functions used for marked points and retained packets agree. -/
theorem retainedTime_eq_markTime {m : ℕ} (s : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    retainedTime s j = markTime s j :=
  Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- Sampling preserves the total delay. -/
theorem Samples.sum_delays {m n : ℕ} {y : MarkedPoint m} {z : MarkedPoint n}
    (h : Samples y n z) : ∑ i, z.2 i = ∑ i, y.2 i := by
  induction h with
  | refl => rfl
  | @step n z i h ih =>
      rw [← ih]
      exact (sum_joinDelay i z.2).symm

/-- A sampling retains an index for every original mark, with the same position
and cumulative time. -/
theorem Samples.exists_retained_indices {m n : ℕ} {y : MarkedPoint m} {z : MarkedPoint n}
    (h : Samples y n z) :
    ∃ r : Fin (m + 1) → Fin (n + 1),
      (∀ j, z.1 (r j) = y.1 j) ∧
      ∀ j, retainedTime z.2 (r j) = retainedTime y.2 j := by
  induction h with
  | refl =>
      refine ⟨id, fun _ => rfl, fun _ => rfl⟩
  | @step n z i h ih =>
      obtain ⟨r, hpos, htime⟩ := ih
      refine ⟨fun j => i.succ.succAbove (r j), fun j => hpos j, fun j => ?_⟩
      simp only [retainedTime_eq_markTime] at htime ⊢
      rw [← markTime_joinDelay]
      exact htime j

end HearingTetrahedra.Wave.ContactMesh
