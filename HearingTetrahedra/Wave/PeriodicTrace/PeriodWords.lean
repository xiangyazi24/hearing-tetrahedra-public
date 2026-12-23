import HearingTetrahedra.Wave.PeriodicTrace.PeriodIsolation

/-!
# Finite contact words and the period spectrum

A finite-letter word model with a uniform length bound on each bounded period interval has a
finite period spectrum there.  The letters may include open faces, open edges and vertices;
repeated words and multiple periods of one ray are allowed.
-/

noncomputable section

namespace HearingTetrahedra.Wave.PeriodicTrace

open Filter Set
open scoped Topology
open TetraGram

/-- Lists over a finite alphabet with at most `N` letters. -/
def BoundedWords (α : Type*) (N : ℕ) : Set (List α) := {w | w.length ≤ N}

/-- Words of one exact length are a finite set. -/
theorem finite_wordsOfLength (α : Type*) [Fintype α] (n : ℕ) :
    {w : List α | w.length = n}.Finite := by
  have heq : {w : List α | w.length = n} =
      Set.range (List.ofFn : (Fin n → α) → List α) := by
    ext w
    constructor
    · intro hw
      refine ⟨fun i : Fin n => w.get (Fin.cast hw.symm i), ?_⟩
      subst n
      simp
    · rintro ⟨f, rfl⟩
      exact List.length_ofFn
  rw [heq]
  exact Set.finite_range _

/-- A finite alphabet has only finitely many words of bounded length. -/
theorem finite_boundedWords (α : Type*) [Fintype α] (N : ℕ) :
    (BoundedWords α N).Finite := by
  let W : ℕ → Set (List α) := fun n => {w | w.length = n}
  have heq : BoundedWords α N = ⋃ n ∈ Finset.range (N + 1), W n := by
    ext w
    simp only [BoundedWords, W, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · intro hw
      exact ⟨w.length, by omega, rfl⟩
    · rintro ⟨n, hn, hw⟩
      omega
  rw [heq]
  apply Set.Finite.biUnion (Finset.range (N + 1)).finite_toSet
  intro n _
  exact finite_wordsOfLength α n

end HearingTetrahedra.Wave.PeriodicTrace
