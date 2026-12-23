import HearingTetrahedra.Wave.PeriodicTrace.CutTrace
import HearingTetrahedra.Wave.ForbiddenArc.CompactTrace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # Spectral fibres at the periodic cut

The input to the word comparison is a scalar matrix element at a single exterior
basis vector. Finite diagonal linearity and summable rank-one bounds then compare
the original spectral cut.
-/

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology InnerProductSpace BigOperators

namespace HearingTetrahedra.Wave.ForbiddenTrace

open TetraGram Dirichlet
open PeriodicTrace ForbiddenArc

variable {m : ℕ} {U : Opens Point} {ι : Type*}

/-- The mode contributions with one specified exterior basis index. -/
def spectralFibre (f : ℕ → Point → ℂ) (ω : ℕ → ℝ) (w : MarkedPoint m → ℂ)
    (k : ℝ) (c : Fin (m+1)) (i : ℕ) : ℂ :=
  ∑' n : Fin (m+1) → ℕ, if n c = i then cyclicMode f ω w k n else 0

/-- Regroup the spectral cut into fibres at its original gap. -/
theorem cutTrace_eq_fibre_sum (f : ℕ → Point → ℂ) (ω : ℕ → ℝ)
    (w : MarkedPoint m → ℂ) (k : ℝ) (c : Fin (m+1)) (J : ℕ)
    (hs : Summable (cyclicMode f ω w k)) :
    cutTrace f ω w k c J = ∑ i ∈ Finset.range J, spectralFibre f ω w k c i := by
  classical
  have hp (i : ℕ) : Summable (fun n : Fin (m+1) → ℕ =>
      if n c = i then cyclicMode f ω w k n else 0) := by
    apply hs.norm.of_norm_bounded
    intro n
    by_cases h : n c = i <;> simp [h]
  unfold cutTrace spectralFibre
  calc
    _ = ∑' n : Fin (m+1) → ℕ, ∑ i ∈ Finset.range J,
        if n c = i then cyclicMode f ω w k n else 0 := by
      apply tsum_congr
      intro n
      simp
    _ = _ := Summable.tsum_finsetSum fun i _ => hp i

end HearingTetrahedra.Wave.ForbiddenTrace
