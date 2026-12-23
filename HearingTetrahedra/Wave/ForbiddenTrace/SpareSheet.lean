import HearingTetrahedra.Wave.ForbiddenArc.CompactTrace
import HearingTetrahedra.Wave.ForbiddenArc.PhysicalWaveModes

/-! # A time-tested spare Dirichlet wave sheet

The signed sheet is on the bounded physical domain. We use strong vector
integrals, not a Bochner integral of the untested operator in operator norm.
The last theorem supplies a single summable sequence on a bounded set of
frequency shifts, as required for a uniform diagonal tail.
-/

noncomputable section

open HearingTetrahedra.TetraGram TopologicalSpace MeasureTheory
open scoped InnerProductSpace SchwartzMap BigOperators Topology

namespace HearingTetrahedra.Wave.ForbiddenTrace

open ForbiddenArc Dirichlet
open PhysicalWaveModes

/-- The explicit symbol in the physical Dirichlet basis. -/
def spareSymbol {U : Opens Point} (B : DirichletEigenbasis U) (η : 𝓢(ℝ, ℂ))
    (c ε : ℝ) : BoundedSymbol ℕ :=
  boundedSymbolOf (fun j => angularWindow η (c + ε * Real.sqrt (B.value j))) (by
    refine ⟨angularBound η 0 0, ?_⟩
    rintro _ ⟨j, rfl⟩
    simpa using angularWindow_decay η 0 (c + ε * Real.sqrt (B.value j)))

/-- Coordinate formula with the plus Fourier convention for the time test. -/
@[simp] theorem spareSymbol_apply {U : Opens Point} (B : DirichletEigenbasis U)
    (η : 𝓢(ℝ, ℂ)) (c ε : ℝ) (j : ℕ) :
    spareSymbol B η c ε j = angularWindow η (c + ε * Real.sqrt (B.value j)) := rfl

/-- Absolute mass, cubic shift budget and operator-norm rank-one expansion
for this very same tested physical operator. -/
theorem spare_mass_and_expansion {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    {R : ℝ} (hR : 0 < R) (hsub : (U : Set Point) ⊆ Metric.closedBall 0 R)
    (B : DirichletEigenbasis U) (η : 𝓢(ℝ, ℂ)) (k ν : ℝ) (hk : 0 ≤ k)
    {ε : ℝ} (he : |ε| = 1) :
    let F := spareSymbol B η (k + ν) ε
    Summable (fun n => ‖F n‖) ∧
      absoluteDiagonal F ≤ countingFactor ((12 * R)^3) * (1 + k + |ν|)^3 * angularBound η 0 6 ∧
      HasSum (fun n => F n • InnerProductSpace.rankOne ℂ (B.basis n) (B.basis n))
        (diagMultiplier B.basis F) := by
  dsimp only
  have h := dirichlet_sheet_trace_bound hU hR hsub B η k ν hk he
  exact ⟨h.1, h.2, diagonal_nuclear_expansion B.basis _ h.1⟩

end HearingTetrahedra.Wave.ForbiddenTrace
