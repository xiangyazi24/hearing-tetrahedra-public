import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements

/-!
# Isolation of periods from bounded finiteness

If the periods with nonempty normalized covariant ray spaces are finite on every bounded
positive interval, then each period is isolated.  The proof includes multiple periods and rays
with edge or vertex contacts; no contact stratum is excluded.
-/

noncomputable section

namespace HearingTetrahedra.Wave.PeriodicTrace

open Filter Set
open scoped Topology
open TetraGram

/-- The normalized covariant ray periods are finite on every bounded positive
interval. -/
def BoundedPeriodsFinite : Prop :=
  ∀ v : Fin 4 → Point, ∀ B : ℝ, 0 < B →
    {T ∈ Ioo 0 B | (rays v T).Nonempty}.Finite

/-- Bounded finiteness of normalized covariant ray periods gives
`PeriodIsolation`. -/
theorem periodIsolation_of_bounded_periods (h : BoundedPeriodsFinite) : PeriodIsolation := by
  intro v _ _ L hL _
  let S : Set ℝ := {T ∈ Ioo 0 (2 * L) | (rays v T).Nonempty ∧ T ≠ L}
  have hS : S.Finite := by
    apply (h v (2 * L) (by positivity)).subset
    intro T hT
    exact ⟨hT.1, hT.2.1⟩
  have hfin : Finite S := hS
  have hpos : ∀ T : S, 0 < dist T.val L := by
    intro T
    exact dist_pos.mpr T.property.2.2
  obtain ⟨ε, hε, hbound⟩ := exists_pos_le_all hpos
  let δ := min ε L
  have hδ : 0 < δ := lt_min hε hL
  refine ⟨δ, hδ, ?_⟩
  intro T hT hy
  by_contra hne
  have hδε : δ ≤ ε := min_le_left _ _
  have hδL : δ ≤ L := min_le_right _ _
  have hT0 : 0 < T := by linarith [hT.1]
  have hT2 : T < 2 * L := by linarith [hT.2]
  have hmem : T ∈ S := ⟨⟨hT0, hT2⟩, hy, hne⟩
  have hd := hbound ⟨T, hmem⟩
  have hdist : dist T L < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hT.1, hT.2]
  exact (not_lt_of_ge hd) (hdist.trans_le hδε)

end HearingTetrahedra.Wave.PeriodicTrace
