import HearingTetrahedra.Wave.ForbiddenTrace.CutBox.ContactCells
import HearingTetrahedra.Wave.ForbiddenTrace.TurnRay

/-!
# Strict turns away from periodic rays

Contact samplings of compact marked tuples with delays tending to zero and without a strict turn
have, along a subsequence, a limit path through the marks with locally affine turns. That path
is a periodic ray. Hence, away from periodic rays, every sufficiently fine contact sampling has
a strict turn. The compactness statement is the input `TurnLimit`.
-/

noncomputable section

open Set Filter
open scoped Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.ForbiddenTrace.CutBox

open PeriodicTrace

/-- The compactness statement: fine contact samplings of tuples of a compact set without a
strict turn give a tuple of the set and a closed `1`-Lipschitz path in the closed tetrahedron,
with the total delay as period and locally affine turns, which visits the marks of the tuple
at its retained times. -/
def TurnLimit : Prop :=
  ∀ v : Fin 4 → Point, AffineIndependent ℝ v → ∀ (m : ℕ) (K : Set (DelayPosition m)),
    IsCompact K → (∀ z ∈ K, ∀ i, 0 < z.1 i) →
    ∀ (y : ℕ → MarkedPoint m) (n : ℕ → ℕ) (z : ∀ k, MarkedPoint (n k)),
      (∀ k, y k ∈ swapSet K) → (∀ k, Samples (y k) (n k) (z k)) →
      (∀ k j, 0 < (z k).2 j ∧ (z k).2 j ≤ 1 / ((k : ℝ) + 1)) → (∀ k, Contact v (z k)) →
      (∀ k, ¬ StrictTurn v (n k) (z k)) →
      ∃ w ∈ K, ∃ x : ℝ → Point, LipschitzWith 1 x ∧ (∀ t, Inside v (x t)) ∧
        Function.Periodic x (∑ i, w.1 i) ∧ LocallyAffineTurns v x ∧
        ∀ i, x (∑ j ∈ Finset.univ.filter (fun j => j < i), w.1 j) = w.2 i

/-- The compactness statement gives the strict readings away from periodic rays. -/
theorem localStrictReadings_of_turnLimit (h : TurnLimit) : LocalStrictReadings StrictTurn := by
  intro v hv m K hK hpos haway ρ₀ hρ₀
  by_contra hc
  have hpick (k : ℕ) : ∃ (y : MarkedPoint m) (n : ℕ) (z : MarkedPoint n), y ∈ swapSet K ∧
      Samples y n z ∧ (∀ j, 0 < z.2 j ∧ z.2 j ≤ min ρ₀ (1 / ((k : ℝ) + 1))) ∧
      Contact v z ∧ ¬ StrictTurn v n z := by
    by_contra hk
    refine hc ⟨min ρ₀ (1 / ((k : ℝ) + 1)), lt_min hρ₀ Nat.one_div_pos_of_nat, min_le_left _ _,
      fun y hy n z hs hd hct => ?_⟩
    by_contra hr
    exact hk ⟨y, n, z, hy, hs, hd, hct, hr⟩
  choose y n z hy hs hd hct hr using hpick
  obtain ⟨w, hw, x, hL, hin, hper, haff, hmarks⟩ := h v hv m K hK hpos y n z hy hs
    (fun k j => ⟨(hd k j).1, (hd k j).2.trans (min_le_right _ _)⟩) hct hr
  obtain ⟨Γ, hn, hcov, hsp⟩ := exists_ray_of_locallyAffineTurns hL hin hper haff
  exact haway ⟨w, hw, Γ, hn, hcov, fun i => (hsp _).trans (hmarks i)⟩

end HearingTetrahedra.Wave.ForbiddenTrace.CutBox
