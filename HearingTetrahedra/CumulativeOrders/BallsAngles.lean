import HearingTetrahedra.CumulativeOrders.Balls

/-!
# The two openings of a strict width return

The acute end is put first. The two families of cumulative orders are equivalent under exchange
of the two ends.
-/

noncomputable section

namespace HearingTetrahedra.CumulativeOrders

open TetraGram Real InnerProductGeometry
open scoped RealInnerProductSpace

/-- The minimum radius is unchanged by a common distance-preserving bijection
of the vertices and a permutation of their labels. -/
theorem MinimumRadius.congr_order {P Q : Fin 4 → Point} {r : ℝ}
    (h : MinimumRadius P r) (e : Point ≃ Point) (σ : Equiv.Perm (Fin 4))
    (he : ∀ a b : Point, ‖e a - e b‖ = ‖a - b‖) (hQ : ∀ i, Q i = e (P (σ i))) :
    MinimumRadius Q r := by
  obtain ⟨O, hO⟩ := h.1
  refine ⟨⟨e O, fun i => ?_⟩, fun C s hC => ?_⟩
  · rw [hQ, he]
    exact hO (σ i)
  · apply h.2 (e.symm C) s
    intro i
    have hh := hC (σ.symm i)
    rwa [hQ, σ.apply_symm_apply, ← e.apply_symm_apply C, he] at hh

end HearingTetrahedra.CumulativeOrders
