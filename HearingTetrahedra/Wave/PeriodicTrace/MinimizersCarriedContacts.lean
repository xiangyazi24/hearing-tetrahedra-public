import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedTopology
import HearingTetrahedra.FirstActive.ContactSet

/-!
# Ordered visits and unoriented contact cycles

Rotations of a contact triangle reuse the same periodic path, while reversal exchanges the two
directions. Reversal closure of ray space makes ordered visits invariant under
`SameContactCycle`.
-/
noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- Three corners occur in their specified order within one period. -/
def OrderedVisits (y : Path) (L : ℝ) (q : Triple) : Prop :=
  ∃ t₀ t₁ t₂ : ℝ, t₀ ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t₀ + L ∧
    y t₀ = q.1 ∧ y t₁ = q.2.1 ∧ y t₂ = q.2.2

/-- The corners occur in one direction or in the reversed direction. -/
def CycleVisits (y : Path) (L : ℝ) (q : Triple) : Prop :=
  OrderedVisits y L q ∨ OrderedVisits (reversePath y) L q

/-- Reversal of a periodic path is periodic with the same period. -/
theorem periodic_reversePath {y : Path} {L : ℝ} (hy : Function.Periodic y L) :
    Function.Periodic (reversePath y) L := by
  intro u
  have h := hy (-u-L)
  rw [show -u-L+L = -u by ring] at h
  simpa only [reversePath,ContinuousMap.coe_mk,neg_add,sub_eq_add_neg] using h.symm

/-- Rotation to the second corner preserves ordered visits. -/
theorem orderedVisits_rotate12 {y : Path} {L : ℝ} {q : Triple}
    (hy : Function.Periodic y L) (h : OrderedVisits y L q) :
    OrderedVisits y L (rotateContact12 q) := by
  obtain ⟨t₀,t₁,t₂,h01,h12,h20,h0,h1,h2⟩ := h
  exact ⟨t₁,t₂,t₀+L,h12,h20,by linarith,h1,h2,(hy t₀).trans h0⟩

/-- Rotation to the third corner preserves ordered visits. -/
theorem orderedVisits_rotate23 {y : Path} {L : ℝ} {q : Triple}
    (hy : Function.Periodic y L) (h : OrderedVisits y L q) :
    OrderedVisits y L (rotateContact23 q) := by
  obtain ⟨t₀,t₁,t₂,h01,h12,h20,h0,h1,h2⟩ := h
  exact ⟨t₂,t₀+L,t₁+L,h20,by linarith,by linarith,h2,(hy t₀).trans h0,(hy t₁).trans h1⟩

/-- Exchanging the last two corners reverses the direction of ordered visits. -/
theorem orderedVisits_flip {y : Path} {L : ℝ} {q : Triple}
    (hy : Function.Periodic y L) (h : OrderedVisits y L q) :
    OrderedVisits (reversePath y) L (flipContact q) := by
  obtain ⟨t₀,t₁,t₂,h01,h12,h20,h0,h1,h2⟩ := h
  refine ⟨-t₀-L,-t₂,-t₁,by linarith,by linarith,by linarith,?_,?_,?_⟩
  · simp only [reversePath,ContinuousMap.coe_mk,flipContact]
    convert (hy t₀).trans h0 using 1 ; ring_nf
  · simpa only [reversePath,ContinuousMap.coe_mk,flipContact,neg_neg] using h2
  · simpa only [reversePath,ContinuousMap.coe_mk,flipContact,neg_neg] using h1

/-- Rotation to the second corner preserves visits in either direction. -/
theorem cycleVisits_rotate12 {y : Path} {L : ℝ} {q : Triple}
    (hy : Function.Periodic y L) : CycleVisits y L q → CycleVisits y L (rotateContact12 q) := by
  rintro (h | h)
  · exact Or.inl (orderedVisits_rotate12 hy h)
  · exact Or.inr (orderedVisits_rotate12 (periodic_reversePath hy) h)

/-- Rotation to the third corner preserves visits in either direction. -/
theorem cycleVisits_rotate23 {y : Path} {L : ℝ} {q : Triple}
    (hy : Function.Periodic y L) : CycleVisits y L q → CycleVisits y L (rotateContact23 q) := by
  rintro (h | h)
  · exact Or.inl (orderedVisits_rotate23 hy h)
  · exact Or.inr (orderedVisits_rotate23 (periodic_reversePath hy) h)

/-- Reversing a contact cycle exchanges the two directions of visits. -/
theorem cycleVisits_flip {y : Path} {L : ℝ} {q : Triple}
    (hy : Function.Periodic y L) : CycleVisits y L q → CycleVisits y L (flipContact q) := by
  rintro (h | h)
  · exact Or.inr (orderedVisits_flip hy h)
  · refine Or.inl ?_
    simpa only [reversePath_reverse] using orderedVisits_flip (periodic_reversePath hy) h

/-- Ordered visits depend only on the unoriented contact cycle. -/
theorem cycleVisits_sameContactCycle {q u : Triple} (h : SameContactCycle q u)
    {y : Path} {L : ℝ} (hy : Function.Periodic y L) :
    CycleVisits y L q ↔ CycleVisits y L u := by
  induction h generalizing y L with
  | refl q => rfl
  | rotate12 q =>
    constructor
    · exact cycleVisits_rotate12 hy
    · exact cycleVisits_rotate23 hy
  | rotate23 q =>
    constructor
    · exact cycleVisits_rotate23 hy
    · exact cycleVisits_rotate12 hy
  | flip q =>
    constructor
    · exact cycleVisits_flip hy
    · exact cycleVisits_flip hy
  | symm h ih => exact (ih hy).symm
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ hy).trans (ih₂ hy)

/-- Reversal closure makes the ordered-visit witness of a carrier invariant
under rotation and reversal of its contact triangle. -/
theorem exists_orderedVisits_of_sameContactCycle {v : Fin 4 → Point} {L : ℝ}
    {y z : Path} (hy : y ∈ rays v L) (hz : z ∈ carrierOf v L y)
    (hrev : ∀ w ∈ rays v L, reversePath w ∈ rays v L)
    {q u : Triple} (hq : OrderedVisits z L q) (hc : SameContactCycle q u) :
    ∃ w ∈ carrierOf v L y, OrderedVisits w L u := by
  have hzray : z ∈ rays v L :=
    carrier_subset (K := carrierOf v L y) ⟨y,hy,rfl⟩ hz
  have hper := PeriodicRay.periodic hzray
  have hcycle := (cycleVisits_sameContactCycle hc hper).mp (Or.inl hq)
  rcases hz with hz | hz
  · rcases hcycle with h | h
    · exact ⟨z, Or.inl hz, h⟩
    · exact ⟨reversePath z, Or.inr (reverse_mem_connectedComponentIn hy hrev hz), h⟩
  · rcases hcycle with h | h
    · exact ⟨z, Or.inr hz, h⟩
    · refine ⟨reversePath z, Or.inl ?_, h⟩
      have hr := reverse_mem_connectedComponentIn (y := reversePath y) (hrev _ hy) hrev hz
      simpa only [reversePath_reverse] using hr

end HearingTetrahedra.Wave.PeriodicTrace
