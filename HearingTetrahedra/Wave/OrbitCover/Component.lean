import HearingTetrahedra.Wave.PeriodicTrace.Carriers
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedTopology
import Mathlib.Topology.CompactOpen

/-!
# Isolated families of periodic rays

A closed family of periodic rays that contains all periodic rays close to its members contains
the connected component of each of its members. The time shifts of one periodic ray form a
compact family.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

/-- The time shifts of a periodic ray form a closed set. -/
theorem isClosed_range_shift {y : Path} (hy : y ∈ rays v L) (hL : 0 < L) :
    IsClosed (range (shiftPath y)) := by
  have h2 : Function.Periodic (shiftPath y) L := by
    intro c
    apply ContinuousMap.ext
    intro u
    change y (u + (c + L)) = y (u + c)
    rw [← add_assoc]
    exact PeriodicRay.periodic hy _
  have h3 := h2.image_Icc hL 0
  rw [zero_add] at h3
  rw [← h3]
  exact (isCompact_Icc.image (continuous_shiftPath y)).isClosed

/-- A closed family of periodic rays that is open among the periodic rays contains the component
of each of its members. -/
theorem component_subset_of_isolated {V : Set Path} {y : Path} (hy : y ∈ rays v L) (hyV : y ∈ V)
    (hclosed : IsClosed V) (hnear : ∀ z ∈ V, ∀ᶠ w : Path in 𝓝 z, w ∈ rays v L → w ∈ V) :
    connectedComponentIn (rays v L) y ⊆ V := by
  let U : Set Path := interior {z | z ∈ rays v L → z ∈ V}
  have hVU : V ⊆ U := fun z hz => mem_interior_iff_mem_nhds.mpr (hnear z hz)
  have hsub := connectedComponentIn_subset (rays v L) y
  have hmem := mem_connectedComponentIn hy
  rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_connectedComponentIn U Vᶜ
    isOpen_interior hclosed.isOpen_compl
    (fun z _ => (em (z ∈ V)).imp (fun h => hVU h) id)
    (eq_empty_of_forall_notMem fun z hz => hz.2.2 (interior_subset hz.2.1 (hsub hz.1)))
    with h | h
  · exact fun z hz => interior_subset (h hz) (hsub hz)
  · exact absurd hyV (h hmem)

end HearingTetrahedra.Wave.OrbitCover
