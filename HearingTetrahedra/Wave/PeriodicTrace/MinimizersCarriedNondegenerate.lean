import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedMetric

/-!
# Carrier uniqueness for a contact cycle

Two metric traversals of one contact cycle determine the same carrier. Rotation and reversal of
the contact triangle are handled before applying the metric time-shift theorem.
-/
noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- Metric traversals of the same ordered triangle determine the same carrier
when ray space is closed under time shifts and reversal. -/
theorem carrierOf_eq_of_sameTriangle {v : Fin 4 → Point} {L : ℝ}
    {y z : Path} (hy : y ∈ rays v L) (hz : z ∈ rays v L)
    {q : Triple} (hyq : MetricTrianglePath y L q) (hzq : MetricTrianglePath z L q)
    (hshift : ∀ w ∈ rays v L, ∀ c, shiftPath w c ∈ rays v L)
    (hrev : ∀ w ∈ rays v L, reversePath w ∈ rays v L) (hL : 0 < L) :
    carrierOf v L y = carrierOf v L z := by
  obtain ⟨c,rfl⟩ := metricTrianglePath_eq_shift hyq hzq
    (PeriodicRay.periodic hy) (PeriodicRay.periodic hz) hL
  exact (carrierOf_shift (fun c => hshift _ hy c) (fun c => hshift _ (hrev _ hy) c) c).symm

/-- Metric traversals of the same unoriented contact cycle determine the same
carrier. The second path is first replaced by its visit to the first cycle. -/
theorem carrierOf_eq_of_sameContactCycle {v : Fin 4 → Point} {L : ℝ}
    {y z : Path} (hy : y ∈ rays v L) (hz : z ∈ rays v L)
    {q u : Triple} (hyq : MetricTrianglePath y L q) (hzu : MetricTrianglePath z L u)
    (hc : SameContactCycle q u) (hp : trianglePerimeter q = L)
    (hlip : ∀ w ∈ rays v L, LipschitzWith 1 w)
    (hshift : ∀ w ∈ rays v L, ∀ c, shiftPath w c ∈ rays v L)
    (hrev : ∀ w ∈ rays v L, reversePath w ∈ rays v L) (hL : 0 < L) :
    carrierOf v L y = carrierOf v L z := by
  obtain ⟨t₀,t₁,t₂,h01,h12,h20,h0,h1,h2,_⟩ := hzu
  have hzvis : OrderedVisits z L u := ⟨t₀,t₁,t₂,h01,h12,h20,h0,h1,h2⟩
  obtain ⟨w,hwK,hwq⟩ := exists_orderedVisits_of_sameContactCycle
    (y := z) (z := z) hz (Or.inl (mem_connectedComponentIn hz)) hrev hzvis hc.symm
  have hwray : w ∈ rays v L := carrier_subset (K := carrierOf v L z) ⟨z,hz,rfl⟩ hwK
  have hwM : MetricTrianglePath w L q :=
    metricTrianglePath_of_lipschitz (PeriodicRay.periodic hwray) (hlip w hwray) hwq hp
  have hwy : carrierOf v L w = carrierOf v L y :=
    carrierOf_eq_of_sameTriangle (hy := hwray) (hz := hy) hwM hyq hshift hrev hL
  have hwz : carrierOf v L w = carrierOf v L z := carrierOf_eq_of_mem hz hrev hwK
  exact hwy.symm.trans hwz

end HearingTetrahedra.Wave.PeriodicTrace
