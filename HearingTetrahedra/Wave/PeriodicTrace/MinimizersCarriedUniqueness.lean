import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedRetraced
import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements

/-!
# Existence and uniqueness of the carrier of a metric contact traversal

A minimizing contact triangle with a normalized metric traversal has exactly one carrier.
Triangles use the contact-cycle theorem; collinear triangles use their common extreme
segment.
-/
noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- Three points either form an affine-independent triangle or admit a
collinear corner between the other two. -/
theorem collinearTriple_or_affineIndependent (q : Triple) :
    AffineIndependent ℝ ![q.1,q.2.1,q.2.2] ∨ CollinearTriple q := by
  by_cases h : AffineIndependent ℝ ![q.1,q.2.1,q.2.2]
  · exact Or.inl h
  · right
    have hc : Collinear ℝ ({q.1,q.2.1,q.2.2} : Set Point) := by
      by_contra hn
      exact h (affineIndependent_iff_not_collinear_set.mpr hn)
    rcases hc.wbtw_or_wbtw_or_wbtw with hw | hw | hw
    · exact ⟨0,1,2,by decide,by decide,by decide,mem_segment_iff_wbtw.mpr hw⟩
    · exact ⟨1,2,0,by decide,by decide,by decide,mem_segment_iff_wbtw.mpr hw⟩
    · exact ⟨2,0,1,by decide,by decide,by decide,mem_segment_iff_wbtw.mpr hw⟩

/-- Two metric traversals with the same contact hull determine the same
carrier, covering both and collinear contact cycles. -/
theorem carrierOf_eq_of_sameContactSet {v : Fin 4 → Point} {L : ℝ}
    {y z : Path} (hy : y ∈ rays v L) (hz : z ∈ rays v L)
    {q u : Triple} (hyq : MetricTrianglePath y L q) (hzu : MetricTrianglePath z L u)
    (hcontact : contactSet q = contactSet u)
    (hpq : trianglePerimeter q = L) (hpu : trianglePerimeter u = L)
    (hlip : ∀ w ∈ rays v L, LipschitzWith 1 w)
    (hshift : ∀ w ∈ rays v L, ∀ c, shiftPath w c ∈ rays v L)
    (hrev : ∀ w ∈ rays v L, reversePath w ∈ rays v L) (hL : 0 < L) :
    carrierOf v L y = carrierOf v L z := by
  rcases collinearTriple_or_affineIndependent q with hq | hq
  · have hc := (contactSet_eq_iff_of_nondegenerate hq).mp hcontact
    exact carrierOf_eq_of_sameContactCycle hy hz hyq hzu hc hpq hlip hshift hrev hL
  · rcases collinearTriple_or_affineIndependent u with hu | hu
    · have hc := (contactSet_eq_iff_of_nondegenerate hu).mp hcontact.symm
      exact carrierOf_eq_of_sameContactCycle hy hz hyq hzu hc.symm hpq hlip hshift hrev hL
    · exact carrierOf_eq_of_collinear hy hz hyq hzu hq hu hcontact hpq hpu hlip hshift hrev hL

/-- A feasible contact triangle with a normalized metric traversal has exactly
one carrier tracing its contact set. -/
theorem existsUnique_carrier_of_metric {v : Fin 4 → Point} {L : ℝ}
    {y : Path} (hy : y ∈ rays v L) {q : Triple} (hq : MetricTrianglePath y L q)
    (hf : FeasibleTriangle v q) (hL : 0 < L)
    (hlip : ∀ w ∈ rays v L, LipschitzWith 1 w)
    (hshift : ∀ w ∈ rays v L, ∀ c, shiftPath w c ∈ rays v L)
    (hrev : ∀ w ∈ rays v L, reversePath w ∈ rays v L) :
    ∃! K, K ∈ carriers v L ∧ Carries v L K (contactSet q) := by
  have hpq : trianglePerimeter q = L := trianglePerimeter_of_metricTrianglePath
    (PeriodicRay.periodic hy) hq
  have hq0 := hq
  obtain ⟨t₀,t₁,t₂,h01,h12,h20,h0,h1,h2,_⟩ := hq
  have hvis : OrderedVisits y L q := ⟨t₀,t₁,t₂,h01,h12,h20,h0,h1,h2⟩
  refine ⟨carrierOf v L y,
    ⟨⟨y,hy,rfl⟩,⟨q,rfl,hf,hpq,y,Or.inl (mem_connectedComponentIn hy),hvis⟩⟩,?_⟩
  intro K hK
  obtain ⟨hKc,hCar⟩ := hK
  obtain ⟨z,hz,rfl⟩ := hKc
  obtain ⟨u,hcontact,_,hp,w,hwK,hwvis⟩ := hCar
  have hwray : w ∈ rays v L := carrier_subset (K := carrierOf v L z) ⟨z,hz,rfl⟩ hwK
  have hwM : MetricTrianglePath w L u :=
    metricTrianglePath_of_lipschitz (PeriodicRay.periodic hwray) (hlip w hwray) hwvis hp
  have hwz : carrierOf v L w = carrierOf v L z := carrierOf_eq_of_mem hz hrev hwK
  have hwy : carrierOf v L w = carrierOf v L y :=
    carrierOf_eq_of_sameContactSet hwray hy hwM hq0 hcontact hp hpq hlip hshift hrev hL
  exact hwz.symm.trans hwy

end HearingTetrahedra.Wave.PeriodicTrace
