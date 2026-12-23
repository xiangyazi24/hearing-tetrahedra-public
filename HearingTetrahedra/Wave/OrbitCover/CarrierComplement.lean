import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPolygon

/-!
# The rays outside a carrier

The periodic rays of a period up to the first active time form finitely many disjoint compact
carriers, so the rays outside one carrier form a compact set.
-/

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FirstActive HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

/-- **The rays outside a carrier form a compact set.** -/
theorem isCompact_rays_diff_carrier (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (hle : (L : WithTop ℝ) ≤ firstActive v) {K : Set Path} (hK : K ∈ carriers v L) :
    IsCompact (rays v L \ K) := by
  obtain ⟨finite, disjoint, compact⟩ := finiteCarriers v hv hs L hL hle
  have union : rays v L \ K = ⋃ K' ∈ carriers v L \ {K}, K' := by
    ext y
    constructor
    · rintro ⟨hy, hyK⟩
      obtain ⟨K', hK', hyK'⟩ := exists_carrier hy
      exact mem_biUnion ⟨hK', fun e => hyK (mem_singleton_iff.mp e ▸ hyK')⟩ hyK'
    · intro hy
      obtain ⟨K', ⟨hK', ne⟩, hyK'⟩ := mem_iUnion₂.mp hy
      exact ⟨carrier_subset hK' hyK', fun hyK =>
        Set.disjoint_left.mp (disjoint hK' hK ne) hyK' hyK⟩
  rw [union]
  exact (finite.subset sdiff_subset).isCompact_biUnion fun K' hK' => compact K' hK'.1

end HearingTetrahedra.Wave.OrbitCover
