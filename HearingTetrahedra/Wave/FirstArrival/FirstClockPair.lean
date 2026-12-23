import HearingTetrahedra.Wave.FirstArrival.NonzeroPairNormalization
import HearingTetrahedra.FirstActive.NonzeroPairClock
import HearingTetrahedra.FirstActive.Scale

/-! # The first active clock of a partition tetrahedron

A tetrahedron of type `pair false` that satisfies the comparison condition has, after a positive dilation, a normalized chart, whose first active length is finite.
Feasible triangles are preserved by dilation, so the original tetrahedron has a
positive real first active length. No diameter hypothesis is used. -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.ContactTypes
open HearingTetrahedra.FirstActive

namespace HearingTetrahedra.Wave.FirstArrival

/-- The partition label in the comparison domain has a positive first clock. -/
theorem exists_firstActive_of_pair {v : Face → Point} (hv : AffineIndependent ℝ v)
    (h : (SupportLabel.pair false).Holds v)
    (hc : HearingTetrahedra.Rigidity.NonzeroPairComparisonDomain v) :
    ∃ L : ℝ, 0 < L ∧ firstActive v = (L : WithTop ℝ) := by
  obtain ⟨s, hs, ⟨C⟩⟩ := Wave.FirstArrival.NonzeroPairTransport.nonzeroPairChartTransport v hv h hc
  have htop : firstActive (s • v) ≠ ⊤ := by
    by_cases hh : C.H = C.u * C.v
    · rw [C.firstActive_hinge hh]
      exact WithTop.coe_ne_top
    · rw [C.firstActive_off_hinge hh]
      exact WithTop.coe_ne_top
  have hne' : {t | FeasibleTriangle (s • v) t}.Nonempty := by
    by_contra h'
    apply htop
    simp [firstActive, h']
  have hne : {t | FeasibleTriangle v t}.Nonempty := by
    obtain ⟨t, ht⟩ := hne'
    refine ⟨s⁻¹ • t, (feasibleTriangle_smul v hv hs _).mp ?_⟩
    rwa [smul_inv_smul₀ hs.ne']
  have hfin : firstActive v ≠ ⊤ := by
    unfold firstActive
    rw [if_pos hne]
    exact WithTop.coe_ne_top
  obtain ⟨L, hL⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hp := firstActive_pos hv hne
  rw [← hL] at hp
  exact ⟨L, WithTop.coe_pos.mp hp, hL.symm⟩

end HearingTetrahedra.Wave.FirstArrival
