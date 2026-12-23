import HearingTetrahedra.Wave.FirstArrival.AcuteCharts
import HearingTetrahedra.FirstActive.ProductEndpoint.AltitudeCase

/-!
# First arrival on the normalized exceptional single-strict product

The period is exactly the smaller of two and the folded cap length. In the
strictly earlier cap case *only* the base--axial marked edge attains; the
others cost at least two. At period two the contact-list theorem applies
to equally long closed rays, and the cap lower bound can exclude that chart.

The normalization and the product hypotheses are explicit. They are not
consequences of being single-strict: other single-strict shapes exist.
-/

noncomputable section

open HearingTetrahedra.FourFacePaths HearingTetrahedra.TetraGram
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open ProductEndpoint
open HearingTetrahedra.CumulativeOrders HearingTetrahedra.ContactTypes

namespace HearingTetrahedra.Wave.FirstArrival

/-- The length of the reflected base--axial cap chart. -/
def capScore {v : Face → Point} (G : ProductGeometry v) : ℝ :=
  2 * Real.sin (dihedral v G.j.succ G.k.succ) *
    ‖altitudeNormals v G.j + altitudeNormals v G.k‖⁻¹

/-- All non-cap active charts cost at least two. The chart with cost possibly
below two is named explicitly, including its reverse orientation. -/
theorem product_marked_lower_alternative {v : Face → Point} (G : ProductGeometry v)
    {s : Triple} {a b c d : Face} (hact : ActiveEdge v a b)
    (tm : MarkedTriangle v a b c d s.1 s.2.1 s.2.2) :
    2 ≤ trianglePerimeter s ∨ (((a = 0 ∧ b = G.i.succ) ∨
      (b = 0 ∧ a = G.i.succ)) ∧ capScore G ≤ trianglePerimeter s) := by
  rcases nonright_pairs_of_product G (ActiveEdge.nonRightFacePair hact) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    rcases Four.complement_eq_or_swap tm.four
      (show Four G.j.succ G.k.succ G.i.succ 0 from
        ⟨by simpa using G.hjk, by simpa using G.hij.symm, Fin.succ_ne_zero G.j,
          by simpa using G.hik.symm, Fin.succ_ne_zero G.k, Fin.succ_ne_zero G.i⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact product_altitude_lower_bound G tm
    · rw [← trianglePerimeter_mirror_swap s]
      exact product_altitude_lower_bound G (MarkedTriangle.swapMirrors tm)
  · left
    rcases Four.complement_eq_or_swap tm.four
      (show Four G.k.succ G.j.succ G.i.succ 0 from
        ⟨by simpa using G.hjk.symm, by simpa using G.hik.symm, Fin.succ_ne_zero G.k,
          by simpa using G.hij.symm, Fin.succ_ne_zero G.j, Fin.succ_ne_zero G.i⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact product_altitude_lower_bound G.swapPlanar tm
    · rw [← trianglePerimeter_mirror_swap s]
      exact product_altitude_lower_bound G.swapPlanar (MarkedTriangle.swapMirrors tm)
  · right
    refine ⟨Or.inl ⟨rfl,rfl⟩,?_⟩
    rcases Four.complement_eq_or_swap tm.four
      (show Four 0 G.i.succ G.j.succ G.k.succ from
        ⟨(Fin.succ_ne_zero G.i).symm, (Fin.succ_ne_zero G.j).symm,
          (Fin.succ_ne_zero G.k).symm, (Fin.succ_injective _).ne G.hij,
          (Fin.succ_injective _).ne G.hik, (Fin.succ_injective _).ne G.hjk⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cap_lower_bound G tm
    · rw [← trianglePerimeter_mirror_swap s]
      exact cap_lower_bound G (MarkedTriangle.swapMirrors tm)
  · right
    refine ⟨Or.inr ⟨rfl,rfl⟩,?_⟩
    rcases Four.complement_eq_or_swap tm.four
      (show Four G.i.succ 0 G.j.succ G.k.succ from
        ⟨Fin.succ_ne_zero G.i, (Fin.succ_injective _).ne G.hij,
          (Fin.succ_injective _).ne G.hik, (Fin.succ_ne_zero G.j).symm,
          (Fin.succ_ne_zero G.k).symm, (Fin.succ_injective _).ne G.hjk⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cap_lower_bound G (MarkedTriangle.swapMark tm)
    · rw [← trianglePerimeter_mirror_swap s]
      exact cap_lower_bound G
        (MarkedTriangle.swapMark (MarkedTriangle.swapMirrors tm))
  · left
    rcases Four.complement_eq_or_swap tm.four
      (show Four 0 G.j.succ G.i.succ G.k.succ from
        ⟨(Fin.succ_ne_zero G.j).symm, (Fin.succ_ne_zero G.i).symm,
          (Fin.succ_ne_zero G.k).symm, (Fin.succ_injective _).ne G.hij.symm,
          (Fin.succ_injective _).ne G.hjk, (Fin.succ_injective _).ne G.hik⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact two_le_cross_triangle G (Or.inl rfl) (Or.inr rfl) tm
    · rw [← trianglePerimeter_mirror_swap s]
      exact two_le_cross_triangle G (Or.inl rfl) (Or.inr rfl) (MarkedTriangle.swapMirrors tm)
  · left
    rcases Four.complement_eq_or_swap tm.four
      (show Four G.j.succ 0 G.i.succ G.k.succ from
        ⟨Fin.succ_ne_zero G.j, (Fin.succ_injective _).ne G.hij.symm,
          (Fin.succ_injective _).ne G.hjk, (Fin.succ_ne_zero G.i).symm,
          (Fin.succ_ne_zero G.k).symm, (Fin.succ_injective _).ne G.hik⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact two_le_cross_triangle G (Or.inl rfl) (Or.inr rfl) (MarkedTriangle.swapMark tm)
    · rw [← trianglePerimeter_mirror_swap s]
      exact two_le_cross_triangle G (Or.inl rfl) (Or.inr rfl)
        (MarkedTriangle.swapMark (MarkedTriangle.swapMirrors tm))
  · left
    rcases Four.complement_eq_or_swap tm.four
      (show Four 0 G.k.succ G.i.succ G.j.succ from
        ⟨(Fin.succ_ne_zero G.k).symm, (Fin.succ_ne_zero G.i).symm,
          (Fin.succ_ne_zero G.j).symm, (Fin.succ_injective _).ne G.hik.symm,
          (Fin.succ_injective _).ne G.hjk.symm, (Fin.succ_injective _).ne G.hij⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact two_le_cross_triangle G (Or.inr rfl) (Or.inl rfl) tm
    · rw [← trianglePerimeter_mirror_swap s]
      exact two_le_cross_triangle G (Or.inr rfl) (Or.inl rfl) (MarkedTriangle.swapMirrors tm)
  · left
    rcases Four.complement_eq_or_swap tm.four
      (show Four G.k.succ 0 G.i.succ G.j.succ from
        ⟨Fin.succ_ne_zero G.k, (Fin.succ_injective _).ne G.hik.symm,
          (Fin.succ_injective _).ne G.hjk.symm, (Fin.succ_ne_zero G.i).symm,
          (Fin.succ_ne_zero G.j).symm, (Fin.succ_injective _).ne G.hij⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact two_le_cross_triangle G (Or.inr rfl) (Or.inl rfl) (MarkedTriangle.swapMark tm)
    · rw [← trianglePerimeter_mirror_swap s]
      exact two_le_cross_triangle G (Or.inr rfl) (Or.inl rfl)
        (MarkedTriangle.swapMark (MarkedTriangle.swapMirrors tm))

private theorem capScore_lt_two {v : Face → Point} (G : ProductGeometry v)
    (hs : Real.sin (dihedral v G.j.succ G.k.succ) <
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖) : capScore G < 2 := by
  have hq : 0 < ‖altitudeNormals v G.j + altitudeNormals v G.k‖ :=
    norm_pos_iff.mpr (product_planar_ne_zero G)
  rw [capScore, ← div_eq_mul_inv, div_lt_iff₀ hq]
  linarith

/-- Exact clock on the earlier-cap branch. -/
theorem earlier_cap_clock {v : Face → Point} (G : ProductGeometry v)
    (hs : Real.sin (dihedral v G.j.succ G.k.succ) <
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖) :
    firstActive v = ((capScore G : ℝ) : WithTop ℝ) := by
  obtain ⟨t,ht,he⟩ := exists_folded_cap_triangle G (cap_active_of_sin_beta_lt_Q G hs)
  apply le_antisymm (firstActive_le_of_feasibleTriangle G.independent ht _ he.le)
  obtain ⟨u,hu,heu,_⟩ := exists_firstActive_minimizer G.independent ⟨t,ht⟩
  obtain ⟨s,a,b,c,d,_,ha,hm,_,hsu⟩ := exists_markedTriangle_of_feasible hu
  rw [heu]
  apply WithTop.coe_le_coe.mpr
  rcases product_marked_lower_alternative G ha hm with h | h
  · exact (capScore_lt_two G hs).le.trans (h.trans hsu)
  · exact h.2.trans hsu

/-- A least-perimeter ordered chart below two must mark the cap pair. -/
theorem earlier_cap_only_marked_pair {v : Face → Point} (G : ProductGeometry v)
    (hs : Real.sin (dihedral v G.j.succ G.k.succ) <
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖)
    {a b c d : Face} (h : ChartAttains v a b c d) :
    (a = 0 ∧ b = G.i.succ) ∨ (b = 0 ∧ a = G.i.succ) := by
  obtain ⟨ha,x,y,z,hm,hmin⟩ := h
  obtain ⟨t,ht,he⟩ := exists_folded_cap_triangle G (cap_active_of_sin_beta_lt_Q G hs)
  have hreal : trianglePerimeter t = capScore G := he
  have hsmall : trianglePerimeter (x,y,z) < 2 := by
    apply (hmin t ht).trans_lt
    rw [hreal]
    exact capScore_lt_two G hs
  rcases product_marked_lower_alternative (s := (x,y,z)) G ha hm with h | h
  · exact (not_le_of_gt hsmall h).elim
  · exact h.1

end HearingTetrahedra.Wave.FirstArrival
