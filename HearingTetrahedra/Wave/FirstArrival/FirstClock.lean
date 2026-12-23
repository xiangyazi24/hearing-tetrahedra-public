import HearingTetrahedra.Wave.FirstArrival.OrdinaryCensus

/-! # The first active clock is a positive real number

For a non-diametral nondegenerate tetrahedron the first active length is finite
and positive. It is therefore not a hypothesis of the lists of rows for these types. -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.ContactTypes
open HearingTetrahedra.FirstActive

namespace HearingTetrahedra.Wave.FirstArrival

/-- A non-diametral tetrahedron has a positive real first active length. -/
theorem exists_firstActive_of_nonDiametral {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hn : NonDiametral v) :
    ∃ L : ℝ, 0 < L ∧ firstActive v = (L : WithTop ℝ) := by
  have hb := firstActive_le_two_mul_min_of_nonDiametral hv hn
  have hfin : firstActive v ≠ ⊤ := fun h => by
    rw [h, top_le_iff] at hb
    exact WithTop.coe_ne_top hb
  obtain ⟨L, hL⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hne : {t | FeasibleTriangle v t}.Nonempty := by
    by_contra h
    apply hfin
    simp [firstActive, h]
  have hp := firstActive_pos hv hne
  rw [← hL] at hp
  exact ⟨L, WithTop.coe_pos.mp hp, hL.symm⟩

/-- The list of rows of a tetrahedron of type `interior 1` or `interior 2` at its first active length. -/
theorem exists_completeStrictTieCensus {v : Face → Point} (hv : AffineIndependent ℝ v)
    {i : Fin 3} (hi : i = 1 ∨ i = 2) (hs : (SupportLabel.interior i).Holds v) :
    ∃ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) ∧
      ∃ n, 0 < n ∧ n ≤ 6 ∧ ∃ rows : Fin n → Rigidity.PhysicalRow v hv L hL,
        Rigidity.CompleteFirstActiveCensus v hv L hL rows := by
  obtain ⟨L, hL, hclock⟩ := exists_firstActive_of_nonDiametral hv
    (HearingTetrahedra.Wave.ForbiddenArc.strict_label_nonDiametral hv i hs)
  exact ⟨L, hL, hclock, completeStrictTieCensus hv hi hs hL hclock⟩

/-- The list of rows of a tetrahedron of type `triangle true` at its first active length. -/
theorem exists_completeTwoInsertionCensus {v : Face → Point} (hv : AffineIndependent ℝ v)
    (ht : Triangle v true) :
    ∃ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) ∧
      ∃ n, 0 < n ∧ n ≤ 6 ∧ ∃ rows : Fin n → Rigidity.PhysicalRow v hv L hL,
        Rigidity.CompleteFirstActiveCensus v hv L hL rows := by
  obtain ⟨L, hL, hclock⟩ := exists_firstActive_of_nonDiametral hv
    (HearingTetrahedra.Wave.ForbiddenArc.triangle_label_nonDiametral hv ht)
  exact ⟨L, hL, hclock, completeTwoInsertionCensus hv ht hL hclock⟩

end HearingTetrahedra.Wave.FirstArrival
