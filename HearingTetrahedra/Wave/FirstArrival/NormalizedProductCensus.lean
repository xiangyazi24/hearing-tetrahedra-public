import HearingTetrahedra.Wave.FirstArrival.ProductWidthTiePhysicalRows

/-! # Complete first-active census on the normalized exceptional product

The case distinction is applied to the minimizing triangles. -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open ProductEndpoint
open Real

namespace HearingTetrahedra.Wave.FirstArrival

private theorem active_swap {v : Face → Point} {a b : Face} (h : ActiveEdge v a b) :
    ActiveEdge v b a :=
  ⟨h.1.symm,fun e => h.2 (by rw [dihedral_comm v a b]; exact e)⟩

private theorem product_reorder_mirrors
    {v : Face → Point} {a b c d C D : Face} {X Y Z : Point}
    (m : MarkedTriangle v a b c d X Y Z) (f : Four a b C D)
    {S : Set Point} (he : Rigidity.contactSet (X,Y,Z) = S)
    (hp : trianglePerimeter (X,Y,Z) = 2) :
    ∃ Y' Z', MarkedTriangle v a b C D X Y' Z' ∧
      Rigidity.contactSet (X,Y',Z') = S ∧ trianglePerimeter (X,Y',Z') = 2 := by
  rcases Four.complement_eq_or_swap m.four f with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨Y,Z,m,he,hp⟩
  · exact ⟨Z,Y,MarkedTriangle.swapMirrors m,
      (Rigidity.SameContactCycle.flip (X,Y,Z)).contactSet_eq.symm.trans he,
      (trianglePerimeter_mirror_swap (X,Y,Z)).trans hp⟩

private theorem solve_apex {v : Face → Point} (G : ProductGeometry v) (clock : firstActive v = 2)
    {S : Set Point} {c d : Face} {X Y Z : Point}
    (ha : ActiveEdge v G.j.succ G.k.succ)
    (m : MarkedTriangle v G.j.succ G.k.succ c d X Y Z)
    (he : Rigidity.contactSet (X,Y,Z) = S) (hp : trianglePerimeter (X,Y,Z) = 2) :
    ∃ r : Rigidity.PhysicalRow v G.independent 2 (by norm_num), r.contact = S := by
  have f : Four G.j.succ G.k.succ G.i.succ 0 :=
    ⟨(Fin.succ_injective _).ne G.hjk,(Fin.succ_injective _).ne G.hij.symm,
      Fin.succ_ne_zero G.j,(Fin.succ_injective _).ne G.hik.symm,
      Fin.succ_ne_zero G.k,Fin.succ_ne_zero G.i⟩
  obtain ⟨Y',Z',m',he',hp'⟩ := product_reorder_mirrors m f he hp
  obtain ⟨r,_,hr⟩ := physicalRow_of_product_apex G clock ha m' hp'
  exact ⟨r,hr.trans he'⟩

private theorem solve_width {v : Face → Point} (G : ProductGeometry v)
    (clock : firstActive v = 2) (second : Bool)
    {S : Set Point} {c d : Face} {X Y Z : Point}
    (ha : ActiveEdge v 0 G.j.succ) (m : MarkedTriangle v 0 G.j.succ c d X Y Z)
    (he : Rigidity.contactSet (X,Y,Z) = S) (hp : trianglePerimeter (X,Y,Z) = 2) :
    ∃ r : Rigidity.PhysicalRow v G.independent 2 (by norm_num), r.contact = S := by
  have f : Four 0 G.j.succ G.i.succ G.k.succ :=
    ⟨(Fin.succ_ne_zero G.j).symm,(Fin.succ_ne_zero G.i).symm,(Fin.succ_ne_zero G.k).symm,
      (Fin.succ_injective _).ne G.hij.symm,(Fin.succ_injective _).ne G.hjk,
      (Fin.succ_injective _).ne G.hik⟩
  obtain ⟨Y',Z',m',he',hp'⟩ := product_reorder_mirrors m f he hp
  obtain ⟨r,_,hr⟩ := physicalRow_of_product_width_tie G second clock ha m' hp'
  exact ⟨r,hr.trans he'⟩

private theorem solve_cap {v : Face → Point} (G : ProductGeometry v) (clock : firstActive v = 2)
    {S : Set Point} {c d : Face} {X Y Z : Point}
    (ha : ActiveEdge v 0 G.i.succ) (m : MarkedTriangle v 0 G.i.succ c d X Y Z)
    (he : Rigidity.contactSet (X,Y,Z) = S) (hp : trianglePerimeter (X,Y,Z) = 2)
    (hl : ∀ q, FeasibleTriangle v q → 2 ≤ trianglePerimeter q) :
    ∃ r : Rigidity.PhysicalRow v G.independent 2 (by norm_num), r.contact = S := by
  have f : Four 0 G.i.succ G.j.succ G.k.succ :=
    ⟨(Fin.succ_ne_zero G.i).symm,(Fin.succ_ne_zero G.j).symm,(Fin.succ_ne_zero G.k).symm,
      (Fin.succ_injective _).ne G.hij,(Fin.succ_injective _).ne G.hik,
      (Fin.succ_injective _).ne G.hjk⟩
  obtain ⟨Y',Z',m',_,hp'⟩ := product_reorder_mirrors m f he hp
  have hle : capScore G ≤ 2 := (cap_lower_bound G m').trans_eq hp'
  obtain ⟨t,ht,ht'⟩ := exists_folded_cap_triangle G ha
  have hge : 2 ≤ capScore G := (hl t ht).trans_eq ht'
  have hc : CarriedByEdge v 2 (productCapCarrier G) S := ⟨c,d,X,Y,Z,ha,m,he,hp,hl⟩
  obtain ⟨r,_,hr⟩ := physicalRow_of_product_cap_carrier G (by norm_num)
    (le_antisymm hle hge) clock hc
  exact ⟨r,hr⟩

/-- At clock two, the possible contact rows are the apex, an active
cap at equal price, and the two width ties. Mirror-order changes and active
label reversal do not require a second row for the same minimizing hull. -/
theorem completeProductEndpointCensus {v : Face → Point} (G : ProductGeometry v)
    (clock : firstActive v = 2) :
    ∃ n, 0 < n ∧ n ≤ 6 ∧ ∃ rows : Fin n → Rigidity.PhysicalRow v G.independent 2 (by norm_num),
      Rigidity.CompleteFirstActiveCensus v G.independent 2 (by norm_num) rows := by
  apply enumerateOrdinaryHullRows G.independent (by norm_num)
  · simpa using clock
  intro S hS
  obtain ⟨a,b,c,d,X,Y,Z,ha,m,he,hp,hl⟩ := minimizingContactSet_iff_marked.mp hS
  rcases nonright_pairs_of_product G (ActiveEdge.nonRightFacePair ha) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact solve_apex G clock ha m he hp
  · exact solve_apex G clock (active_swap ha) (MarkedTriangle.swapMark m) he hp
  · exact solve_cap G clock ha m he hp hl
  · exact solve_cap G clock (active_swap ha) (MarkedTriangle.swapMark m) he hp hl
  · exact solve_width G clock false ha m he hp
  · exact solve_width G clock false (active_swap ha) (MarkedTriangle.swapMark m) he hp
  · exact solve_width G.swapPlanar clock true ha m he hp
  · exact solve_width G.swapPlanar clock true (active_swap ha) (MarkedTriangle.swapMark m) he hp

/-- The two product clock regimes exhaust an arbitrary positive finite clock. -/
theorem completeNormalizedProductCensus {v : Face → Point} (G : ProductGeometry v)
    {L : ℝ} (hL : 0 < L) (clock : firstActive v = (L : WithTop ℝ)) :
    ∃ n, 0 < n ∧ n ≤ 6 ∧ ∃ rows : Fin n → Rigidity.PhysicalRow v G.independent L hL,
      Rigidity.CompleteFirstActiveCensus v G.independent L hL rows := by
  by_cases h : sin (dihedral v G.j.succ G.k.succ) <
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖
  · have e : capScore G = L := WithTop.coe_inj.mp ((earlier_cap_clock G h).symm.trans clock)
    exact completeStrictProductCapCensus G hL e h
  · have h₂ := (firstActive_eq_two_iff_Q_le_sin_beta G).mpr (le_of_not_gt h)
    have e : L = 2 := WithTop.coe_inj.mp (clock.symm.trans (show firstActive v = ((2:ℝ) : WithTop ℝ) by
      simpa using h₂))
    subst L
    exact completeProductEndpointCensus G h₂

end HearingTetrahedra.Wave.FirstArrival
