import HearingTetrahedra.FirstActive.ProductEndpoint.AltitudeCase

/-!
# The first active clock of a product tetrahedron

In height-one normalization the cap triangle is strictly earlier than two exactly when its
planar sine is smaller than the planar resultant `Q`.  Otherwise the four reflection bounds give
first active time two.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive.ProductEndpoint

open FirstActive
open FourFacePaths TetraGram WedgeBounds
open InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace

/-- An active edge is in particular nonright. -/
theorem ActiveEdge.nonRightFacePair {v : Face → Point} {a b : Face}
    (h : ActiveEdge v a b) : NonRightFacePair v a b := by
  refine ⟨h.1, ?_⟩
  intro he
  apply h.2
  refine ⟨2, by decide, ?_⟩
  rw [he]
  norm_num

/-- Reselecting two corners of a triangle from its original three corners
cannot increase the perimeter. -/
theorem trianglePerimeter_reselect_le (t : Triple) {Y Z : Point}
    (hY : Y = t.1 ∨ Y = t.2.1 ∨ Y = t.2.2)
    (hZ : Z = t.1 ∨ Z = t.2.1 ∨ Z = t.2.2) :
    trianglePerimeter (t.1, Y, Z) ≤ trianglePerimeter t := by
  have hxyz := dist_triangle t.1 t.2.1 t.2.2
  have hxzy := dist_triangle t.1 t.2.2 t.2.1
  have hyxz := dist_triangle t.2.1 t.1 t.2.2
  have hnxy : 0 ≤ dist t.1 t.2.1 := dist_nonneg
  have hnyz : 0 ≤ dist t.2.1 t.2.2 := dist_nonneg
  have hnzx : 0 ≤ dist t.2.2 t.1 := dist_nonneg
  rcases hY with rfl | rfl | rfl <;> rcases hZ with rfl | rfl | rfl <;>
    simp only [trianglePerimeter, dist_self, zero_add, add_zero, dist_comm] at * <;>
    linarith

/-- A feasible triangle has an explicit four-label contact scheme at its active
first corner, after reselecting the other two corners without increasing its
perimeter. -/
theorem exists_markedTriangle_of_feasible {v : Face → Point} {t : Triple}
    (ht : FeasibleTriangle v t) :
    ∃ (s : Triple) (a b c d : Face), Four a b c d ∧ ActiveEdge v a b ∧
      MarkedTriangle v a b c d s.1 s.2.1 s.2.2 ∧ s.1 = t.1 ∧
      trianglePerimeter s ≤ trianglePerimeter t := by
  rcases ht with ⟨hx, hy, hz, hactive, hall⟩
  obtain ⟨a, b, hab, hxa, hxb⟩ := hactive
  obtain ⟨c, d, hcd, hc⟩ := opposite_pair hab.1
  have hc' : c ∉ ({a, b} : Finset Face) := by
    apply Finset.mem_compl.mp
    rw [hc]
    exact Finset.mem_insert_self c {d}
  have hd' : d ∉ ({a, b} : Finset Face) := by
    apply Finset.mem_compl.mp
    rw [hc]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
  have hac : a ≠ c := by rintro rfl; exact hc' (Finset.mem_insert_self _ _)
  have had : a ≠ d := by rintro rfl; exact hd' (Finset.mem_insert_self _ _)
  have hbc : b ≠ c := by rintro rfl; exact hc' (by simp)
  have hbd : b ≠ d := by rintro rfl; exact hd' (by simp)
  have hfour : Four a b c d := ⟨hab.1, hac, had, hbc, hbd, hcd⟩
  have choose (i : Face) : ∃ p : Point,
      (p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) ∧ Inside v p ∧ i ∈ faces v p := by
    rcases hall i with hi | hi | hi
    · exact ⟨t.1, Or.inl rfl, hx, hi⟩
    · exact ⟨t.2.1, Or.inr (Or.inl rfl), hy, hi⟩
    · exact ⟨t.2.2, Or.inr (Or.inr rfl), hz, hi⟩
  obtain ⟨Y, hYs, hYi, hYc⟩ := choose c
  obtain ⟨Z, hZs, hZi, hZd⟩ := choose d
  exact ⟨(t.1, Y, Z), a, b, c, d, hfour, hab,
    ⟨hfour, hx, hYi, hZi, hxa, hxb, hYc, hZd⟩, rfl,
    trianglePerimeter_reselect_le t hYs hZs⟩

/-- Exchange the two faces marking the first corner of a contact scheme. -/
theorem MarkedTriangle.swapMark {v : Face → Point} {a b c d : Face} {X Y Z : Point}
    (t : MarkedTriangle v a b c d X Y Z) : MarkedTriangle v b a c d X Y Z where
  four := ⟨t.four.ab.symm, t.four.bc, t.four.bd, t.four.ac, t.four.ad, t.four.cd⟩
  insideX := t.insideX
  insideY := t.insideY
  insideZ := t.insideZ
  xa := t.xb
  xb := t.xa
  yc := t.yc
  zd := t.zd

/-- Four distinct labels determine their complementary pair up to order. -/
theorem Four.complement_eq_or_swap {a b c d c' d' : Face}
    (f : Four a b c d) (f' : Four a b c' d') :
    (c = c' ∧ d = d') ∨ (c = d' ∧ d = c') := by
  have hc : c' = c ∨ c' = d := by
    rcases f.cases c' with h | h | h | h
    · exact (f'.ac h.symm).elim
    · exact (f'.bc h.symm).elim
    · exact Or.inl h
    · exact Or.inr h
  have hd : d' = c ∨ d' = d := by
    rcases f.cases d' with h | h | h | h
    · exact (f'.ad h.symm).elim
    · exact (f'.bd h.symm).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · exact (f'.cd (hc.trans hd.symm)).elim
  · exact Or.inl ⟨hc.symm, hd.symm⟩
  · exact Or.inr ⟨hd.symm, hc.symm⟩
  · exact (f'.cd (hc.trans hd.symm)).elim

/-- Exchange the two mirror faces and their contact points. -/
theorem MarkedTriangle.swapMirrors {v : Face → Point} {a b c d : Face} {X Y Z : Point}
    (t : MarkedTriangle v a b c d X Y Z) : MarkedTriangle v a b d c X Z Y where
  four := ⟨t.four.ab, t.four.ad, t.four.ac, t.four.bd, t.four.bc, t.four.cd.symm⟩
  insideX := t.insideX
  insideY := t.insideZ
  insideZ := t.insideY
  xa := t.xa
  xb := t.xb
  yc := t.zd
  zd := t.yc

/-- Exchanging the two nonmarked corners preserves triangle perimeter. -/
theorem trianglePerimeter_mirror_swap (t : Triple) :
    trianglePerimeter (t.1, t.2.2, t.2.1) = trianglePerimeter t := by
  simp only [trianglePerimeter, dist_comm]
  ring

/-- The cap bound is at least two when the planar resultant does not exceed
the planar sine. -/
theorem two_le_cap_triangle {v : Face → Point} (G : ProductGeometry v)
    (h : ‖altitudeNormals v G.j + altitudeNormals v G.k‖ ≤
      Real.sin (dihedral v G.j.succ G.k.succ))
    {X Y Z : Point} (t : MarkedTriangle v 0 G.i.succ G.j.succ G.k.succ X Y Z) :
    2 ≤ trianglePerimeter (X, Y, Z) := by
  have hb := cap_lower_bound G t
  have hq : 0 < ‖altitudeNormals v G.j + altitudeNormals v G.k‖ :=
    norm_pos_iff.mpr (product_planar_ne_zero G)
  calc
    2 = 2 * ‖altitudeNormals v G.j + altitudeNormals v G.k‖ *
        ‖altitudeNormals v G.j + altitudeNormals v G.k‖⁻¹ := by field_simp
    _ ≤ 2 * Real.sin (dihedral v G.j.succ G.k.succ) *
        ‖altitudeNormals v G.j + altitudeNormals v G.k‖⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
        (inv_nonneg.mpr hq.le)
    _ ≤ trianglePerimeter (X, Y, Z) := hb

/-- At a right-mirror cross-width mark, the product width hypothesis gives
perimeter at least two. -/
theorem two_le_cross_triangle {v : Face → Point} (G : ProductGeometry v)
    {l m : Fin 3} (hl : l = G.j ∨ l = G.k) (hm : m = G.j ∨ m = G.k)
    {X Y Z : Point} (t : MarkedTriangle v 0 l.succ G.i.succ m.succ X Y Z) :
    2 ≤ trianglePerimeter (X, Y, Z) := by
  have hb := two_mul_pairWidth_le_triangle G l m hl hm t
  rw [← pairWidth_zero_succ] at hb
  have hw : 1 ≤ pairWidth v 0 l.succ :=
    G.width.trans (width_le_pair v 0 l.succ (Fin.succ_ne_zero l).symm)
  nlinarith

/-- If `Q ≤ sin β`, every admissible active triangle on the normalized product
has perimeter at least two. -/
theorem two_le_triangle_of_product {v : Face → Point} (G : ProductGeometry v)
    (h : ‖altitudeNormals v G.j + altitudeNormals v G.k‖ ≤
      Real.sin (dihedral v G.j.succ G.k.succ))
    {t : Triple} (ht : FeasibleTriangle v t) : 2 ≤ trianglePerimeter t := by
  obtain ⟨s, a, b, c, d, hfour, hact, tm, -, hper⟩ :=
    exists_markedTriangle_of_feasible ht
  suffices 2 ≤ trianglePerimeter s from this.trans hper
  rcases nonright_pairs_of_product G (ActiveEdge.nonRightFacePair hact) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases Four.complement_eq_or_swap tm.four
      (show Four G.j.succ G.k.succ G.i.succ 0 from
        ⟨by simpa using G.hjk, by simpa using G.hij.symm, Fin.succ_ne_zero G.j,
          by simpa using G.hik.symm, Fin.succ_ne_zero G.k, Fin.succ_ne_zero G.i⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact product_altitude_lower_bound G tm
    · rw [← trianglePerimeter_mirror_swap s]
      exact product_altitude_lower_bound G (MarkedTriangle.swapMirrors tm)
  · rcases Four.complement_eq_or_swap tm.four
      (show Four G.k.succ G.j.succ G.i.succ 0 from
        ⟨by simpa using G.hjk.symm, by simpa using G.hik.symm, Fin.succ_ne_zero G.k,
          by simpa using G.hij.symm, Fin.succ_ne_zero G.j, Fin.succ_ne_zero G.i⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact product_altitude_lower_bound G.swapPlanar tm
    · rw [← trianglePerimeter_mirror_swap s]
      exact product_altitude_lower_bound G.swapPlanar (MarkedTriangle.swapMirrors tm)
  · rcases Four.complement_eq_or_swap tm.four
      (show Four 0 G.i.succ G.j.succ G.k.succ from
        ⟨(Fin.succ_ne_zero G.i).symm, (Fin.succ_ne_zero G.j).symm,
          (Fin.succ_ne_zero G.k).symm, (Fin.succ_injective _).ne G.hij,
          (Fin.succ_injective _).ne G.hik, (Fin.succ_injective _).ne G.hjk⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact two_le_cap_triangle G h tm
    · rw [← trianglePerimeter_mirror_swap s]
      exact two_le_cap_triangle G h (MarkedTriangle.swapMirrors tm)
  · rcases Four.complement_eq_or_swap tm.four
      (show Four G.i.succ 0 G.j.succ G.k.succ from
        ⟨Fin.succ_ne_zero G.i, (Fin.succ_injective _).ne G.hij,
          (Fin.succ_injective _).ne G.hik, (Fin.succ_ne_zero G.j).symm,
          (Fin.succ_ne_zero G.k).symm, (Fin.succ_injective _).ne G.hjk⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact two_le_cap_triangle G h (MarkedTriangle.swapMark tm)
    · rw [← trianglePerimeter_mirror_swap s]
      exact two_le_cap_triangle G h
        (MarkedTriangle.swapMark (MarkedTriangle.swapMirrors tm))
  · rcases Four.complement_eq_or_swap tm.four
      (show Four 0 G.j.succ G.i.succ G.k.succ from
        ⟨(Fin.succ_ne_zero G.j).symm, (Fin.succ_ne_zero G.i).symm,
          (Fin.succ_ne_zero G.k).symm, (Fin.succ_injective _).ne G.hij.symm,
          (Fin.succ_injective _).ne G.hjk, (Fin.succ_injective _).ne G.hik⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact two_le_cross_triangle G (Or.inl rfl) (Or.inr rfl) tm
    · rw [← trianglePerimeter_mirror_swap s]
      exact two_le_cross_triangle G (Or.inl rfl) (Or.inr rfl) (MarkedTriangle.swapMirrors tm)
  · rcases Four.complement_eq_or_swap tm.four
      (show Four G.j.succ 0 G.i.succ G.k.succ from
        ⟨Fin.succ_ne_zero G.j, (Fin.succ_injective _).ne G.hij.symm,
          (Fin.succ_injective _).ne G.hjk, (Fin.succ_ne_zero G.i).symm,
          (Fin.succ_ne_zero G.k).symm, (Fin.succ_injective _).ne G.hik⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact two_le_cross_triangle G (Or.inl rfl) (Or.inr rfl) (MarkedTriangle.swapMark tm)
    · rw [← trianglePerimeter_mirror_swap s]
      exact two_le_cross_triangle G (Or.inl rfl) (Or.inr rfl)
        (MarkedTriangle.swapMark (MarkedTriangle.swapMirrors tm))
  · rcases Four.complement_eq_or_swap tm.four
      (show Four 0 G.k.succ G.i.succ G.j.succ from
        ⟨(Fin.succ_ne_zero G.k).symm, (Fin.succ_ne_zero G.i).symm,
          (Fin.succ_ne_zero G.j).symm, (Fin.succ_injective _).ne G.hik.symm,
          (Fin.succ_injective _).ne G.hjk.symm, (Fin.succ_injective _).ne G.hij⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact two_le_cross_triangle G (Or.inr rfl) (Or.inl rfl) tm
    · rw [← trianglePerimeter_mirror_swap s]
      exact two_le_cross_triangle G (Or.inr rfl) (Or.inl rfl) (MarkedTriangle.swapMirrors tm)
  · rcases Four.complement_eq_or_swap tm.four
      (show Four G.k.succ 0 G.i.succ G.j.succ from
        ⟨Fin.succ_ne_zero G.k, (Fin.succ_injective _).ne G.hik.symm,
          (Fin.succ_injective _).ne G.hjk.symm, (Fin.succ_ne_zero G.i).symm,
          (Fin.succ_ne_zero G.j).symm, (Fin.succ_injective _).ne G.hij⟩) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact two_le_cross_triangle G (Or.inr rfl) (Or.inl rfl) (MarkedTriangle.swapMark tm)
    · rw [← trianglePerimeter_mirror_swap s]
      exact two_le_cross_triangle G (Or.inr rfl) (Or.inl rfl)
        (MarkedTriangle.swapMark (MarkedTriangle.swapMirrors tm))

/-- The normalized product has first active time two exactly in the branch
`Q ≤ sin β`; the opposite strict inequality gives the earlier cap triangle. -/
theorem firstActive_eq_two_iff_Q_le_sin_beta {v : Face → Point} (G : ProductGeometry v) :
    firstActive v = 2 ↔ ‖altitudeNormals v G.j + altitudeNormals v G.k‖ ≤
      Real.sin (dihedral v G.j.succ G.k.succ) := by
  constructor
  · intro hfirst
    by_contra! h
    have hlt := firstActive_lt_two_of_sin_beta_lt_Q G h
    rw [hfirst] at hlt
    exact lt_irrefl _ hlt
  · intro h
    apply le_antisymm (firstActive_le_two_of_productGeometry G)
    obtain ⟨t, ht, _⟩ := exists_product_triangle_eq_two G
    obtain ⟨m, hm, he, _⟩ := exists_firstActive_minimizer G.independent ⟨t, ht⟩
    rw [he]
    exact WithTop.coe_le_coe.mpr (two_le_triangle_of_product G h hm)

end HearingTetrahedra.FirstActive.ProductEndpoint
