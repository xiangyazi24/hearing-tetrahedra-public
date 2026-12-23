import HearingTetrahedra.Wave.OrbitCover.PlanarCoverMetric
import HearingTetrahedra.FirstActive.PlanarHinges
import HearingTetrahedra.FirstActive.ContactSet

/-! # The planar contact witness

The edge incidences here are taken from the planar hinge certificate on the
hull, not inferred from the analytic row owner. A different feasible
triangle with the same hull has the same three vertices and must start at the
active one.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.WedgeBounds
open HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open PlanarHingeConfig
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.OrbitCover

private theorem bary_affine_combo (v : Face → Point) (i : Face) (x y : Point) (a b : ℝ)
    (hab : a + b = 1) : bary v i (a • x + b • y) = a * bary v i x + b * bary v i y := by
  have hvec : a • x + b • y - v 0 = a • (x - v 0) + b • (y - v 0) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  calc
    _ = (a + b) * (if i = 0 then (1 : ℝ) else 0) +
        (a * ⟪grad v i, x - v 0⟫ + b * ⟪grad v i, y - v 0⟫) := by
      simp only [bary, hvec, inner_add_right, real_inner_smul_right, hab, one_mul]
    _ = _ := by simp only [bary]; ring

private theorem corner_outside_segment {v : Face → Point} {i : Face} {x y z : Point}
    (hy : Inside v y) (hz : Inside v z)
    (hx : i ∈ faces v x) (hiy : i ∉ faces v y) (hiz : i ∉ faces v z) :
    x ∉ segment ℝ y z := by
  have yp : 0 < bary v i y :=
    lt_of_le_of_ne (hy i) (fun h => hiy (mem_faces.mpr h.symm))
  have zp : 0 < bary v i z :=
    lt_of_le_of_ne (hz i) (fun h => hiz (mem_faces.mpr h.symm))
  rintro ⟨u, w, hu, hw, hs, he⟩
  rw [mem_faces, ← he, bary_affine_combo v i y z u w hs] at hx
  have pos : 0 < u * bary v i y + w * bary v i z := by
    by_cases h : 0 < u
    · exact add_pos_of_pos_of_nonneg (mul_pos h yp) (mul_nonneg hw (hz i))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu (hy i)) (mul_pos (by linarith) zp)
  exact pos.ne' hx

/-- Each vertex has its own supporting face and lies off the opposite leg. -/
theorem planar_hinge_opposite_sides {v : Face → Point} {a b c d : Face} {X Y Z : Point}
    (h : PlanarHingeCertificate v a b c d X Y Z) :
    X ∉ segment ℝ Y Z ∧ Y ∉ segment ℝ Z X ∧ Z ∉ segment ℝ X Y := by
  have hX := h.billiard.inside X (by simp)
  have hY := h.billiard.inside Y (by simp)
  have hZ := h.billiard.inside Z (by simp)
  refine ⟨corner_outside_segment hY hZ (i := b) ?_ ?_ ?_,
    corner_outside_segment hZ hX (i := c) ?_ ?_ ?_,
    corner_outside_segment hX hY (i := d) ?_ ?_ ?_⟩
  all_goals
    simp [h.faces_X, h.faces_Y, h.faces_Z, h.four.ab.symm, h.four.ac.symm,
      h.four.ad.symm, h.four.bc, h.four.bc.symm, h.four.bd, h.four.bd.symm,
      h.four.cd, h.four.cd.symm]

/-- The labelled contact triangle is noncollinear. -/
theorem planar_hinge_affineIndependent {v : Face → Point} {a b c d : Face} {X Y Z : Point}
    (h : PlanarHingeCertificate v a b c d X Y Z) : AffineIndependent ℝ ![X, Y, Z] := by
  obtain ⟨hX, hY, hZ⟩ := planar_hinge_opposite_sides h
  apply affineIndependent_iff_not_collinear_set.mpr
  intro col
  rcases col.wbtw_or_wbtw_or_wbtw with h₁ | h₂ | h₃
  · exact hY (mem_segment_iff_wbtw.mpr (wbtw_comm.mp h₁))
  · exact hZ (mem_segment_iff_wbtw.mpr (wbtw_comm.mp h₂))
  · exact hX (mem_segment_iff_wbtw.mpr (wbtw_comm.mp h₃))

private theorem not_active_at_image_pair {v : Face → Point} {x : Point} {a b : Face}
    (h : faces v x = {a, b}) (hi : ImageAngle (dihedral v a b)) :
    ¬ ActiveContact v x := by
  rintro ⟨i, j, he, hix, hjx⟩
  rw [h] at hix hjx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hix hjx
  rcases hix with rfl | rfl <;> rcases hjx with rfl | rfl
  · exact he.1 rfl
  · exact he.2 hi
  · exact he.2 (by rwa [dihedral_comm])
  · exact he.1 rfl

private def vertices (q : Triple) : Set Point := {q.1, q.2.1, q.2.2}

private theorem same_cycle_vertices {q r : Triple} (h : SameContactCycle q r) :
    vertices q = vertices r := by
  induction h with
  | refl => rfl
  | rotate12 =>
    ext p
    simp only [vertices, rotateContact12, mem_insert_iff, mem_singleton_iff]
    tauto
  | rotate23 =>
    ext p
    simp only [vertices, rotateContact23, mem_insert_iff, mem_singleton_iff]
    tauto
  | flip =>
    ext p
    simp only [vertices, flipContact, mem_insert_iff, mem_singleton_iff]
    tauto
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Any feasible witness on this hull gives the two ordered words
starting at the active vertex, and no rotated word can start elsewhere. -/
theorem feasible_planar_orders {v : Face → Point} {a b c d : Face} {X Y Z : Point}
    (h : PlanarHingeCertificate v a b c d X Y Z) {q : Triple}
    (f : FeasibleTriangle v q) (he : contactSet q = contactSet (X, Y, Z)) :
    q = (X, Y, Z) ∨ q = (X, Z, Y) := by
  have hs := (contactSet_eq_iff_of_nondegenerate (q := (X,Y,Z)) (u := q)
    (planar_hinge_affineIndependent h)).mp he.symm
  have hv := same_cycle_vertices hs
  have h0 : q.1 = X ∨ q.1 = Y ∨ q.1 = Z := by
    have hm : q.1 ∈ vertices q := by simp [vertices]
    rw [← hv] at hm
    simpa only [vertices, mem_insert_iff, mem_singleton_iff] using hm
  have hX : q.1 = X := by
    rcases h0 with h0 | h0 | h0
    · exact h0
    · exact False.elim (not_active_at_image_pair h.faces_Y h.image_ac (h0 ▸ f.2.2.2.1))
    · exact False.elim (not_active_at_image_pair h.faces_Z h.image_ad (h0 ▸ f.2.2.2.1))
  have hY : Y = q.1 ∨ Y = q.2.1 ∨ Y = q.2.2 := by
    have hm : Y ∈ vertices (X,Y,Z) := by simp [vertices]
    rw [hv] at hm
    simpa only [vertices, mem_insert_iff, mem_singleton_iff] using hm
  have hZ : Z = q.1 ∨ Z = q.2.1 ∨ Z = q.2.2 := by
    have hm : Z ∈ vertices (X,Y,Z) := by simp [vertices]
    rw [hv] at hm
    simpa only [vertices, mem_insert_iff, mem_singleton_iff] using hm
  have hi := planar_hinge_affineIndependent h
  have hXY : X ≠ Y := hi.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have hXZ : X ≠ Z := hi.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have hYZ : Y ≠ Z := hi.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  obtain ⟨q₀,q₁,q₂⟩ := q
  dsimp only at hX hY hZ
  subst q₀
  rcases hY with hY | hY | hY <;> rcases hZ with hZ | hZ | hZ
  all_goals first
    | exact False.elim (hXY hY.symm)
    | exact False.elim (hXZ hZ.symm)
    | exact False.elim (hYZ (hY.trans hZ.symm))
    | exact Or.inl (Prod.ext rfl (Prod.ext hY.symm hZ.symm))
    | exact Or.inr (Prod.ext rfl (Prod.ext hZ.symm hY.symm))

/-- The Carries witness on the planar hull has one of the two oriented
orders, with strictly positive gaps. A different analytic row is not used
to select the witness. -/
theorem carries_planar_witness {v : Face → Point} {a b c d : Face} {X Y Z : Point}
    (h : PlanarHingeCertificate v a b c d X Y Z) {K : Set Path} {L : ℝ}
    (hk : K ∈ carriers v L) (hc : Carries v L K (contactSet (X,Y,Z))) :
    ∃ y ∈ K, ∃ s t u : ℝ, s < t ∧ t < u ∧ u < s+L ∧
      y s = X ∧ ((y t = Y ∧ y u = Z) ∨ (y t = Z ∧ y u = Y)) ∧
      dist (y s) (y t) + dist (y t) (y u) + dist (y u) (y s) = L := by
  obtain ⟨q, hh, hf, len, y, hy, s, t, u, hst, htu, hus, hs, ht, hu⟩ := hc
  have orders := feasible_planar_orders h hf hh
  have per := PeriodicRay.periodic (carrier_subset hk hy)
  have hi := planar_hinge_affineIndependent h
  have hXY : X ≠ Y := hi.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have hXZ : X ≠ Z := hi.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have hYZ : Y ≠ Z := hi.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have close {A B C : Point} (hs' : y s = A) (ht' : y t = B) (hu' : y u = C)
      (hab : A ≠ B) (hbc : B ≠ C) (hca : C ≠ A) :
      s < t ∧ t < u ∧ u < s+L := by
    refine ⟨lt_of_le_of_ne hst ?_, lt_of_le_of_ne htu ?_, lt_of_le_of_ne hus ?_⟩
    · intro e
      exact hab (hs'.symm.trans ((congrArg y e).trans ht'))
    · intro e
      exact hbc (ht'.symm.trans ((congrArg y e).trans hu'))
    · intro e
      exact hca (hu'.symm.trans ((congrArg y e).trans ((per s).trans hs')))
  have plen : dist (y s) (y t) + dist (y t) (y u) + dist (y u) (y s) = L := by
    rw [hs, ht, hu]
    exact len
  rcases orders with rfl | rfl
  · exact ⟨y, hy, s, t, u, (close hs ht hu hXY hYZ hXZ.symm).1,
      (close hs ht hu hXY hYZ hXZ.symm).2.1, (close hs ht hu hXY hYZ hXZ.symm).2.2,
      hs, Or.inl ⟨ht, hu⟩, plen⟩
  · exact ⟨y, hy, s, t, u, (close hs ht hu hXZ hYZ.symm hXY.symm).1,
      (close hs ht hu hXZ hYZ.symm hXY.symm).2.1, (close hs ht hu hXZ hYZ.symm hXY.symm).2.2,
      hs, Or.inr ⟨ht, hu⟩, plen⟩

end HearingTetrahedra.Wave.OrbitCover
