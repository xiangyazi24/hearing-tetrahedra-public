import HearingTetrahedra.AreaNormals.Volume
import HearingTetrahedra.AreaNormals.Perpendicular

/-!
# Signed tilts at open opposite-edge feet

For a nondegenerate tetrahedron, the direction from an interior point of one edge to an interior
point of the opposite edge has strictly negative products with the outward normals at its
starting edge. At perpendicular feet this selects the normalized negative sum of the two
incident area vectors.
-/

noncomputable section

namespace HearingTetrahedra.AreaNormals

open Matrix WithLp TetraGram
open scoped RealInnerProductSpace

/-- The area vectors with the outward choice of their simultaneous orientation. -/
def outwardAreaVector (w : Face → Point) (i : Face) : Vec :=
  if 0 < signedContent w then -areaVector w i else areaVector w i

/-- The outward normal pairs with an edge difference by the difference of
its endpoint indicators, with a strictly negative coefficient for the
vertex opposite the face in a nondegenerate tetrahedron. -/
theorem outward_dot_sub (w : Face → Point) (i j k : Face) :
    ofLp (w j - w k) ⬝ᵥ outwardAreaVector w i =
      -|signedContent w| / 2 * ((if i = j then 1 else 0) - (if i = k then 1 else 0)) := by
  have hd := normal_inner_sub w i j k
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, normal, ofLp_toLp] at hd
  by_cases h : 0 < signedContent w
  · rw [outwardAreaVector, if_pos h, areaVector, dotProduct_neg,
      dotProduct_smul, smul_eq_mul, hd, abs_of_pos h]
    split_ifs <;> ring
  · rw [outwardAreaVector, if_neg h, areaVector, dotProduct_smul, smul_eq_mul,
      hd, abs_of_nonpos (le_of_not_gt h)]
    split_ifs <;> ring

/-- The four outward area vectors balance under any reindexing of the faces. -/
theorem outward_balance (w : Face → Point) (σ : Equiv.Perm Face) :
    outwardAreaVector w (σ 0) + outwardAreaVector w (σ 1) +
      outwardAreaVector w (σ 2) + outwardAreaVector w (σ 3) = 0 := by
  have hbase : ∑ i, outwardAreaVector w i = 0 := by
    rw [Fin.sum_univ_four]
    by_cases h : 0 < signedContent w
    · simp only [outwardAreaVector, if_pos h, areaVector, faceCross,
        Matrix.cons_val, smul_neg, smul_add]
      abel
    · simp only [outwardAreaVector, if_neg h, areaVector, faceCross,
        Matrix.cons_val, smul_neg, smul_add]
      abel
  simpa only [Fin.sum_univ_four] using (Equiv.sum_comp σ (outwardAreaVector w)).trans hbase

/-- Any three distinct outward area vectors have nonzero determinant in a
nondegenerate tetrahedron. -/
theorem outward_det_ne_zero (w : Face → Point) (hw : AffineIndependent ℝ w)
    {i j k : Face} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    outwardAreaVector w i ⬝ᵥ (outwardAreaVector w j ⨯₃ outwardAreaVector w k) ≠ 0 := by
  have hv := volume_pos w hw
  have hne : areaVector w i ⬝ᵥ (areaVector w j ⨯₃ areaVector w k) ≠ 0 := by
    apply abs_pos.mp
    rw [areaVector_det w hij hik hjk]
    positivity
  by_cases h : 0 < signedContent w
  · simp only [outwardAreaVector, if_pos h]
    rw [LinearMap.map_neg₂, map_neg, neg_neg, neg_dotProduct, neg_ne_zero]
    exact hne
  · simpa only [outwardAreaVector, if_neg h] using hne

/-- Displacement from the point with parameter `s` on edge `σ 2, σ 3`
to the point with parameter `t` on its opposite edge `σ 0, σ 1`. -/
def footDisplacement (w : Face → Point) (σ : Equiv.Perm Face) (s t : ℝ) : Vec :=
  ofLp ((w (σ 0) + t • (w (σ 1) - w (σ 0))) -
    (w (σ 2) + s • (w (σ 3) - w (σ 2))))

/-- The displacement is the sum of the three corresponding edge differences. -/
theorem footDisplacement_eq (w : Face → Point) (σ : Equiv.Perm Face) (s t : ℝ) :
    footDisplacement w σ s t = ofLp (w (σ 0) - w (σ 2)) +
      t • ofLp (w (σ 1) - w (σ 0)) - s • ofLp (w (σ 3) - w (σ 2)) := by
  simp only [footDisplacement, ofLp_sub, ofLp_add, ofLp_smul]
  abel

/-- The displacement pairs with all four outward normals according to the
barycentric coefficients of the two edge points. -/
theorem footDisplacement_products (w : Face → Point) (σ : Equiv.Perm Face) (s t : ℝ) :
    let V := footDisplacement w σ s t
    let d := |signedContent w| / 2
    V ⬝ᵥ outwardAreaVector w (σ 0) = -(1 - t) * d ∧
    V ⬝ᵥ outwardAreaVector w (σ 1) = -t * d ∧
    V ⬝ᵥ outwardAreaVector w (σ 2) = (1 - s) * d ∧
    V ⬝ᵥ outwardAreaVector w (σ 3) = s * d := by
  dsimp only
  rw [footDisplacement_eq]
  simp +decide only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
    outward_dot_sub, σ.injective.eq_iff, if_true, if_false]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- The unit direction from the first edge point to the second. -/
def footDirection (w : Face → Point) (σ : Equiv.Perm Face) (s t : ℝ) : Vec :=
  (len (footDisplacement w σ s t))⁻¹ • footDisplacement w σ s t

/-- If a nonzero axis vector is perpendicular to both face normals, its
cross-product direction is parallel to their common edge. A vector
perpendicular to that axis is therefore perpendicular to their cross product. -/
private theorem dot_cross_of_edge {E A B U : Vec} (hE : E ≠ 0)
    (ha : E ⬝ᵥ A = 0) (hb : E ⬝ᵥ B = 0) (hU : U ⬝ᵥ E = 0) :
    U ⬝ᵥ (A ⨯₃ B) = 0 := by
  have hcross : E ⨯₃ (A ⨯₃ B) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm A E, ha, hb,
      zero_smul, zero_smul, sub_zero]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c • E = A ⨯₃ B := by
    exact not_forall_not.mp fun hh => crossProduct_ne_zero_iff_linearIndependent.mpr
      ((LinearIndependent.pair_iff' hE).mpr hh) hcross
  rw [← hc, dotProduct_smul, smul_eq_mul, hU, mul_zero]

/-- The unit direction perpendicular to an edge is perpendicular to the
cross product of the outward area vectors of its two incident faces. -/
private theorem perpendicular_to_face_cross (w : Face → Point) (hw : AffineIndependent ℝ w)
    {i j k l : Face} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) (U : Vec) (hU : U ⬝ᵥ ofLp (w l - w k) = 0) :
    U ⬝ᵥ (outwardAreaVector w i ⨯₃ outwardAreaVector w j) = 0 := by
  have hE : ofLp (w l - w k) ≠ (0 : Vec) := by
    intro h
    have hn := congrArg (toLp 2) h
    rw [toLp_ofLp] at hn
    change w l - w k = 0 at hn
    exact (hw.injective.ne hkl.symm) (sub_eq_zero.mp hn)
  apply dot_cross_of_edge hE _ _ hU
  · rw [outward_dot_sub, if_neg hil, if_neg hik, sub_self, mul_zero]
  · rw [outward_dot_sub, if_neg hjl, if_neg hjk, sub_self, mul_zero]

/-- For two open opposite-edge feet connected by a perpendicular, the unit
separation direction points inward at the starting edge and outward at the
ending edge. Its negative sum representation gives both signed face tilts. -/
theorem open_feet_signed_tilt (w : Face → Point) (hw : AffineIndependent ℝ w)
    (σ : Equiv.Perm Face) {s t : ℝ} (hs : s ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1)
    (hx : footDisplacement w σ s t ⬝ᵥ ofLp (w (σ 3) - w (σ 2)) = 0)
    (hy : footDisplacement w σ s t ⬝ᵥ ofLp (w (σ 1) - w (σ 0)) = 0) :
    let A := outwardAreaVector w (σ 0)
    let B := outwardAreaVector w (σ 1)
    let C := outwardAreaVector w (σ 2)
    let D := outwardAreaVector w (σ 3)
    let U := footDirection w σ s t
    U ⬝ᵥ U = 1 ∧ U ⬝ᵥ A < 0 ∧ U ⬝ᵥ B < 0 ∧ 0 < U ⬝ᵥ C ∧ 0 < U ⬝ᵥ D ∧
      U = -(len (A + B))⁻¹ • (A + B) ∧
      Real.arcsin (-(A ⬝ᵥ U) / len A) = tilt (areaVector w (σ 0)) (areaVector w (σ 1)) ∧
      Real.arcsin (-(B ⬝ᵥ U) / len B) = tilt (areaVector w (σ 1)) (areaVector w (σ 0)) := by
  dsimp only
  let A := outwardAreaVector w (σ 0)
  let B := outwardAreaVector w (σ 1)
  let C := outwardAreaVector w (σ 2)
  let D := outwardAreaVector w (σ 3)
  let V := footDisplacement w σ s t
  let U := footDirection w σ s t
  change U ⬝ᵥ U = 1 ∧ U ⬝ᵥ A < 0 ∧ U ⬝ᵥ B < 0 ∧ 0 < U ⬝ᵥ C ∧ 0 < U ⬝ᵥ D ∧
      U = -(len (A + B))⁻¹ • (A + B) ∧ _ ∧ _
  have hV : U = (len V)⁻¹ • V := rfl
  have hd : 0 < |signedContent w| / 2 := div_pos (abs_pos.mpr (signedContent_ne_zero w hw)) two_pos
  obtain ⟨hA, hB, hC, hD⟩ := footDisplacement_products w σ s t
  have hVA : V ⬝ᵥ A < 0 := by
    rw [show V ⬝ᵥ A = -(1 - t) * (|signedContent w| / 2) from hA]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr ht.2)) hd
  have hVB : V ⬝ᵥ B < 0 := by
    rw [show V ⬝ᵥ B = -t * (|signedContent w| / 2) from hB]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht.1) hd
  have hVC : 0 < V ⬝ᵥ C := by
    rw [show V ⬝ᵥ C = (1 - s) * (|signedContent w| / 2) from hC]
    exact mul_pos (sub_pos.mpr hs.2) hd
  have hVD : 0 < V ⬝ᵥ D := by
    rw [show V ⬝ᵥ D = s * (|signedContent w| / 2) from hD]
    exact mul_pos hs.1 hd
  have hVne : V ≠ 0 := by
    intro he
    rw [he, zero_dotProduct] at hVA
    exact (lt_irrefl _) hVA
  have hlen := len_pos hVne
  have hu : U ⬝ᵥ U = 1 := by
    rw [hV, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← len_sq]
    field_simp [hlen.ne']
  have ha : U ⬝ᵥ A < 0 := by
    rw [hV, smul_dotProduct, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hlen) hVA
  have hb : U ⬝ᵥ B < 0 := by
    rw [hV, smul_dotProduct, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hlen) hVB
  have hc : 0 < U ⬝ᵥ C := by
    rw [hV, smul_dotProduct, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hlen) hVC
  have hd' : 0 < U ⬝ᵥ D := by
    rw [hV, smul_dotProduct, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hlen) hVD
  have hx' : U ⬝ᵥ ofLp (w (σ 3) - w (σ 2)) = 0 := by
    rw [hV, smul_dotProduct, smul_eq_mul, hx, mul_zero]
  have hy' : U ⬝ᵥ ofLp (w (σ 1) - w (σ 0)) = 0 := by
    rw [hV, smul_dotProduct, smul_eq_mul, hy, mul_zero]
  have hne {a b : Face} (h : a ≠ b) : σ a ≠ σ b := σ.injective.ne h
  have hxAB : U ⬝ᵥ (A ⨯₃ B) = 0 :=
    perpendicular_to_face_cross w hw (i := σ 0) (j := σ 1) (k := σ 2) (l := σ 3)
      (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide)) U hx'
  have hxCD : U ⬝ᵥ (C ⨯₃ D) = 0 :=
    perpendicular_to_face_cross w hw (i := σ 2) (j := σ 3) (k := σ 0) (l := σ 1)
      (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide)) U hy'
  have hbal : A + B + C + D = 0 := outward_balance w σ
  have hdet : A ⬝ᵥ (B ⨯₃ C) ≠ 0 :=
    outward_det_ne_zero w hw (i := σ 0) (j := σ 1) (k := σ 2)
      (hne (by decide)) (hne (by decide)) (hne (by decide))
  obtain ⟨hdir, htilt⟩ := signed_tilt hbal hdet hu hxAB hxCD ha hb
  have hbal' : B + A + C + D = 0 := by rw [add_comm B A]; exact hbal
  have hdet' : B ⬝ᵥ (A ⨯₃ C) ≠ 0 :=
    outward_det_ne_zero w hw (i := σ 1) (j := σ 0) (k := σ 2)
      (hne (by decide)) (hne (by decide)) (hne (by decide))
  have hxBA : U ⬝ᵥ (B ⨯₃ A) = 0 := by
    rw [← cross_anticomm A B, dotProduct_neg, hxAB, neg_zero]
  have htilt' := (signed_tilt hbal' hdet' hu hxBA hxCD hb ha).2
  refine ⟨hu, ha, hb, hc, hd', hdir, htilt.trans ?_, htilt'.trans ?_⟩
  · by_cases h : 0 < signedContent w
    · simp only [A, B, outwardAreaVector, if_pos h, tilt_neg]
    · simp only [A, B, outwardAreaVector, if_neg h]
  · by_cases h : 0 < signedContent w
    · simp only [A, B, outwardAreaVector, if_pos h, tilt_neg]
    · simp only [A, B, outwardAreaVector, if_neg h]

end HearingTetrahedra.AreaNormals
