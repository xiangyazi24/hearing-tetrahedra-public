import HearingTetrahedra.PairedAreas.Rectangle
import HearingTetrahedra.HeatEdge
import HearingTetrahedra.AreaNormals.Volume

/-!
# Congruence from paired face areas and the heat edge coefficient

The remaining transverse sign of the paired face vectors is reduced to the rectangle inequality
for the kernel. The common volume fixes the square of the transverse inner product. In the
balanced cases an equal-area pair can be interchanged.
-/

noncomputable section

namespace HearingTetrahedra.PairedAreas

open TetraGram Matrix WithLp
open scoped RealInnerProductSpace

/-- The length of the resultant, the axial components, and the squared
transverse lengths of the two pairs. The second pair is taken with opposite
orientation so that both pairs have the same resultant. -/
private structure PairShape where
  length : ℝ
  a : ℝ
  b : ℝ
  p : ℝ
  r : ℝ
  q : ℝ
  s : ℝ

/-- The paired shape computed from the four squared areas and the first
within-pair inner product. -/
private def shapeOf (x : Face → ℝ) (g : ℝ) : PairShape :=
  let w := x 0 + x 1 + 2 * g
  let R := Real.sqrt w
  let h := (w - x 2 - x 3) / 2
  let p := (x 0 + g) / R
  let r := (x 1 + g) / R
  let q := (x 2 + h) / R
  let s := (x 3 + h) / R
  ⟨R, x 0 - p ^ 2, x 2 - q ^ 2, p, r, q, s⟩

/-- The Gram entries in the paired shape, with (t) the inner product
of the transverse vectors of the first face of each oriented pair. -/
private structure PairShape.Fits (S : PairShape) (A : FaceGram) (t : ℝ) : Prop where
  length_pos : 0 < S.length
  left_pos : 0 < S.a
  right_pos : 0 < S.b
  left_sum : S.p + S.r = S.length
  norm0 : A.area 0 ^ 2 = S.a + S.p ^ 2
  norm1 : A.area 1 ^ 2 = S.a + S.r ^ 2
  norm2 : A.area 2 ^ 2 = S.b + S.q ^ 2
  norm3 : A.area 3 ^ 2 = S.b + S.s ^ 2
  gram01 : A.gram 0 1 = S.p * S.r - S.a
  gram23 : A.gram 2 3 = S.q * S.s - S.b
  gram02 : A.gram 0 2 = -(S.p * S.q + t)
  gram03 : A.gram 0 3 = -(S.p * S.s - t)
  gram12 : A.gram 1 2 = -(S.r * S.q - t)
  gram13 : A.gram 1 3 = -(S.r * S.s + t)

/-- The balance equations written in the six distinct off-diagonal entries. -/
private theorem paired_rows (A : FaceGram) :
    A.area 0 ^ 2 + A.gram 0 1 + A.gram 0 2 + A.gram 0 3 = 0 ∧
    A.gram 0 1 + A.area 1 ^ 2 + A.gram 1 2 + A.gram 1 3 = 0 ∧
    A.gram 0 2 + A.gram 1 2 + A.area 2 ^ 2 + A.gram 2 3 = 0 ∧
    A.gram 0 3 + A.gram 1 3 + A.gram 2 3 + A.area 3 ^ 2 = 0 := by
  have h := A.balance
  simp only [Fin.sum_univ_four] at h
  exact ⟨by simpa only [A.diag] using h 0,
    by simpa only [A.diag, A.symm 1 0] using h 1,
    by simpa only [A.diag, A.symm 2 0, A.symm 2 1] using h 2,
    by simpa only [A.diag, A.symm 3 0, A.symm 3 1, A.symm 3 2] using h 3⟩

/-- A strictly positive two-vector Gram minor forces a positive squared resultant. -/
private theorem resultant_pos {x y g : ℝ} (hx : 0 < x) (hm : 0 < x * y - g ^ 2) :
    0 < x + y + 2 * g := by
  apply (mul_pos_iff_of_pos_left hx).mp
  nlinarith only [hm, sq_nonneg (x + g)]

/-- The Gram minor divided by the squared resultant is the positive transverse norm square. -/
private theorem transverse_pos {x y g R : ℝ} (hR : 0 < R) (hw : R ^ 2 = x + y + 2 * g)
    (hm : 0 < x * y - g ^ 2) : 0 < x - ((x + g) / R) ^ 2 := by
  apply (mul_pos_iff_of_pos_left (pow_pos hR 2)).mp
  have hp : ((x + g) / R) ^ 2 * R ^ 2 = (x + g) ^ 2 := by
    rw [← mul_pow, div_mul_cancel₀ _ hR.ne']
  have he : R ^ 2 * (x - ((x + g) / R) ^ 2) = x * y - g ^ 2 := by
    linear_combination x * hw - hp
  rwa [he]

/-- Every balanced Gram matrix with positive opposite minors has the paired
shape computed from its areas and first within-pair entry. -/
private theorem shape_fits (A : FaceGram)
    (hm01 : 0 < A.area 0 ^ 2 * A.area 1 ^ 2 - A.gram 0 1 ^ 2)
    (hm23 : 0 < A.area 2 ^ 2 * A.area 3 ^ 2 - A.gram 2 3 ^ 2) :
    let S := shapeOf (fun i => A.area i ^ 2) (A.gram 0 1)
    S.Fits A (-A.gram 0 2 - S.p * S.q) := by
  let x : Face → ℝ := fun i => A.area i ^ 2
  let g := A.gram 0 1
  let h := A.gram 2 3
  let w := x 0 + x 1 + 2 * g
  let R := Real.sqrt w
  let p := (x 0 + g) / R
  let r := (x 1 + g) / R
  let q := (x 2 + h) / R
  let s := (x 3 + h) / R
  let a := x 0 - p ^ 2
  let b := x 2 - q ^ 2
  let t := -A.gram 0 2 - p * q
  obtain ⟨h0, h1, h2, h3⟩ := paired_rows A
  change x 0 + g + A.gram 0 2 + A.gram 0 3 = 0 at h0
  change g + x 1 + A.gram 1 2 + A.gram 1 3 = 0 at h1
  change A.gram 0 2 + A.gram 1 2 + x 2 + h = 0 at h2
  change A.gram 0 3 + A.gram 1 3 + h + x 3 = 0 at h3
  have hw : 0 < w := resultant_pos (pow_pos (A.pos 0) 2) hm01
  have hR : 0 < R := Real.sqrt_pos.2 hw
  have hR2 : R ^ 2 = w := Real.sq_sqrt hw.le
  have hother : x 2 + x 3 + 2 * h = w := by
    change x 2 + x 3 + 2 * h = x 0 + x 1 + 2 * g
    linear_combination h2 + h3 - h0 - h1
  have h23 : (w - x 2 - x 3) / 2 = h := by linarith only [hother]
  change (shapeOf x g).Fits A (-A.gram 0 2 - (shapeOf x g).p * (shapeOf x g).q)
  have hS : shapeOf x g = ⟨R, a, b, p, r, q, s⟩ := by
    change PairShape.mk R a (x 2 - ((x 2 + (w - x 2 - x 3) / 2) / R) ^ 2) p r
      ((x 2 + (w - x 2 - x 3) / 2) / R) ((x 3 + (w - x 2 - x 3) / 2) / R) = _
    rw [h23]
  rw [hS]
  change (PairShape.mk R a b p r q s).Fits A t
  have hpR : p * R = x 0 + g := div_mul_cancel₀ _ hR.ne'
  have hrR : r * R = x 1 + g := div_mul_cancel₀ _ hR.ne'
  have hqR : q * R = x 2 + h := div_mul_cancel₀ _ hR.ne'
  have hsR : s * R = x 3 + h := div_mul_cancel₀ _ hR.ne'
  have hpr : p + r = R := by
    apply mul_right_cancel₀ hR.ne'
    rw [add_mul, hpR, hrR, ← pow_two, hR2]
    change x 0 + g + (x 1 + g) = x 0 + x 1 + 2 * g
    ring
  have hqs : q + s = R := by
    apply mul_right_cancel₀ hR.ne'
    rw [add_mul, hqR, hsR, ← pow_two, hR2, ← hother]
    ring
  have e02 : A.gram 0 2 = -(p * q + t) := by dsimp only [t]; ring
  have e03 : A.gram 0 3 = -(p * s - t) := by
    linear_combination h0 - e02 + hpR + p * hqs
  have e12 : A.gram 1 2 = -(r * q - t) := by
    linear_combination h2 - e02 + hqR + q * hpr
  have e13 : A.gram 1 3 = -(r * s + t) := by
    linear_combination h1 - e12 + hrR + r * hqs
  refine ⟨hR, transverse_pos hR hR2 hm01, transverse_pos hR (hR2.trans hother.symm) hm23,
    hpr, ?_, ?_, ?_, ?_, ?_, ?_, e02, e03, e12, e13⟩
  · change x 0 = a + p ^ 2
    dsimp only [a]
    ring
  · change x 1 = a + r ^ 2
    dsimp only [a]
    linear_combination (p - r) * hpr + hpR - hrR
  · change x 2 = b + q ^ 2
    dsimp only [b]
    ring
  · change x 3 = b + s ^ 2
    dsimp only [b]
    linear_combination (q - s) * hqs + hqR - hsR
  · change g = p * r - a
    dsimp only [a]
    linear_combination -hpR - p * hpr
  · change h = q * s - b
    dsimp only [b]
    linear_combination -hqR - q * hqs

/-- The determinant of the area Gram submatrix on the first three faces. -/
private def tripleGram (A : FaceGram) : ℝ :=
  A.area 0 ^ 2 * A.area 1 ^ 2 * A.area 2 ^ 2 +
    2 * A.gram 0 1 * A.gram 0 2 * A.gram 1 2 -
    A.area 0 ^ 2 * A.gram 1 2 ^ 2 - A.area 1 ^ 2 * A.gram 0 2 ^ 2 -
    A.area 2 ^ 2 * A.gram 0 1 ^ 2

/-- Completing the Gram determinant along the common resultant leaves the
two-dimensional transverse determinant. -/
private theorem PairShape.Fits.determinant {S : PairShape} {A : FaceGram} {t : ℝ}
    (h : S.Fits A t) : tripleGram A = S.length ^ 2 * (S.a * S.b - t ^ 2) := by
  rw [tripleGram, h.norm0, h.norm1, h.norm2, h.gram01, h.gram02, h.gram12, ← h.left_sum]
  ring

/-- The oriented area-vector dot product is the entry of the weighted Gram matrix. -/
theorem areaVector_dot (v : Face → Point) (hv : AffineIndependent ℝ v) (i j : Face) :
    AreaNormals.areaVector v i ⬝ᵥ AreaNormals.areaVector v j = (areaGram v hv).gram i j := by
  change AreaNormals.areaVector v i ⬝ᵥ AreaNormals.areaVector v j = ⟪normal v i, normal v j⟫ / 4
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, normal, normal,
    ofLp_toLp, ofLp_toLp, AreaNormals.areaVector, AreaNormals.areaVector, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm (faceCross v j) (faceCross v i)]
  ring

/-- The squared volume determines the magnitude of an oriented area-vector triple
product, so the corresponding Gram determinant is the square of that magnitude. -/
private theorem tripleGram_volume (v : Face → Point) (hv : AffineIndependent ℝ v)
    (ρ : Equiv.Perm Face) :
    tripleGram ((areaGram v hv).reindex ρ) = (9 * volume v ^ 2 / 2) ^ 2 := by
  let A := (areaGram v hv).reindex ρ
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    ![AreaNormals.areaVector v (ρ 0), AreaNormals.areaVector v (ρ 1),
      AreaNormals.areaVector v (ρ 2)]
  let f : Fin 3 → Face := ![0, 1, 2]
  have hU (i : Fin 3) : U i = AreaNormals.areaVector v (ρ (f i)) := by
    fin_cases i <;> rfl
  have hM (i j : Fin 3) : (U * Uᵀ) i j = A.gram (f i) (f j) := by
    rw [Matrix.mul_apply]
    change U i ⬝ᵥ U j = _
    rw [hU i, hU j, areaVector_dot v hv]
    rfl
  have hdet : (U * Uᵀ).det = tripleGram A := by
    rw [Matrix.det_fin_three]
    simp only [hM]
    simp only [show f 0 = 0 from rfl, show f 1 = 1 from rfl, show f 2 = 2 from rfl,
      A.diag, A.symm 1 0, A.symm 2 0, A.symm 2 1, tripleGram]
    ring
  have habs : |U.det| = 9 * volume v ^ 2 / 2 := by
    rw [show U.det = AreaNormals.areaVector v (ρ 0) ⬝ᵥ
        (AreaNormals.areaVector v (ρ 1) ⨯₃ AreaNormals.areaVector v (ρ 2)) from
      (triple_product_eq_det _ _ _).symm]
    exact AreaNormals.areaVector_det v
      (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide))
  rw [Matrix.det_mul, Matrix.det_transpose] at hdet
  change tripleGram A = _
  have hsq := congrArg (fun y : ℝ => y ^ 2) habs
  change |U.det| ^ 2 = (9 * volume v ^ 2 / 2) ^ 2 at hsq
  rw [← abs_pow, abs_sq] at hsq
  rw [← hdet, ← pow_two, hsq]

/-- Two distinct face normals have strictly positive Gram minor by the
positive sine of their interior dihedral angle. -/
private theorem areaGram_minor_pos (v : Face → Point) (hv : AffineIndependent ℝ v)
    {i j : Face} (hij : i ≠ j) :
    0 < faceArea v i ^ 2 * faceArea v j ^ 2 - (areaGram v hv).gram i j ^ 2 := by
  rw [areaGram_entry v hv, normalGram_eq_neg_cos v hv]
  have hp := mul_pos (mul_pos (faceArea_pos v hv i) (faceArea_pos v hv j))
    (sin_dihedral_pos v hv i j hij)
  apply (pow_pos hp 2).trans_eq
  linear_combination (faceArea v i * faceArea v j) ^ 2 *
    Real.sin_sq_add_cos_sq (dihedral v i j)

/-- The volume-scaled heat weight, expressed in the two areas and the Gram entry. -/
private def gramEdge (A : FaceGram) (i j : Face) : ℝ :=
  A.area i * A.area j * edgeProfile (-(A.gram i j / (A.area i * A.area j)))

/-- Multiplying the geometric heat contribution by three halves of the volume
gives its Gram expression. -/
private theorem gramEdge_eq (v : Face → Point) (hv : AffineIndependent ℝ v)
    {i j : Face} (hij : i ≠ j) :
    3 / 2 * volume v * (edgeLength v i j *
        ((Real.pi ^ 2 - dihedral v i j ^ 2) / dihedral v i j)) =
      gramEdge (areaGram v hv) i j := by
  have hprod := mul_pos (faceArea_pos v hv i) (faceArea_pos v hv j)
  have hθ := dihedral_mem_Ioo v hv i j hij
  have hc : -((areaGram v hv).gram i j / (faceArea v i * faceArea v j)) =
      Real.cos (dihedral v i j) := by
    rw [areaGram_entry v hv, normalGram_eq_neg_cos v hv,
      mul_div_cancel_left₀ _ hprod.ne', neg_neg]
  change _ = faceArea v i * faceArea v j * edgeProfile
    (-((areaGram v hv).gram i j / (faceArea v i * faceArea v j)))
  rw [hc, edgeProfile, Real.arccos_cos hθ.1.le hθ.2.le, ← mul_assoc,
    ← faceArea_mul_sin v i j hij, mul_assoc]

/-- The volume-scaled heat coefficient is the sum of the six Gram expressions
in any labelling of the faces. -/
private theorem scaled_heat_eq (v : Face → Point) (hv : AffineIndependent ℝ v)
    (ρ : Equiv.Perm Face) :
    3 / 2 * volume v * heatEdge v =
      (edges (gramEdge ((areaGram v hv).reindex ρ))).sum := by
  change _ = (edges fun i j => gramEdge (areaGram v hv) (ρ i) (ρ j)).sum
  rw [edges_reindex (gramEdge (areaGram v hv)) (fun i j => by
    simp only [gramEdge, (areaGram v hv).symm i j, mul_comm ((areaGram v hv).area i)
      ((areaGram v hv).area j)]) ρ]
  simp only [heatEdge, edges, Multiset.sum_cons, Multiset.sum_zero, mul_add, mul_zero,
    gramEdge_eq v hv (by decide : (0 : Face) ≠ 1), gramEdge_eq v hv (by decide : (0 : Face) ≠ 2),
    gramEdge_eq v hv (by decide : (0 : Face) ≠ 3), gramEdge_eq v hv (by decide : (1 : Face) ≠ 2),
    gramEdge_eq v hv (by decide : (1 : Face) ≠ 3), gramEdge_eq v hv (by decide : (2 : Face) ≠ 3)]

/-- The heat weight between the two pairs is the lateral kernel in the
axial and transverse coordinates. -/
private theorem gramEdge_lateral (A : FaceGram) {i j : Face} {a b t p q : ℝ}
    (hi : A.area i ^ 2 = a + p ^ 2) (hj : A.area j ^ 2 = b + q ^ 2)
    (ht : A.gram i j = -(p * q + t)) : gramEdge A i j = lateral a b t p q := by
  have hi' : Real.sqrt (a + p ^ 2) = A.area i := by rw [← hi, Real.sqrt_sq (A.pos i).le]
  have hj' : Real.sqrt (b + q ^ 2) = A.area j := by rw [← hj, Real.sqrt_sq (A.pos j).le]
  simp only [gramEdge, lateral, hi', hj', ht, neg_div, neg_neg]

/-- The four heat terms between the pairs form the alternating rectangle. -/
private def lateralSum (S : PairShape) (t : ℝ) : ℝ :=
  lateral S.a S.b t S.p S.q + lateral S.a S.b (-t) S.p S.s +
    lateral S.a S.b (-t) S.r S.q + lateral S.a S.b t S.r S.s

/-- The full Gram heat sum splits into the two within-pair weights and the
four weights of the rectangle. -/
private theorem PairShape.Fits.heat_split {S : PairShape} {A : FaceGram} {t : ℝ}
    (h : S.Fits A t) :
    (edges (gramEdge A)).sum = gramEdge A 0 1 + gramEdge A 2 3 + lateralSum S t := by
  have h02 := gramEdge_lateral A h.norm0 h.norm2 h.gram02
  have h03 := gramEdge_lateral A h.norm0 h.norm3 (by
    simpa only [sub_eq_add_neg] using h.gram03 :
      A.gram 0 3 = -(S.p * S.s + -t))
  have h12 := gramEdge_lateral A h.norm1 h.norm2 (by
    simpa only [sub_eq_add_neg] using h.gram12 :
      A.gram 1 2 = -(S.r * S.q + -t))
  have h13 := gramEdge_lateral A h.norm1 h.norm3 h.gram13
  simp only [edges, Multiset.sum_cons, Multiset.sum_zero, lateralSum, h02, h03, h12, h13]
  ring

/-- Two Gram matrices with the same paired shape and areas have equal
lateral sums when their full heat sums agree. -/
private theorem lateralSum_eq {S : PairShape} {A B : FaceGram} {t u : ℝ}
    (hA : S.Fits A t) (hB : S.Fits B u) (ha : A.area = B.area)
    (he : (edges (gramEdge A)).sum = (edges (gramEdge B)).sum) :
    lateralSum S t = lateralSum S u := by
  have h01 : gramEdge A 0 1 = gramEdge B 0 1 := by
    simp only [gramEdge, ha, hA.gram01, hB.gram01]
  have h23 : gramEdge A 2 3 = gramEdge B 2 3 := by
    simp only [gramEdge, ha, hA.gram23, hB.gram23]
  rw [hA.heat_split, hB.heat_split, h01, h23] at he
  exact add_left_cancel he

/-- Equal signed transverse products give identical edge observations.
Opposite signs give identical observations when one pair is balanced,
since that pair can be interchanged. -/
private theorem paired_observations_eq {S : PairShape} {A B : FaceGram} {t u : ℝ}
    (hA : S.Fits A t) (hB : S.Fits B u) (ha : A.area = B.area)
    (ht : u = t ∨ (u = -t ∧ (S.p = S.r ∨ S.q = S.s))) :
    A.observations = B.observations := by
  classical
  rcases ht with hu | ⟨hu, hp | hq⟩
  · subst u
    simp only [FaceGram.observations, edges, ha, hA.gram01, hB.gram01, hA.gram23, hB.gram23,
      hA.gram02, hB.gram02, hA.gram03, hB.gram03, hA.gram12, hB.gram12, hA.gram13, hB.gram13]
  · subst u
    have hbal : B.area 0 = B.area 1 := (sq_eq_sq₀ (B.pos 0).le (B.pos 1).le).mp
      (by rw [hB.norm0, hB.norm1, hp])
    simp only [FaceGram.observations, edges, ha, hA.gram01, hB.gram01, hA.gram23, hB.gram23,
      hA.gram02, hB.gram02, hA.gram03, hB.gram03, hA.gram12, hB.gram12, hA.gram13, hB.gram13,
      hbal, hp, sub_eq_add_neg, neg_neg, ← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro x
    simp only [Multiset.count_add]
    omega
  · subst u
    have hbal : B.area 2 = B.area 3 := (sq_eq_sq₀ (B.pos 2).le (B.pos 3).le).mp
      (by rw [hB.norm2, hB.norm3, hq])
    simp only [FaceGram.observations, edges, ha, hA.gram01, hB.gram01, hA.gram23, hB.gram23,
      hA.gram02, hB.gram02, hA.gram03, hB.gram03, hA.gram12, hB.gram12, hA.gram13, hB.gram13,
      hbal, hq, sub_eq_add_neg, neg_neg, ← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro x
    simp only [Multiset.count_add]
    omega

/-- Aligned area pairs and their common resultant, together with volume and
the heat edge coefficient, determine the tetrahedron up to an ambient isometry. -/
theorem congruent_of_paired_areas {v z : Face → Point}
    (hv : AffineIndependent ℝ v) (hz : AffineIndependent ℝ z)
    (hV : volume v = volume z) (hE : heatEdge v = heatEdge z)
    (ρ τ : Equiv.Perm Face) (ha : ∀ i, faceArea v (ρ i) = faceArea z (τ i))
    (hg : (areaGram v hv).gram (ρ 0) (ρ 1) = (areaGram z hz).gram (τ 0) (τ 1)) :
    ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range z) := by
  let A := (areaGram v hv).reindex ρ
  let B := (areaGram z hz).reindex τ
  have ha' : A.area = B.area := funext ha
  have hg' : A.gram 0 1 = B.gram 0 1 := hg
  let S := shapeOf (fun i => A.area i ^ 2) (A.gram 0 1)
  let t := -A.gram 0 2 - S.p * S.q
  let u := -B.gram 0 2 - S.p * S.q
  have hA : S.Fits A t := shape_fits A
    (areaGram_minor_pos v hv (ρ.injective.ne (by decide : (0 : Face) ≠ 1)))
    (areaGram_minor_pos v hv (ρ.injective.ne (by decide : (2 : Face) ≠ 3)))
  have hB : S.Fits B u := by
    have hS : S = shapeOf (fun i => B.area i ^ 2) (B.gram 0 1) := by
      dsimp only [S]
      rw [ha', hg']
    dsimp only [u]
    rw [hS]
    exact shape_fits B
      (areaGram_minor_pos z hz (τ.injective.ne (by decide : (0 : Face) ≠ 1)))
      (areaGram_minor_pos z hz (τ.injective.ne (by decide : (2 : Face) ≠ 3)))
  have hdA := hA.determinant.symm.trans (tripleGram_volume v hv ρ)
  have hdB := hB.determinant.symm.trans (tripleGram_volume z hz τ)
  have ht : t ^ 2 < S.a * S.b := by
    apply sub_pos.mp
    apply (mul_pos_iff_of_pos_left (pow_pos hA.length_pos 2)).mp
    rw [hdA]
    exact pow_pos (div_pos (mul_pos (by norm_num) (pow_pos (volume_pos v hv) 2)) (by norm_num)) 2
  have htu : u ^ 2 = t ^ 2 := by
    rw [hV] at hdA
    have h := mul_left_cancel₀ (pow_pos hA.length_pos 2).ne' (hdB.trans hdA.symm)
    linarith only [h]
  have hat : u = t ∨ (u = -t ∧ (S.p = S.r ∨ S.q = S.s)) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp htu with he | he
    · exact Or.inl he
    · have hsum : (edges (gramEdge A)).sum = (edges (gramEdge B)).sum := by
        change (edges (gramEdge ((areaGram v hv).reindex ρ))).sum =
          (edges (gramEdge ((areaGram z hz).reindex τ))).sum
        rw [← scaled_heat_eq, ← scaled_heat_eq, hV, hE]
      have hrect := lateralSum_eq hA hB ha' hsum
      rw [he] at hrect
      simp only [lateralSum, neg_neg] at hrect
      rcases rectangle_eq hA.left_pos hA.right_pos ht hrect with hz | hp | hq
      · exact Or.inl (by rw [he, hz, neg_zero])
      · exact Or.inr ⟨he, Or.inl hp⟩
      · exact Or.inr ⟨he, Or.inr hq⟩
  have ho := paired_observations_eq hA hB ha' hat
  change ((areaGram v hv).reindex ρ).observations = ((areaGram z hz).reindex τ).observations at ho
  rw [FaceGram.observations_reindex, FaceGram.observations_reindex] at ho
  apply reconstruct_of_pairs hv hz
  rw [pairs_eq_map_observations hv, pairs_eq_map_observations hz, ho, hV]

end HearingTetrahedra.PairedAreas
