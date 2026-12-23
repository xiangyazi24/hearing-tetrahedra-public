import HearingTetrahedra.StrictTie.RootCurveInverse
import HearingTetrahedra.AreaNormals.TwoContactCongruence
import HearingTetrahedra.CumulativeOrders.BallsArea
import Mathlib.Tactic.LinearCombination

/-! # The area Gram matrix on three strict maximizing cumulative orders

Physical area units are used throughout. -/

noncomputable section
namespace HearingTetrahedra.StrictTie.Outward
open TetraGram CumulativeOrders StrictTie Matrix WithLp
open scoped RealInnerProductSpace BigOperators InnerProductSpace

/-- The paired radii are realized by positive centers. The fourth
vertices are Y and Z−Y in the two grouped orders; their perpendicular
separation cannot vanish when X,Z,Y are independent. -/
theorem swapped_dot_neg (X Z Y O U : Point) (r s : ℝ)
    (hO : PositiveBall (![0,X,Z,Y] : Fin 4 → Point) O r)
    (hU : PositiveBall (![0,X,Z,Z-Y] : Fin 4 → Point) U s)
    (hind : LinearIndependent ℝ (![X,Z,Y] : Fin 3 → Point)) :
    ⟪Y-Z,-Y⟫_ℝ < 0 := by
  obtain ⟨ho,wo,hwo,_,hmo⟩ := hO
  obtain ⟨hu,wu,hwu,_,hmu⟩ := hU
  have eO : wo 1 • X + wo 2 • Z + wo 3 • Y = O := by
    simpa [Fin.sum_univ_four] using hmo
  have eU : wu 1 • X + wu 2 • Z + wu 3 • (Z-Y) = U := by
    simpa [Fin.sum_univ_four] using hmu
  have expand : O-U = (wo 1-wu 1) • X + (wo 2-wu 2-wu 3) • Z +
      (wo 3+wu 3) • Y := by
    rw [← eO,← eU]
    module
  have hne : O-U ≠ 0 := by
    intro he
    let c : Fin 3 → ℝ := ![wo 1-wu 1,wo 2-wu 2-wu 3,wo 3+wu 3]
    have hc : ∑ i, c i • (![X,Z,Y] : Fin 3 → Point) i = 0 := by
      simpa [Fin.sum_univ_three,c] using expand.symm.trans he
    have hc2 := Fintype.linearIndependent_iff.mp hind c hc (2 : Fin 3)
    change wo 3 + wu 3 = 0 at hc2
    linarith [hwo 3,hwu 3]
  have contact {p o : Point} {radius : ℝ} (h0 : ‖o‖ = radius)
      (hp : ‖p-o‖ = radius) : 2*⟪p,o⟫_ℝ = ‖p‖^2 := by
    have h := norm_sub_sq_real p o
    rw [h0,hp] at h
    linarith
  have ho0 : ‖O‖ = r := by simpa using ho 0
  have hu0 : ‖U‖ = s := by simpa using hu 0
  have hox := contact ho0 (show ‖X-O‖ = r from ho 1)
  have hux := contact hu0 (show ‖X-U‖ = s from hu 1)
  have hoz := contact ho0 (show ‖Z-O‖ = r from ho 2)
  have huz := contact hu0 (show ‖Z-U‖ = s from hu 2)
  have hoy := contact ho0 (show ‖Y-O‖ = r from ho 3)
  have huy := contact hu0 (show ‖Z-Y-U‖ = s from hu 3)
  rw [inner_sub_left,norm_sub_sq_real] at huy
  have dx : ⟪X,O-U⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  have dz : ⟪Z,O-U⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  have dy : ⟪Y,O-U⟫_ℝ = ‖Y‖^2 - ⟪Z,Y⟫_ℝ := by rw [inner_sub_right]; linarith
  have eq : ‖O-U‖^2 = (wo 3+wu 3) * (‖Y‖^2-⟪Z,Y⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq (O-U)]
    conv_lhs => lhs; rw [expand]
    simp only [inner_add_left,real_inner_smul_left,dx,dz,dy,mul_zero,zero_add]
  have hp : 0 < (wo 3+wu 3) * (‖Y‖^2-⟪Z,Y⟫_ℝ) := by
    rw [← eq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hs := pos_of_mul_pos_right hp (add_pos (hwo 3) (hwu 3)).le
  rw [inner_neg_right,inner_sub_left,real_inner_self_eq_norm_sq]
  linarith

/-- The three equal complementary products recover *positive* weights from
 a balanced list of four vectors. -/
def shapeOfPairings (f : Face → Point) (hbal : f 0 + f 1 + f 2 + f 3 = 0)
    (hneg : ∀ i j, i ≠ j → ⟪f i,f j⟫_ℝ < 0)
    (hp : ⟪f 0,f 1⟫_ℝ*⟪f 2,f 3⟫_ℝ = ⟪f 0,f 2⟫_ℝ*⟪f 1,f 3⟫_ℝ)
    (hq : ⟪f 0,f 2⟫_ℝ*⟪f 1,f 3⟫_ℝ = ⟪f 0,f 3⟫_ℝ*⟪f 1,f 2⟫_ℝ) :
    StrictTieShape (E := Point) := by
  let c (i j : Face) := -⟪f i,f j⟫_ℝ
  have pos (i j : Face) (hij : i≠j) : 0<c i j := neg_pos.mpr (hneg i j hij)
  have hc1 : c 0 1 * c 2 3 = c 0 2 * c 1 3 := by simpa [c] using hp
  have hc2 : c 0 2 * c 1 3 = c 0 3 * c 1 2 := by simpa [c] using hq
  let x := Real.sqrt (c 0 1*c 0 2/c 1 2)
  have hp₁ := pos 0 1 (by decide)
  have hp₂ := pos 0 2 (by decide)
  have hp₃ := pos 0 3 (by decide)
  have hp₁₂ := pos 1 2 (by decide)
  have rad := div_pos (mul_pos hp₁ hp₂) hp₁₂
  have hx : 0 < x := Real.sqrt_pos.mpr rad
  have hx2 : x^2*c 1 2 = c 0 1*c 0 2 := by
    rw [show x^2 = _ from Real.sq_sqrt rad.le, div_mul_cancel₀ _ hp₁₂.ne']
  let w : Face → ℝ := ![x,c 0 1/x,c 0 2/x,c 0 3/x]
  have wpos (i : Face) : 0<w i := by
    fin_cases i
    · exact hx
    · exact div_pos hp₁ hx
    · exact div_pos hp₂ hx
    · exact div_pos hp₃ hx
  have hbase (y : ℝ) : x*(y/x)=y := by field_simp [hx.ne']
  have h12 : (c 0 1/x)*(c 0 2/x) = c 1 2 := by
    field_simp [hx.ne']
    nlinarith only [hx2]
  have h13' : x^2 * c 1 3 = c 0 1*c 0 3 := by
    apply mul_right_cancel₀ hp₁₂.ne'
    linear_combination (c 1 3)*hx2 + (c 0 1)*hc2
  have h23' : x^2 * c 2 3 = c 0 2*c 0 3 := by
    apply mul_right_cancel₀ hp₁₂.ne'
    linear_combination (c 2 3)*hx2 + (c 0 2)*(hc1.trans hc2)
  have h13 : (c 0 1/x)*(c 0 3/x) = c 1 3 := by
    field_simp [hx.ne']
    nlinarith only [h13']
  have h23 : (c 0 2/x)*(c 0 3/x) = c 2 3 := by
    field_simp [hx.ne']
    nlinarith only [h23']
  have hold : ∀ i j, i ≠ j → w i*w j=c i j := by
    apply on_distinct_faces
    · intro i j hij
      simpa only [mul_comm (w j) (w i), c, real_inner_comm (f j) (f i)] using hij
    · exact hbase _
    · exact hbase _
    · exact hbase _
    · exact h12
    · exact h13
    · exact h23
  refine ⟨f,w,hbal,wpos,fun i j hij => ?_⟩
  have e := hold i j hij
  change w i*w j = -⟪f i,f j⟫_ℝ at e
  nlinarith only [e]

/-- Determinant of the first three rows and columns of W diag(w) − wwᵀ. -/
theorem principal_minor (a b c d : ℝ) :
    let W := a+b+c+d
    let x := a*(W-a)
    let y := b*(W-b)
    let z := c*(W-c)
    x*y*z+2*(-a*b)*(-a*c)*(-b*c)-x*(-b*c)^2-y*(-a*c)^2-z*(-a*b)^2 =
      W^2*(a*b*c*d) := by
  dsimp only
  ring

/-- The Gram of the outward area step is the physical weighted Gram,
regardless of whether the vertex order of the shape is positive. -/
theorem outward_inner (v : Face → Point) (i j : Face) :
    ⟪toLp 2 (AreaNormals.outwardAreaVector v i),
      toLp 2 (AreaNormals.outwardAreaVector v j)⟫_ℝ = ⟪normal v i,normal v j⟫_ℝ / 4 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,ofLp_toLp,ofLp_toLp,dotProduct_comm]
  by_cases hs : 0 < signedContent v
  · simpa [AreaNormals.outwardAreaVector,hs] using AreaNormals.TwoContactCongruence.areaVector_inner v i j
  · simpa [AreaNormals.outwardAreaVector,hs] using AreaNormals.TwoContactCongruence.areaVector_inner v i j

/-- The face permutation matching the physical outward Gram maps the full
 tetrahedra, not just their normal configurations. -/
theorem hull_of_outward_gram {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) (hV : volume v = volume w) (ρ : Equiv.Perm Face)
    (hg : ∀ i j, ⟪toLp 2 (AreaNormals.outwardAreaVector v i),
      toLp 2 (AreaNormals.outwardAreaVector v j)⟫_ℝ =
      ⟪toLp 2 (AreaNormals.outwardAreaVector w (ρ i)),
      toLp 2 (AreaNormals.outwardAreaVector w (ρ j))⟫_ℝ) :
    ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) := by
  have hh (i j : Face) : (areaGram v hv).gram i j = (areaGram w hw).gram (ρ i) (ρ j) := by
    change ⟪normal v i,normal v j⟫_ℝ / 4 = ⟪normal w (ρ i),normal w (ρ j)⟫_ℝ / 4
    simpa only [outward_inner] using hg i j
  have ha (i : Face) : faceArea v i = faceArea w (ρ i) := by
    have he := hh i i
    rw [(areaGram v hv).diag,(areaGram w hw).diag] at he
    exact (pow_left_inj₀ (faceArea_pos v hv i).le (faceArea_pos w hw (ρ i)).le
      (show 2 ≠ 0 by decide)).mp he
  have hu (i j : Face) : normalGram v i j = normalGram w (ρ i) (ρ j) := by
    have he := hh i j
    rw [areaGram_entry,areaGram_entry,ha i,ha j] at he
    exact mul_left_cancel₀ (mul_pos (faceArea_pos w hw _) (faceArea_pos w hw _)).ne' he
  obtain ⟨e,he⟩ := isometry_of_distances hv (hw.comp_embedding ρ.toEmbedding)
    (distances_of_gram hv hw hV ρ ha hu)
  exact ⟨e,image_hull_of_vertices (v:=v) (w:=w) (σ:=ρ) he⟩

/-- Face areas are lengths of the outward area vectors, rather than lengths
of the double-area normals or of the barycentric gradients. -/
theorem outward_norm (v : Face → Point) (i : Face) :
    ‖toLp 2 (AreaNormals.outwardAreaVector v i)‖ = faceArea v i := by
  have h := outward_inner v i i
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  apply (pow_left_inj₀ (norm_nonneg _) (by unfold faceArea; positivity)
    (show 2 ≠ 0 by decide)).mp
  unfold faceArea
  nlinarith only [h]

/-- The last step uses the physical squared triple, the radius in area units, and the product `q P²`. The two Crelle identities and the principal minors are hypotheses. -/
theorem hull_of_physical_rows {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) (hV : volume v = volume w)
    (hA : surfaceArea v = surfaceArea w) (R : ℝ)
    (S T : StrictTieShape (E := Point))
    (hS : ∀ i, S.areaVector i = toLp 2 (AreaNormals.outwardAreaVector v i))
    (hT : ∀ i, T.areaVector i = toLp 2 (AreaNormals.outwardAreaVector w i))
    (hH : 3*(CumulativeOrders.faceAreaProduct v)^2 = 3*(CumulativeOrders.faceAreaProduct w)^2)
    (hSD : (9*volume v^2/2)^2 = S.weightSum^2*S.weightProduct)
    (hTD : (9*volume w^2/2)^2 = T.weightSum^2*T.weightProduct)
    (hSC : CrelleEquation (CumulativeOrders.faceAreaProduct v) ((9*volume v^2/2)^2)
      (3*volume v*R) (-2*S.weightProduct))
    (hTC : CrelleEquation (CumulativeOrders.faceAreaProduct w) ((9*volume w^2/2)^2)
      (3*volume w*R) (-2*T.weightProduct)) :
    ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) := by
  have np (u : Face → Point) (hu : AffineIndependent ℝ u) :
      0 < CumulativeOrders.faceAreaProduct u := Finset.prod_pos fun i _ => faceArea_pos u hu i
  have hP : CumulativeOrders.faceAreaProduct v = CumulativeOrders.faceAreaProduct w := by
    apply (pow_left_inj₀ (np v hv).le (np w hw).le (show 2 ≠ 0 by decide)).mp
    linarith only [hH]
  have ns (i : Face) : ‖S.areaVector i‖ = faceArea v i := by rw [hS,outward_norm]
  have nt (i : Face) : ‖T.areaVector i‖ = faceArea w i := by rw [hT,outward_norm]
  obtain ⟨ρ,_,hgram⟩ := gram_eq_of_common_heat (S:=S) (T:=T)
    (P:=CumulativeOrders.faceAreaProduct v) (Q:=(9*volume v^2/2)^2)
    (R:=3*volume v*R) (A:=surfaceArea v)
    hSD (by simpa only [hV] using hTD)
    (by simp only [ns,CumulativeOrders.faceAreaProduct])
    (by rw [hP]; simp only [nt,CumulativeOrders.faceAreaProduct])
    hSC (by simpa only [hP,hV] using hTC)
    (by simp only [ns,surfaceArea]) (by rw [hA]; simp only [nt,surfaceArea])
  apply hull_of_outward_gram hv hw hV ρ
  intro i j
  simpa only [hS,hT] using hgram i j

end HearingTetrahedra.StrictTie.Outward
