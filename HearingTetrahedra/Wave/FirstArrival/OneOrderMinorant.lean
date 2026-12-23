import HearingTetrahedra.Wave.FirstArrival.AcuteCharts

/-!
# Certifying first arrival without any dihedral sign hypothesis

A nonproduct single-strict tetrahedron need not have six acute dihedrals. Instead of using a
developed segment which may leave the face, certify a chart by three dual unit vectors and
scalar supporting levels tested only at vertices. Zero-length legs use the closed unit ball, not
normalization of a zero vector. An optimal certificate exists on each chart, because the convex compact set of triples of displacements can be separated from the open ball of the sum norm.
-/

noncomputable section

open HearingTetrahedra.FourFacePaths HearingTetrahedra.TetraGram
open HearingTetrahedra.FirstActive
open HearingTetrahedra.CumulativeOrders HearingTetrahedra.ContactTypes
open scoped RealInnerProductSpace BigOperators

namespace HearingTetrahedra.Wave.FirstArrival

/-- A finite set of dot-product inequalities for a particular marked chart.
The three arrays have two, three and three vertices, respectively. -/
structure ChartMinorant (v : Face → Point) (a b c d : Face) (L : ℝ) where
  /-- Three dual witnesses for the three norm terms. -/
  p : Point
  /-- Witness for the second leg. -/
  q : Point
  /-- Witness for the third leg. -/
  r : Point
  p_unit : ‖p‖ ≤ 1
  q_unit : ‖q‖ ≤ 1
  r_unit : ‖r‖ ≤ 1
  /-- Support levels on the edge, first face, and second face. -/
  A : ℝ
  B : ℝ
  C : ℝ
  total : L ≤ A + B + C
  edge : ∀ i : Face, i ≠ a → i ≠ b → A ≤ ⟪p - r, v i⟫
  faceC : ∀ i : Face, i ≠ c → B ≤ ⟪q - p, v i⟫
  faceD : ∀ i : Face, i ≠ d → C ≤ ⟪r - q, v i⟫

/-- A linear functional majorizing a number at every vertex of the carrying
face majorizes it at the contact point, even on its boundary. -/
private theorem inner_ge_vertex_levels {v : Face → Point} (hv : AffineIndependent ℝ v)
    {x u : Point} {A : ℝ} (hx : Inside v x)
    (H : ∀ i : Face, bary v i x ≠ 0 → A ≤ ⟪u,v i⟫) : A ≤ ⟪u,x⟫ := by
  have he := bary_reconstruct hv x
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (bary_sum v x)] at he
  calc
    A = (∑ i : Face, bary v i x) * A := by rw [bary_sum, one_mul]
    _ = ∑ i : Face, bary v i x * A := Finset.sum_mul ..
    _ ≤ ∑ i : Face, bary v i x * ⟪u,v i⟫ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hz : bary v i x = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (H i hz) (hx i)
    _ = ⟪u, ∑ i : Face, bary v i x • v i⟫ := by
      simp only [inner_sum, real_inner_smul_right]
    _ = ⟪u,x⟫ := by rw [he]

private theorem unit_leg_lower {u x y : Point} (hu : ‖u‖ ≤ 1) :
    ⟪u,x-y⟫ ≤ dist x y := by
  calc
    ⟪u,x-y⟫ ≤ ‖u‖ * ‖x-y‖ := real_inner_le_norm _ _
    _ ≤ 1 * ‖x-y‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ = dist x y := by rw [one_mul,dist_eq_norm]

/-- Soundness of the finite chart certificate on every marked triangle,
without a differentiability or a positive-length assumption on its legs. -/
theorem ChartMinorant.bound {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} {L : ℝ} (D : ChartMinorant v a b c d L)
    {x y z : Point} (hm : MarkedTriangle v a b c d x y z) :
    L ≤ trianglePerimeter (x,y,z) := by
  have hX : D.A ≤ ⟪D.p-D.r,x⟫ :=
    inner_ge_vertex_levels hv hm.insideX fun i hi =>
      D.edge i (fun e => hi (by simpa only [e] using mem_faces.mp hm.xa))
        (fun e => hi (by simpa only [e] using mem_faces.mp hm.xb))
  have hY : D.B ≤ ⟪D.q-D.p,y⟫ :=
    inner_ge_vertex_levels hv hm.insideY fun i hi =>
      D.faceC i (fun e => hi (by simpa only [e] using mem_faces.mp hm.yc))
  have hZ : D.C ≤ ⟪D.r-D.q,z⟫ :=
    inner_ge_vertex_levels hv hm.insideZ fun i hi =>
      D.faceD i (fun e => hi (by simpa only [e] using mem_faces.mp hm.zd))
  have h1 := unit_leg_lower (x := x) (y := y) D.p_unit
  have h2 := unit_leg_lower (x := y) (y := z) D.q_unit
  have h3 := unit_leg_lower (x := z) (y := x) D.r_unit
  simp only [inner_sub_left,inner_sub_right] at hX hY hZ h1 h2 h3
  change L ≤ dist x y + dist y z + dist z x
  linarith [D.total]

end HearingTetrahedra.Wave.FirstArrival
