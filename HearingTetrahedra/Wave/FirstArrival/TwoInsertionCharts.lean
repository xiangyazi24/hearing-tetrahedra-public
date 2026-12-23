import HearingTetrahedra.Rigidity.Statements
import HearingTetrahedra.FirstActive.TetraNormals
import HearingTetrahedra.CumulativeOrders.BallsArea
import HearingTetrahedra.CumulativeOrders.BallsPhysical
import HearingTetrahedra.ContactTypes.TwoInsertionSlack
import HearingTetrahedra.FirstActive.NonzeroPairClock

/-! # Comparing active-edge charts by their attained reflection lengths

This is a geometric selector, not a wave-trace theorem. It applies directly to physical
barycentric gradients. The all-acute case is included: nonpositive pairings and
at most one right neighbor per label suffice. All comparisons are weak, so ties are retained.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram CumulativeOrders
open ContactTypes
open WedgeBounds InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

/-- Reflection lower bound for the chart with active pair first, mirrors last. -/
def markedChartLength (w : Face → Point) (a b c d : Face) : ℝ :=
  2 * Real.sin (dihedral w c d) * pairWidth w a b

/-- The ordered chart has a physical three-point representative of the specified length. -/
def chartRealizes (w : Face → Point) (a b c d : Face) (L : ℝ) : Prop :=
  ActiveEdge w a b ∧ ∃ X Y Z : Point, MarkedTriangle w a b c d X Y Z ∧
    trianglePerimeter (X, Y, Z) = L

/-- The open two-mirror chart is realized by its explicit developed line. -/
theorem mirrorSigns_realizes {w : Face → Point} {a b c d : Face}
    (G : MirrorSigns w a b c d (markedFoot w a b c d)) :
    chartRealizes w a b c d (markedChartLength w a b c d) := by
  obtain ⟨hy, hz, -, -⟩ := G.contacts_open
  refine ⟨G.active, _, G.Y, G.Z, ⟨G.four, G.inside_X, hy, hz, G.xa, G.xb,
    mem_faces.mpr G.bary_c_Y, mem_faces.mpr G.bary_d_Z⟩, ?_⟩
  rw [G.feasible_and_perimeter.2, NonzeroPairChart.dist_markedFoot_oppositeFoot G.independent G.four,
    markedChartLength, pairWidth, NonzeroPairChart.active_resultant_eq G.four, norm_neg]

/-- The two touched insertions supply the physical gradient signs directly,
without imposing an additional dihedral condition on the public support label. -/
theorem triangle_sparse_gradient {w : Face → Point} (hw : AffineIndependent ℝ w)
    (ht : Triangle w true) : SparseRightAngles (grad w) := by
  let c := (3 * volume w)⁻¹
  have hc : 0 < c := inv_pos.mpr (mul_pos (by norm_num) (volume_pos w hw))
  have sc (i : Face) : grad w i = (-c) • steps w i := by
    have he := congrArg (toLp 2) (outwardGradient_eq_outwardArea w hw i)
    have hh : -(grad w i) = c • steps w i := by
      simpa [outwardGradient, c, steps, toLp_smul] using he
    rw [neg_smul, ← hh, neg_neg]
  obtain ⟨mate, hm⟩ := ht.sparse_dots hw
  refine ⟨mate, ?_⟩
  intro i j hne
  have h := hm i j hne
  rw [sc, sc, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  have hp : 0 < (-c) * (-c) := mul_pos_of_neg_of_neg (neg_neg_of_pos hc) (neg_neg_of_pos hc)
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hp.le h.1,
    fun hz => h.2 ((mul_eq_zero.mp hz).resolve_left hp.ne')⟩

end HearingTetrahedra.FirstActive
