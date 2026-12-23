import HearingTetrahedra.Wave.FirstArrival.PlanarClosedFeet
import HearingTetrahedra.Wave.FirstArrival.OrdinaryClockBridge

/-! # Transferring stationarity through a sharp developed-distance bound

On a minimizing planar hinge, equality in the unfolded triangle inequality is
the sole additional hypothesis here. It forces both the marked supporting-line
foot and the physical period; no differentiability of the moving mirror hits
or of a minimizing choice of triangles is needed. -/

noncomputable section
open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open Filter NormedSpace InnerProductGeometry
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.FirstArrival

/-- Two differentiable scalar functions that touch with a fixed local
ordering have the same derivative, even when neither is convex. -/
theorem hasDerivAt_eq_of_tangent_lower {F G : ℝ → ℝ} {p q x : ℝ}
    (hF : HasDerivAt F p x) (hG : HasDerivAt G q x)
    (ht : F x = G x) (hge : ∀ᶠ y in 𝓝 x, G y ≤ F y) : p = q := by
  have hmin : IsLocalMin (fun y => F y - G y) x := by
    filter_upwards [hge] with y hy
    change F x - G x ≤ F y - G y
    rw [ht, sub_self]
    exact sub_nonneg.mpr hy
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hF.sub hG))

private theorem developedLower {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (hf : Four a b c d) {y z : Point}
    (hy : c ∈ faces v y) (hz : d ∈ faces v z) (p : Point) :
    2 * Real.sin (dihedral v c d) * ‖transverse (v b-v a) (p-v a)‖ ≤
      trianglePerimeter (p,y,z) := by
  have hj := dist_faceMirror_sub_eq hv hf p
  have h₁ := dist_triangle (faceMirror v c p) y (faceMirror v d p)
  have h₂ := dist_triangle y z (faceMirror v d p)
  have h₃ := dist_faceMirror hv c p y
  have h₄ := dist_faceMirror hv d z p
  rw [faceMirror_eq_self_of_mem_faces v c hy] at h₃
  rw [faceMirror_eq_self_of_mem_faces v d hz] at h₄
  change _ ≤ dist p y + dist y z + dist z p
  linarith only [hj,h₁,h₂,h₃,h₄]

/-- From ordered development of a planar contact, both equalities
required by the supporting-line constructor follow. -/
theorem planar_mark_and_clock_of_development
    {v : Face → Point} {a b c d : Face} {x y z : Point}
    (cfg : PlanarHingeConfig v a b c d x y z)
    (hdev : dist (faceMirror v c x) (faceMirror v d x) =
      trianglePerimeter (x,y,z)) :
    x = markedFoot v a b c d ∧ trianglePerimeter (x,y,z) = markedChartLength v a b c d := by
  let e := v b - v a
  let u := v d - v c
  let R := transverse e (x - v a)
  let K := 2 * Real.sin (dihedral v c d)
  have heq : trianglePerimeter (x,y,z) = K * ‖R‖ :=
    hdev.symm.trans (dist_faceMirror_sub_eq cfg.hv cfg.four x)
  have pos := trianglePerimeter_pos cfg.feasible
  have hn : R ≠ 0 := by
    intro h
    rw [h,norm_zero,mul_zero] at heq
    exact (ne_of_gt pos) heq
  have hK : 0 < K := mul_pos (by norm_num) (sin_dihedral_pos v cfg.hv c d cfg.four.cd)
  let dP := ⟪u,x-y⟫ / ‖x-y‖ + ⟪u,x-z⟫ / ‖x-z‖
  have hp : HasDerivAt (fun t : ℝ => trianglePerimeter (x + t • u,y,z)) dP 0 :=
    hasDerivAt_perimeter_move_X cfg.X_ne_Y cfg.X_ne_Z
  have hp0 : dP = 0 := by
    dsimp only [dP]
    rw [← inner_normalize_right u (x-y), ← inner_normalize_right u (x-z)]
    exact cfg.stationarity_edge_X
  have hg := (hasDerivAt_transverse_norm e x (v a) u hn).const_mul K
  have hpq : dP = K * (⟪transverse e u,R⟫ / ‖R‖) := by
    apply hasDerivAt_eq_of_tangent_lower hp hg
    · simpa only [zero_smul, add_zero] using heq
    · exact Eventually.of_forall fun t => developedLower cfg.hv cfg.four cfg.yc cfg.zd (x+t • u)
  have hratio := (mul_eq_zero.mp (hpq.symm.trans hp0)).resolve_left hK.ne'
  have inner0 := (div_eq_zero_iff.mp hratio).resolve_right (norm_ne_zero_iff.mpr hn)
  have plain : ⟪u,R⟫ = 0 := by
    change ⟪transverse e u, transverse e (x-v a)⟫ = 0 at inner0
    rw [transverse_apply, inner_sub_left, real_inner_smul_left,
      inner_transverse e (x-v a), mul_zero, sub_zero] at inner0
    exact inner0
  let M := markedFoot v a b c d
  have hxline := ProductEndpoint.point_eq_two_vertices_line cfg.hv cfg.four cfg.xa cfg.xb
  have hxperp : ⟪x-oppositeFoot v a b x,v d-v c⟫ = 0 := by
    have hx : x-oppositeFoot v a b x = R := by
      dsimp only [R,e,oppositeFoot]; rw [transverse_apply]; abel
    rw [hx, real_inner_comm]; exact plain
  have hqline : oppositeFoot v a b x = v a + axial e (x-v a) • e := rfl
  have hmlin : M = v c + (⟪grad v d,grad v c+grad v d⟫/‖grad v c+grad v d‖^2) • (v d-v c) := rfl
  have hplin := markedFoot.opposite_line_form cfg.hv cfg.four
  have he := common_foot_unique cfg.hv cfg.four hxline hqline hmlin hplin
    ⟨hxperp,oppositeFoot_inner_normal v a b x⟩
    ⟨markedFoot.displacement_perp_mirror cfg.hv cfg.four,
     markedFoot.displacement_perp_active cfg.hv cfg.four⟩
  have hmx : x = M := he.1.symm
  refine ⟨hmx, ?_⟩
  have hrad : ‖R‖ = pairWidth v a b := by
    change ‖transverse (v b-v a) (x-v a)‖ = _
    rw [← dist_oppositeFoot, hmx, NonzeroPairChart.dist_markedFoot_oppositeFoot cfg.hv cfg.four]
    unfold pairWidth
    rw [NonzeroPairChart.active_resultant_eq (w := v) cfg.four, norm_neg]
  rw [heq, hrad]
  rfl

end HearingTetrahedra.Wave.FirstArrival
