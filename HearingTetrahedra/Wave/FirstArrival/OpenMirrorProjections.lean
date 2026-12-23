import HearingTetrahedra.Wave.FirstArrival.MixedCensus
import HearingTetrahedra.FirstActive.MarkedFoot
import HearingTetrahedra.FirstActive.TwoMirrorAcute
import Mathlib.Analysis.Convex.Segment

/-! # Open two-mirror supply from a minimizing triangle -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open InnerProductGeometry Filter
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.FirstArrival

variable {v : Face → Point} {a b c d : Face} {X Y Z : Point}

private theorem stationaryMarkedFoot_eq (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorMinimizer v a b c d X Y Z) : X = markedFoot v a b c d := by
  let A := markedFoot v a b c d
  let B := A - (‖grad v c + grad v d‖ ^ 2)⁻¹ • (grad v c + grad v d)
  have ha : A = v c + (⟪grad v d, grad v c + grad v d⟫ /
        ‖grad v c + grad v d‖ ^ 2) • (v d - v c) := rfl
  have hb : B = v a + bary v b B • (v b - v a) :=
    markedFoot.opposite_line_form hv cfg.config.four
  exact (stationary_foot_eq hv cfg.config cfg.minimal ha hb
    ⟨markedFoot.displacement_perp_mirror hv cfg.config.four,
      markedFoot.displacement_perp_active hv cfg.config.four⟩).1.symm

/-- All first variations at the marked corner agree with those of the
touching developed-line lower bound, without moving either mirror visit. -/
private theorem derivative_eq_from_touching_line (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorMinimizer v a b c d X Y Z) (u : Point) :
    ⟪u, X-Y⟫ / ‖X-Y‖ + ⟪u, X-Z⟫ / ‖X-Z‖ =
      (2 * Real.sin (dihedral v c d)) *
        (⟪u, transverse (v b-v a) (X-v a)⟫ /
          ‖transverse (v b-v a) (X-v a)‖) := by
  let e := v b-v a
  let R := transverse e (X-v a)
  let C := 2 * Real.sin (dihedral v c d)
  let G : ℝ → ℝ := fun t => trianglePerimeter (X+t • u,Y,Z) -
    C * ‖transverse e (X+t • u-v a)‖
  have hder := (hasDerivAt_perimeter_move_X (u := u) cfg.config.X_ne_Y cfg.config.X_ne_Z).sub
    ((hasDerivAt_transverse_norm e X (v a) u (transverse_X_ne_zero hv cfg.config)).const_mul C)
  have hG0 : G 0 = 0 := by
    simpa [G,C,e] using sub_eq_zero.mpr (perimeter_eq_lower_bound_X hv cfg.config cfg.minimal)
  have hG (t : ℝ) : 0 ≤ G t :=
    sub_nonneg.mpr (perimeter_lower_bound hv cfg.config (X+t • u))
  have hloc : IsLocalMin G 0 := by
    filter_upwards [Filter.Eventually.of_forall hG] with t ht
    rw [hG0]
    exact ht
  have hz := hloc.hasDerivAt_eq_zero hder
  have hi : ⟪transverse e u,R⟫ = ⟪u,R⟫ := by
    rw [transverse_apply, inner_sub_left, real_inner_smul_left,
      show ⟪e,R⟫ = 0 from inner_transverse e (X-v a), mul_zero, sub_zero]
  change ⟪u, X-Y⟫ / ‖X-Y‖ + ⟪u, X-Z⟫ / ‖X-Z‖ -
    C * (⟪transverse e u,R⟫ / ‖R‖) = 0 at hz
  rw [hi] at hz
  exact sub_eq_zero.mp hz

/-- An open mirror minimizer has strict signs also at its auxiliary
opposite-edge foot. -/
theorem openMirror_localProjections (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorMinimizer v a b c d X Y Z) :
    LocalProjections v (a,b,c,d) := by
  have hm := stationaryMarkedFoot_eq hv cfg
  let M := grad v c + grad v d
  let e := v b-v a
  let R := transverse e (X-v a)
  have hM : 0 < ‖M‖ := inv_pos.mp (pairWidth_pos v hv c d cfg.config.four.cd)
  have hpow : 0 < ‖M‖ ^ 2 := pow_pos hM 2
  have hR : R = (‖M‖ ^ 2)⁻¹ • M := by
    have hh : X - oppositeFoot v a b X = R := by
      dsimp only [oppositeFoot, R, e]
      rw [transverse_apply]
      abel
    rw [← hh, hm, markedFoot.oppositeFoot_eq hv cfg.config.four]
    exact markedFoot.displacement cfg.config.four
  have hnR : 0 < ‖R‖ := norm_pos_iff.mpr (transverse_X_ne_zero hv cfg.config)
  have hC : 0 < 2 * Real.sin (dihedral v c d) :=
    mul_pos (by norm_num) (sin_dihedral_pos v hv c d cfg.config.four.cd)
  have hactive (i : Face) (hx : i ∈ faces v X) (hic : i ≠ c) (hid : i ≠ d) :
      ⟪grad v i,M⟫ < 0 := by
    have hY : ⟪grad v i,X-Y⟫ < 0 := by
      rw [← bary_sub, mem_faces.mp hx]
      exact sub_neg.mpr (cfg.config.yOpen i hic)
    have hZ : ⟪grad v i,X-Z⟫ < 0 := by
      rw [← bary_sub, mem_faces.mp hx]
      exact sub_neg.mpr (cfg.config.zOpen i hid)
    have hsum := add_neg (div_neg_of_neg_of_pos hY
      (norm_pos_iff.mpr (sub_ne_zero.mpr cfg.config.X_ne_Y)))
      (div_neg_of_neg_of_pos hZ (norm_pos_iff.mpr (sub_ne_zero.mpr cfg.config.X_ne_Z)))
    rw [derivative_eq_from_touching_line hv cfg (grad v i)] at hsum
    have hp : (2 * Real.sin (dihedral v c d)) * (⟪grad v i,R⟫ / ‖R‖) < 0 := hsum
    by_contra! hi
    have hdot : 0 ≤ ⟪grad v i,R⟫ := by
      rw [hR, real_inner_smul_right]
      exact mul_nonneg (inv_nonneg.mpr hpow.le) hi
    exact (not_lt_of_ge (mul_nonneg hC.le (div_nonneg hdot hnR.le))) hp
  have hc : 0 < ⟪grad v c,M⟫ := by
    have h := cfg.config.xc
    rw [hm, markedFoot.bary_c hv cfg.config.four] at h
    by_contra! hh
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hh hpow.le)) h
  have hd : 0 < ⟪grad v d,M⟫ := by
    have h := cfg.config.xd
    rw [hm, markedFoot.bary_d hv cfg.config.four] at h
    by_contra! hh
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hh hpow.le)) h
  exact ⟨hc,hd,hactive a cfg.config.xa cfg.config.four.ac cfg.config.four.ad,
    hactive b cfg.config.xb cfg.config.four.bc cfg.config.four.bd⟩

/-- An open minimizing triangle produces a row chart for its own hull. -/
theorem openCensusChart_of_twoMirror (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorMinimizer v a b c d X Y Z) {L : ℝ} {S : Set Point}
    (hL : trianglePerimeter (X,Y,Z) = L) (hS : Rigidity.contactSet (X,Y,Z) = S) :
    OpenCensusChart v L S := by
  have hm := stationaryMarkedFoot_eq hv cfg
  have hp := perimeter_eq_lower_bound_X hv cfg.config cfg.minimal
  rw [← dist_oppositeFoot v a b X, hm,
    NonzeroPairChart.dist_markedFoot_oppositeFoot hv cfg.config.four] at hp
  have href : markedChartLength v a b c d = L := by
    rw [← hL, hm, hp, markedChartLength, pairWidth,
      NonzeroPairChart.active_resultant_eq (w := v) cfg.config.four,norm_neg]
  have hangle := dihedral_lt_pi_div_two hv cfg.config cfg.minimal
  have hcos : 0 < Real.cos (dihedral v c d) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(dihedral_mem_Ioo v hv _ _ cfg.config.four.cd).1, Real.pi_pos], hangle⟩
  have hdot : ⟪grad v c,grad v d⟫ < 0 := by
    rw [cos_dihedral_grad hv] at hcos
    have hden : 0 < ‖grad v c‖ * ‖grad v d‖ :=
      mul_pos (norm_pos_iff.mpr (FirstActive.grad_ne_zero hv c)) (norm_pos_iff.mpr (FirstActive.grad_ne_zero hv d))
    have hn := (lt_div_iff₀ hden).mp hcos
    linarith
  let z : WinningOrdinaryChart v L S :=
    ⟨(a,b,c,d),.openMirrors,(X,Y,Z),
      ⟨cfg.config.four,cfg.config.inside_X,cfg.config.inside_Y,cfg.config.inside_Z,
        cfg.config.xa,cfg.config.xb,cfg.config.yc,cfg.config.zd⟩,
      cfg.config.active,hS,href,hL,hm,hdot⟩
  exact ⟨z,openMirror_localProjections hv cfg,fun h => by cases h⟩

end HearingTetrahedra.Wave.FirstArrival
