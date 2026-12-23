import HearingTetrahedra.Wave.FirstArrival.TwoInsertionCharts
import HearingTetrahedra.FirstActive.NonzeroPairBoundary

/-! # First-arrival chart selection for a normalized partition tetrahedron

All six unordered marked pairs are tested in canonical orientation. The two intrinsic
right pairs are never active. Off the hinge, the active pair is bd, also ac exactly at
the symmetry boundary. On the hinge only ac attains the (larger) clock. This
concerns geometric contact charts: it does not assert an analytic trace expansion.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive.NonzeroPairChart

open FourFacePaths TetraGram CumulativeOrders
open WedgeBounds InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

variable {w : Face → Point} (C : NonzeroPairChart w)

include C in
private theorem lower_of_realized {a b c d : Face} {L : ℝ}
    (ht : chartRealizes w a b c d L) : markedChartLength w a b c d ≤ L := by
  obtain ⟨_, X, Y, Z, m, he⟩ := ht
  exact (markedTriangle_perimeter_lower_bound C.independent m).trans he.le

private theorem off_nonneg : 0 ≤ C.rhoSq (C.x * C.y * C.U) := by
  unfold rhoSq
  exact add_nonneg zero_le_one
    (div_nonneg C.D_pos.le (mul_pos (mul_pos C.hx0 C.hy0) C.U_pos).le)

/-- At the exact off-hinge clock the bd two-mirror triangle realizes the minimum.
The ac two-mirror copy occurs exactly at x+y=1, and neither mixed pair realizes it. -/
theorem off_hinge_realizing_charts (hh : C.H ≠ C.u * C.v) :
    firstActive w = ((2 * C.dOff : ℝ) : WithTop ℝ) ∧
    chartRealizes w (C.σ 1) (C.σ 3) (C.σ 0) (C.σ 2) (2 * C.dOff) ∧
    (chartRealizes w (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3) (2 * C.dOff) ↔
      C.x + C.y = 1) ∧
    ¬ chartRealizes w (C.σ 0) (C.σ 3) (C.σ 1) (C.σ 2) (2 * C.dOff) ∧
    ¬ chartRealizes w (C.σ 1) (C.σ 2) (C.σ 0) (C.σ 3) (2 * C.dOff) := by
  refine ⟨C.firstActive_off_hinge hh, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · have ht := mirrorSigns_realizes (C.offMirrorSigns (C.active_bd_off_hinge hh))
    simpa only [markedChartLength, mul_assoc, C.reflectionHalf_ac, dOff] using ht
  · intro ht
    have hb := C.lower_of_realized ht
    rw [markedChartLength, mul_assoc, C.reflectionHalf_bd, dOff] at hb
    apply C.rhoSq_ac_eq_bd_iff.mp
    apply le_antisymm C.rhoSq_ac_le_bd
    by_contra! h
    have hs := Real.sqrt_lt_sqrt C.off_nonneg h
    linarith
  · intro hs
    have ht := mirrorSigns_realizes (C.boundaryMirrorSigns hs)
    rw [markedChartLength, mul_assoc, C.reflectionHalf_bd,
      ← C.rhoSq_ac_eq_bd_iff.mpr hs] at ht
    exact ht
  · intro ht
    have hb := C.lower_of_realized ht
    rw [markedChartLength, mul_assoc, C.reflectionHalf_bc, dOff] at hb
    linarith only [hb, Real.sqrt_lt_sqrt C.off_nonneg C.rhoSq_ac_lt_bc]
  · intro ht
    have hb := C.lower_of_realized ht
    rw [markedChartLength, mul_assoc, C.reflectionHalf_ad, dOff] at hb
    linarith only [hb, Real.sqrt_lt_sqrt C.off_nonneg C.rhoSq_ac_lt_ad]

private theorem hinge_lt_sqrt_inv {t : ℝ} (hh : C.H = C.u * C.v)
    (ht : 0 < t) (hlt : t < C.U) : C.dHinge < Real.sqrt (1 / t) := by
  have hsq : C.dHinge ^ 2 < 1 / t := by
    rw [C.dHinge_sq, ← one_div]
    exact one_div_lt_one_div_of_lt ht hlt
  have hs := Real.sqrt_lt_sqrt (sq_nonneg C.dHinge) hsq
  rwa [Real.sqrt_sq (le_trans zero_le_one (C.dHinge_gt_one hh).le)] at hs

/-- On the hinge the unique possible unordered active pair is ac, and its retraced common perpendicular attains the first clock. -/
theorem hinge_realizing_charts (hh : C.H = C.u * C.v) :
    firstActive w = ((2 * C.dHinge : ℝ) : WithTop ℝ) ∧
    chartRealizes w (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3) (2 * C.dHinge) ∧
    ¬ chartRealizes w (C.σ 1) (C.σ 3) (C.σ 0) (C.σ 2) (2 * C.dHinge) ∧
    ¬ chartRealizes w (C.σ 0) (C.σ 3) (C.σ 1) (C.σ 2) (2 * C.dHinge) ∧
    ¬ chartRealizes w (C.σ 1) (C.σ 2) (C.σ 0) (C.σ 3) (2 * C.dHinge) := by
  refine ⟨C.firstActive_hinge hh, ?_, ?_, ?_, ?_⟩
  · let P := oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot
    refine ⟨C.active_ac_hinge hh, C.hingeFoot, P, P,
      ⟨C.four_ac, (C.hinge_feasible (C.active_ac_hinge hh)).1,
        C.hinge_opposite_inside, C.hinge_opposite_inside,
        markedFoot.mem_a C.independent C.four_ac, markedFoot.mem_b C.independent C.four_ac,
        mem_faces.mpr C.hinge_opposite_bary_b, mem_faces.mpr C.hinge_opposite_bary_d⟩,
      C.hinge_perimeter⟩
  · intro ht
    exact (ProductEndpoint.ActiveEdge.nonRightFacePair ht.1).2 (C.dihedral_bd_hinge hh)
  · intro ht
    have hb := C.lower_of_realized ht
    rw [markedChartLength, mul_assoc, C.reflectionHalf_bc, C.hinge_rhoSq_bc hh] at hb
    linarith only [hb, C.hinge_lt_sqrt_inv hh C.hy0 (C.hinge_y_lt_U hh)]
  · intro ht
    have hb := C.lower_of_realized ht
    rw [markedChartLength, mul_assoc, C.reflectionHalf_ad, C.hinge_rhoSq_ad hh] at hb
    linarith only [hb, C.hinge_lt_sqrt_inv hh C.hx0 (C.hinge_x_lt_U hh)]

end HearingTetrahedra.FirstActive.NonzeroPairChart
