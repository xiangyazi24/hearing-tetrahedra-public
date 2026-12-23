import HearingTetrahedra.Wave.RowEvaluation.FrontPole
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndAmplitude
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkChart

/-!
# Coordinates of the directions at the end of a glide band

For the pole with the sign `-1` the developed vertical difference of the two sides of a
two-mirror orbit is the coordinate `v 1 + v 2` across the hyperplane of the pole times a
function without zeros. With the horizontal difference and the mean vertical cosine it gives
coordinates in which the reflection at the pole changes the sign of the first coordinate only.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.PoleEnd

variable {a b c d T : ℝ}

/-- The vertical difference divided by the coordinate across the hyperplane of the pole. -/
def crossRatio (a b c d : ℝ) (v : MirrorTriple) : ℝ :=
  -(b + a * c * (v 2 - v 1) / (mirrorRad 1 v + mirrorRad 2 v)) / d

/-- The vertical difference, the horizontal difference and the mean vertical cosine. -/
def endCross (a b c d : ℝ) (v : MirrorTriple) : MirrorTriple :=
  ![mirrorMatch a b c d v 1, mirrorMatch a b c d v 0,
    mirrorMatch a b c d v 2 - mirrorMatch a b c d v 1 / 2]

/-- The directions at which the coordinates are used. -/
def EndGood (a b c d T : ℝ) (v : MirrorTriple) : Prop :=
  MirrorGood a b c d T v ∧ crossRatio a b c d v < 0

/-- The linear map from the matching map to the coordinates. -/
def endLinear : MirrorTriple →L[ℝ] MirrorTriple :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' !![0, 1, 0; 1, 0, 0; 0, -1 / 2, 1])

/-- The coordinates are a linear function of the matching map. -/
theorem endCross_eq (a b c d : ℝ) (v : MirrorTriple) :
    endCross a b c d v = endLinear (mirrorMatch a b c d v) := by
  funext i
  fin_cases i
  · simp [endLinear, endCross, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [endLinear, endCross, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [endLinear, endCross, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- The coordinates are smooth where both radial components do not vanish. -/
theorem contDiffAt_endCross (a b c d : ℝ) {v : MirrorTriple} (h1 : 0 < 1 - v 0 ^ 2 - v 1 ^ 2)
    (h2 : 0 < 1 - v 0 ^ 2 - v 2 ^ 2) : ContDiffAt ℝ ∞ (endCross a b c d) v := by
  rw [show endCross a b c d = fun v => endLinear (mirrorMatch a b c d v) from
    funext (endCross_eq a b c d)]
  exact endLinear.contDiff.contDiffAt.comp v (contDiffAt_mirrorMatch a b c d h1 h2)

/-- The Jacobian of the coordinates. -/
theorem abs_det_endCross (h : MirrorConstants a b c d) (hT1 : T < 1) {v : MirrorTriple}
    (hv : MirrorGood a b c d T v) :
    0 < mirrorJac a b c d v ∧ |(fderiv ℝ (endCross a b c d) v).det| = (mirrorJac a b c d v)⁻¹ := by
  have hr := hv.rad hT1
  obtain ⟨h1, h2⟩ := det_mirrorMatch h hT1 hv
  refine ⟨h2, ?_⟩
  have h3 := ((contDiffAt_mirrorMatch a b c d hr.1 hr.2).differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (endCross a b c d)
      (endLinear.comp (fderiv ℝ (mirrorMatch a b c d) v)) v := by
    rw [show endCross a b c d = fun v => endLinear (mirrorMatch a b c d v) from
      funext (endCross_eq a b c d)]
    exact endLinear.hasFDerivAt.comp v h3
  have h5 : endLinear.det = -1 := by
    change LinearMap.det (Matrix.toLin'
      (!![0, 1, 0; 1, 0, 0; 0, -1 / 2, 1] : Matrix (Fin 3) (Fin 3) ℝ)) = _
    rw [LinearMap.det_toLin', Matrix.det_fin_three]
    simp
  have h6 : (endLinear.comp (fderiv ℝ (mirrorMatch a b c d) v)).det =
      endLinear.det * (fderiv ℝ (mirrorMatch a b c d) v).det := LinearMap.det_comp _ _
  rw [h4.fderiv, h6, h5, h1, neg_one_mul, neg_neg, abs_of_pos (inv_pos.mpr h2)]

/-- The vertical difference has the coordinate across the hyperplane of the pole as a factor. -/
theorem endCross_across (a b c d : ℝ) {v : MirrorTriple} (h1 : 0 < 1 - v 0 ^ 2 - v 1 ^ 2)
    (h2 : 0 < 1 - v 0 ^ 2 - v 2 ^ 2) :
    endCross a b c d v 0 = poleCoord (-1) v * crossRatio a b c d v := by
  have r1 : mirrorRad 1 v ^ 2 = 1 - v 0 ^ 2 - v 1 ^ 2 := Real.sq_sqrt h1.le
  have r2 : mirrorRad 2 v ^ 2 = 1 - v 0 ^ 2 - v 2 ^ 2 := Real.sq_sqrt h2.le
  have p1 : 0 < mirrorRad 1 v := Real.sqrt_pos.mpr h1
  have p2 : 0 < mirrorRad 2 v := Real.sqrt_pos.mpr h2
  have h3 : mirrorRad 1 v - mirrorRad 2 v =
      (v 1 + v 2) * (v 2 - v 1) / (mirrorRad 1 v + mirrorRad 2 v) := by
    rw [eq_div_iff (by positivity)]
    linear_combination r1 - r2
  change (c * v 0 + -b / d * v 1 + -a * c / d * mirrorRad 1 v) -
    (c * v 0 + -(-b) / d * v 2 + -a * c / d * mirrorRad 2 v) = _
  rw [poleCoord, crossRatio]
  linear_combination (-(a * c) / d) * h3

/-- The reflection at the pole exchanges the two radial components. -/
theorem mirrorRad_reflection (v : MirrorTriple) :
    mirrorRad 1 (poleReflection (-1) v) = mirrorRad 2 v ∧
      mirrorRad 2 (poleReflection (-1) v) = mirrorRad 1 v := by
  constructor
  · change Real.sqrt (1 - v 0 ^ 2 - (-1 * v 2) ^ 2) = Real.sqrt (1 - v 0 ^ 2 - v 2 ^ 2)
    rw [neg_one_mul, neg_sq]
  · change Real.sqrt (1 - v 0 ^ 2 - (-1 * v 1) ^ 2) = Real.sqrt (1 - v 0 ^ 2 - v 1 ^ 2)
    rw [neg_one_mul, neg_sq]

/-- The reflection at the pole exchanges the two longitudinal cosines. -/
theorem mirrorQ_reflection (a d : ℝ) (v : MirrorTriple) :
    mirrorQ a d 1 (poleReflection (-1) v) = mirrorQ a d 2 v ∧
      mirrorQ a d 2 (poleReflection (-1) v) = mirrorQ a d 1 v := by
  obtain ⟨h1, h2⟩ := mirrorRad_reflection v
  constructor
  · rw [mirrorQ, h1]
    rfl
  · rw [mirrorQ, h2]
    rfl

/-- The horizontal cosines under the reflection at the pole. -/
theorem mirrorH_reflection (a b c d : ℝ) (v : MirrorTriple) :
    mirrorH a b c d 1 (poleReflection (-1) v) = -mirrorH a (-b) c d 2 v ∧
      mirrorH a (-b) c d 2 (poleReflection (-1) v) = -mirrorH a b c d 1 v := by
  obtain ⟨h1, h2⟩ := mirrorRad_reflection v
  constructor
  · rw [mirrorH, mirrorComponent, h1]
    change b * v 0 + c / d * (-1 * v 2) + -a * b / d * mirrorRad 2 v =
      -(-b * v 0 + c / d * v 2 + -a * -b / d * mirrorRad 2 v)
    ring
  · rw [mirrorH, mirrorComponent, h2]
    change -b * v 0 + c / d * (-1 * v 1) + -a * -b / d * mirrorRad 1 v =
      -(b * v 0 + c / d * v 1 + -a * b / d * mirrorRad 1 v)
    ring

/-- The vertical cosines under the reflection at the pole. -/
theorem mirrorU_reflection (a b c d : ℝ) (v : MirrorTriple) :
    mirrorU a b c d 1 (poleReflection (-1) v) = mirrorU a (-b) c d 2 v ∧
      mirrorU a (-b) c d 2 (poleReflection (-1) v) = mirrorU a b c d 1 v := by
  obtain ⟨h1, h2⟩ := mirrorRad_reflection v
  constructor
  · rw [mirrorU, mirrorComponent, h1]
    change c * v 0 + -b / d * (-1 * v 2) + -a * c / d * mirrorRad 2 v =
      c * v 0 + -(-b) / d * v 2 + -a * c / d * mirrorRad 2 v
    ring
  · rw [mirrorU, mirrorComponent, h2]
    change c * v 0 + -(-b) / d * (-1 * v 1) + -a * c / d * mirrorRad 1 v =
      c * v 0 + -b / d * v 1 + -a * c / d * mirrorRad 1 v
    ring

/-- The reflection at the pole changes the sign of the first coordinate only. -/
theorem endCross_reflection (a b c d : ℝ) (v : MirrorTriple) :
    endCross a b c d (poleReflection (-1) v) =
      ![-endCross a b c d v 0, endCross a b c d v 1, endCross a b c d v 2] := by
  obtain ⟨h1, h2⟩ := mirrorH_reflection a b c d v
  obtain ⟨h3, h4⟩ := mirrorU_reflection a b c d v
  funext i
  fin_cases i
  · change mirrorU a b c d 1 (poleReflection (-1) v) -
      mirrorU a (-b) c d 2 (poleReflection (-1) v) =
      -(mirrorU a b c d 1 v - mirrorU a (-b) c d 2 v)
    rw [h3, h4]
    ring
  · change mirrorH a b c d 1 (poleReflection (-1) v) -
      mirrorH a (-b) c d 2 (poleReflection (-1) v) =
      mirrorH a b c d 1 v - mirrorH a (-b) c d 2 v
    rw [h1, h2]
    ring
  · change mirrorU a b c d 1 (poleReflection (-1) v) -
        (mirrorU a b c d 1 (poleReflection (-1) v) -
          mirrorU a (-b) c d 2 (poleReflection (-1) v)) / 2 =
      mirrorU a b c d 1 v - (mirrorU a b c d 1 v - mirrorU a (-b) c d 2 v) / 2
    rw [h3, h4]
    ring

/-- The ratio is invariant under the reflection at the pole. -/
theorem crossRatio_reflection (a b c d : ℝ) (v : MirrorTriple) :
    crossRatio a b c d (poleReflection (-1) v) = crossRatio a b c d v := by
  obtain ⟨h1, h2⟩ := mirrorRad_reflection v
  rw [crossRatio, crossRatio, h1, h2, add_comm (mirrorRad 2 v)]
  change -(b + a * c * (-1 * v 1 - -1 * v 2) / _) / d = _
  rw [show -1 * v 1 - -1 * v 2 = v 2 - v 1 by ring]

/-- The density of the chart is invariant under the reflection at the pole. -/
theorem mirrorJac_reflection (a b c d : ℝ) (v : MirrorTriple) :
    mirrorJac a b c d (poleReflection (-1) v) = mirrorJac a b c d v := by
  obtain ⟨h1, h2⟩ := mirrorRad_reflection v
  obtain ⟨h3, h4⟩ := mirrorQ_reflection a d v
  obtain ⟨h5, h6⟩ := mirrorH_reflection a b c d v
  have h7 : mirrorSlope a b c d (poleReflection (-1) v) = mirrorSlope a b c d v := by
    rw [mirrorSlope, mirrorSlope, h3, h4, h5, h6]
    ring
  rw [mirrorJac, mirrorJac, h1, h2, h3, h4, h7, mul_comm (mirrorRad 2 v),
    mul_comm (mirrorQ a d 2 v)]

/-- The central direction is sent to the origin. -/
theorem endCross_center (h : MirrorConstants a b c d) : endCross a b c d ![a, 0, 0] = 0 := by
  rw [endCross_eq, h.match_center, map_zero]

/-- The ratio is smooth where both radial components do not vanish. -/
theorem contDiffAt_crossRatio (a b c d : ℝ) {v : MirrorTriple} (h1 : 0 < 1 - v 0 ^ 2 - v 1 ^ 2)
    (h2 : 0 < 1 - v 0 ^ 2 - v 2 ^ 2) : ContDiffAt ℝ ∞ (crossRatio a b c d) v := by
  have p1 : 0 < mirrorRad 1 v := Real.sqrt_pos.mpr h1
  have p2 : 0 < mirrorRad 2 v := Real.sqrt_pos.mpr h2
  have h3 : ContDiffAt ℝ ∞ (fun v : MirrorTriple => a * c * (v 2 - v 1)) v := by fun_prop
  unfold crossRatio
  exact ((contDiffAt_const.add (h3.div ((contDiffAt_mirrorRad 1 h1).add
    (contDiffAt_mirrorRad 2 h2)) (by positivity))).neg).div_const d

/-- The density of the chart is smooth at good directions. -/
theorem contDiffAt_mirrorJac (hT1 : T < 1) {v : MirrorTriple} (hv : MirrorGood a b c d T v) :
    ContDiffAt ℝ ∞ (mirrorJac a b c d) v := by
  have hr := hv.rad hT1
  unfold mirrorJac
  exact ((contDiffAt_mirrorRad 1 hr.1).mul (contDiffAt_mirrorRad 2 hr.2)).div
    (((contDiffAt_mirrorQ a d 1 hr.1).mul (contDiffAt_mirrorQ a d 2 hr.2)).mul
      (contDiffAt_mirrorSlope a b c d hr.1 hr.2 hv.2.2.1.ne' hv.2.2.2.1.ne'))
    (mul_pos (mul_pos hv.2.2.1 hv.2.2.2.1) hv.2.2.2.2).ne'

/-- Good directions fill a neighbourhood of the central direction. -/
theorem eventually_endGood (h : MirrorConstants a b c d) (hT : a ^ 2 < T) (hT1 : T < 1) :
    ∀ᶠ v in 𝓝 (![a, 0, 0] : MirrorTriple), EndGood a b c d T v := by
  have hr := (h.good_center hT).rad hT1
  refine (h.eventually_good hT hT1).and
    ((contDiffAt_crossRatio a b c d hr.1 hr.2).continuousAt.eventually_lt continuousAt_const ?_)
  have h1 : crossRatio a b c d ![a, 0, 0] = -(b / d) := by
    simp [crossRatio, neg_div]
  rw [h1]
  exact neg_neg_of_pos (div_pos h.b_pos h.d_pos)

/-- The coordinates, the ratio and the density of the chart at the closed directions. -/
theorem endClosed_data (h : MirrorConstants a b c d) :
    ∀ᶠ u in 𝓝 (0 : ℝ), 0 < closedRadius a c d u ∧
      endCross a b c d (mirrorClosed a b c d u) = ![0, 0, u] ∧
      crossRatio a b c d (mirrorClosed a b c d u) =
        -(b * Real.sqrt (1 - u ^ 2) / closedRadius a c d u) ∧
      mirrorJac a b c d (mirrorClosed a b c d u) =
        closedRadius a c d u ^ 2 / (2 * b * (1 - u ^ 2)) := by
  have hd := h.d_pos.ne'
  have hb := h.b_pos.ne'
  have hpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < closedRadius a c d u := by
    have hc : Continuous (closedRadius a c d) := by
      unfold closedRadius
      fun_prop
    exact continuousAt_const.eventually_lt hc.continuousAt (by simpa [closedRadius] using h.d_pos)
  have h1u : ∀ᶠ u in 𝓝 (0 : ℝ), u ^ 2 < 1 := by
    have hc : Continuous fun u : ℝ => u ^ 2 := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [h.closed_data, hpos, h1u] with u hcl hR hu
  obtain ⟨r1, r2, q1, q2, hs, hm⟩ := hcl
  have hs2 : Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) = 1 - u ^ 2 :=
    Real.mul_self_sqrt (by linarith)
  refine ⟨hR, ?_, ?_, ?_⟩
  · rw [endCross, hm]
    simp
  · rw [crossRatio, r1, r2]
    change -(b + a * c * (b * u / d - -(b * u) / d) /
      (closedRadius a c d u + closedRadius a c d u)) / d = _
    have h1 : closedRadius a c d u + a * c * u / d = d * Real.sqrt (1 - u ^ 2) := by
      rw [closedRadius]
      ring
    generalize closedRadius a c d u = R at hR h1 ⊢
    have hR' := hR.ne'
    field_simp at h1 ⊢
    linear_combination (-2) * h1
  · rw [mirrorJac, r1, r2, q1, q2, hs, hs2, closedRadius]
    ring

end HearingTetrahedra.Wave.PoleEnd
