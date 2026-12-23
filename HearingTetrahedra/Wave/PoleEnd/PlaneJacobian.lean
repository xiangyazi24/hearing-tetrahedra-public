import HearingTetrahedra.Wave.PoleEnd.ChartIntegral
import HearingTetrahedra.Wave.PoleEnd.EndCoordinates

/-!
# The coordinates on the hyperplane of the pole

On the hyperplane `v 2 = -v 1` of the pole the horizontal difference and the mean vertical
cosine are coordinates. Their Jacobian is the Jacobian of the three coordinates divided by the
ratio between the vertical difference and the coordinate across the hyperplane.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.PoleEnd

variable {a b c d T : ℝ}

/-- The hyperplane of the pole as the image of a linear map. -/
def planeEmbed : ℝ × ℝ →L[ℝ] MirrorTriple :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ,
    -ContinuousLinearMap.snd ℝ ℝ ℝ]

/-- The values of the linear map. -/
theorem planeEmbed_apply (p : ℝ × ℝ) : planeEmbed p = polePlane (-1) p := by
  funext i
  fin_cases i <;> simp [planeEmbed, polePlane]

/-- The determinant of a linear map whose first component depends only on `t 1 + t 2`. -/
theorem det_across {A : MirrorTriple →L[ℝ] MirrorTriple} {g : ℝ}
    (hA : ∀ t, A t 0 = (t 1 + t 2) * g) :
    A.det = g * ((((ContinuousLinearMap.proj (1 : Fin 3) : MirrorTriple →L[ℝ] ℝ).comp A).comp
      planeEmbed).prod (((ContinuousLinearMap.proj (2 : Fin 3) : MirrorTriple →L[ℝ] ℝ).comp
        A).comp planeEmbed)).det := by
  let m : Fin 3 → Fin 3 → ℝ := fun i j => A (Pi.single j 1) i
  have e1 : planeEmbed (1, 0) = Pi.single 0 1 := by
    rw [planeEmbed_apply]
    funext i
    fin_cases i <;> simp [polePlane]
  have e2 : planeEmbed (0, 1) = Pi.single 1 1 - Pi.single 2 1 := by
    rw [planeEmbed_apply]
    funext i
    fin_cases i <;> simp [polePlane]
  have h0 : m 0 0 = 0 ∧ m 0 1 = g ∧ m 0 2 = g := by
    simp only [m, hA]
    simp
  have h1 : A.det = Matrix.det (Matrix.of m) := by
    change A.toLinearMap.det = _
    rw [← LinearMap.det_toMatrix']
    congr 1
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (((ContinuousLinearMap.proj (1 : Fin 3) :
    MirrorTriple →L[ℝ] ℝ).comp A).comp planeEmbed).prod
      (((ContinuousLinearMap.proj (2 : Fin 3) : MirrorTriple →L[ℝ] ℝ).comp A).comp planeEmbed)
  have hL (p : ℝ × ℝ) : L p = (A (planeEmbed p) 1, A (planeEmbed p) 2) := rfl
  have h2 : L.det = m 1 0 * (m 2 1 - m 2 2) - (m 1 1 - m 1 2) * m 2 0 := by
    change L.toLinearMap.det = _
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
      Module.Basis.finTwoProd_one, ContinuousLinearMap.coe_coe, hL, e1, e2, map_sub,
      Module.Basis.coe_finTwoProd_repr, Pi.sub_apply, m]
    simp
  change _ = g * L.det
  rw [h1, h2, Matrix.det_fin_three]
  simp only [Matrix.of_apply, h0.1, h0.2.1, h0.2.2]
  ring

/-- The two coordinates on the hyperplane of the pole. -/
def planeMap (a b c d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (endCross a b c d (polePlane (-1) p) 1, endCross a b c d (polePlane (-1) p) 2)

/-- The coordinate across the hyperplane vanishes on it. -/
theorem poleCoord_plane (p : ℝ × ℝ) : poleCoord (-1) (polePlane (-1) p) = 0 := by
  change p.2 - -1 * (-1 * p.2) = 0
  ring

/-- The derivative of the first coordinate at a point of the hyperplane of the pole. -/
theorem fderiv_endCross_across {v : MirrorTriple} (h1 : 0 < 1 - v 0 ^ 2 - v 1 ^ 2)
    (h2 : 0 < 1 - v 0 ^ 2 - v 2 ^ 2) (hv : poleCoord (-1) v = 0) (t : MirrorTriple) :
    fderiv ℝ (endCross a b c d) v t 0 = (t 1 + t 2) * crossRatio a b c d v := by
  have h3 := ((contDiffAt_endCross a b c d h1 h2).differentiableAt (by simp)).hasFDerivAt
  let π (i : Fin 3) : MirrorTriple →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h4 := (π 0).hasFDerivAt.comp v h3
  have h5 := ((contDiffAt_crossRatio a b c d h1 h2).differentiableAt (by simp)).hasFDerivAt
  let q : MirrorTriple →L[ℝ] ℝ := π 1 + π 2
  have hq (w : MirrorTriple) : q w = poleCoord (-1) w := by
    change w 1 + w 2 = w 1 - -1 * w 2
    ring
  have h6 : HasFDerivAt (poleCoord (-1)) q v :=
    q.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun w => (hq w).symm)
  have h7 := h6.mul h5
  have c1 : Continuous fun v : MirrorTriple => 1 - v 0 ^ 2 - v 1 ^ 2 := by fun_prop
  have c2 : Continuous fun v : MirrorTriple => 1 - v 0 ^ 2 - v 2 ^ 2 := by fun_prop
  have h8 : (fun w => endCross a b c d w 0) =ᶠ[𝓝 v]
      fun w => poleCoord (-1) w * crossRatio a b c d w := by
    filter_upwards [continuousAt_const.eventually_lt c1.continuousAt h1,
      continuousAt_const.eventually_lt c2.continuousAt h2] with w e1 e2
    exact endCross_across a b c d e1 e2
  have h9 := congrArg (fun A : MirrorTriple →L[ℝ] ℝ => A t)
    (h4.unique (h7.congr_of_eventuallyEq h8))
  rw [hv, zero_smul, zero_add] at h9
  refine h9.trans ?_
  change crossRatio a b c d v * (t 1 + t 2) = _
  ring

/-- **The Jacobian on the hyperplane of the pole.** -/
theorem planeMap_differential (h : MirrorConstants a b c d) (hT1 : T < 1) {p : ℝ × ℝ}
    (hv : EndGood a b c d T (polePlane (-1) p)) :
    HasFDerivAt (planeMap a b c d) (fderiv ℝ (planeMap a b c d) p) p ∧
      |(fderiv ℝ (planeMap a b c d) p).det| = (mirrorJac a b c d (polePlane (-1) p) *
        -crossRatio a b c d (polePlane (-1) p))⁻¹ := by
  have hr := hv.1.rad hT1
  let A := fderiv ℝ (endCross a b c d) (polePlane (-1) p)
  have h1 : HasFDerivAt (endCross a b c d) A (planeEmbed p) := by
    rw [planeEmbed_apply]
    exact ((contDiffAt_endCross a b c d hr.1 hr.2).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.comp p planeEmbed.hasFDerivAt
  let π (i : Fin 3) : MirrorTriple →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h3 (i : Fin 3) := (π i).hasFDerivAt.comp p h2
  have h4 : HasFDerivAt (planeMap a b c d) _ p := ((h3 1).prodMk (h3 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun q => by
      simp only [planeMap, ← planeEmbed_apply]
      rfl)
  have h5 := det_across (A := A) (g := crossRatio a b c d (polePlane (-1) p))
    (fderiv_endCross_across hr.1 hr.2 (poleCoord_plane p))
  obtain ⟨h6, h7⟩ := abs_det_endCross h hT1 hv.1
  refine ⟨h4.differentiableAt.hasFDerivAt, ?_⟩
  rw [h4.fderiv]
  have h8 : |A.det| = _ := h7
  rw [h5, abs_mul, abs_of_neg hv.2] at h8
  have h9 : 0 < -crossRatio a b c d (polePlane (-1) p) := neg_pos.mpr hv.2
  rw [mul_inv, ← h8, mul_comm (-crossRatio a b c d (polePlane (-1) p)), mul_assoc,
    mul_inv_cancel₀ h9.ne', mul_one]
  rfl

end HearingTetrahedra.Wave.PoleEnd
