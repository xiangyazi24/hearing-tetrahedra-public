import HearingTetrahedra.Wave.PoleEnd.PlaneJacobian
import HearingTetrahedra.Wave.RowEvaluation.PoleEndChart
import HearingTetrahedra.Wave.RowEvaluation.PolePair

/-!
# The chart of the directions at the end of a glide band

The coordinates across the hyperplane of the pole have a smooth inverse near the central
direction. In this chart the reflection at the pole is the reflection of the first coordinate,
and the closed directions form the last coordinate axis. The principal value and the integral
over the hyperplane are integrals in the chart.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.PoleMoment

namespace HearingTetrahedra.Wave.PoleEnd

/-- The inverse `χ` of the coordinates near the central direction. The closed directions with
parameters of modulus less than `ε` are its last coordinate axis. -/
structure EndMap (a b c d T ρ : ℝ) (χ : Plane × ℝ → Dir) (ε : ℝ) : Prop where
  /-- The radius of the ball is positive. -/
  ball_pos : 0 < ρ
  /-- The range of the parameters is positive. -/
  range_pos : 0 < ε
  /-- The chart is smooth. -/
  smooth : ContDiff ℝ ∞ χ
  /-- The chart takes good values. -/
  good : ∀ x, EndGood a b c d T (χ x)
  /-- The directions of the ball are good. -/
  ball_good : ∀ v ∈ Metric.closedBall ![a, 0, 0] ρ, EndGood a b c d T v
  /-- The chart is a left inverse on the ball. -/
  left : ∀ v ∈ Metric.closedBall ![a, 0, 0] ρ, ∀ x, endCross a b c d v = planeTriple x → χ x = v
  /-- The chart is a right inverse where it reaches the ball. -/
  right : ∀ x, χ x ∈ Metric.closedBall ![a, 0, 0] ρ → endCross a b c d (χ x) = planeTriple x
  /-- The chart reaches the ball only from a compact set. -/
  compact : ∃ C : Set (Plane × ℝ), IsCompact C ∧
    ∀ x, χ x ∈ Metric.closedBall ![a, 0, 0] ρ → x ∈ C
  /-- Change of variables for functions supported in the ball. -/
  change : ∀ f : Dir → ℂ, (∀ v ∉ Metric.closedBall ![a, 0, 0] ρ, f v = 0) →
    ∫ v, f v = ∫ x, ((mirrorJac a b c d (χ x) : ℝ) : ℂ) * f (χ x)
  /-- The parameters are less than one. -/
  unit : ∀ u, |u| < ε → 0 < 1 - u ^ 2
  /-- The closed directions in the chart. -/
  closed : ∀ u, |u| < ε → χ (0, u) = mirrorClosed a b c d u
  /-- The radial component of the closed directions is positive. -/
  radius : ∀ u, |u| < ε → 0 < closedRadius a c d u
  /-- The ratio at the closed directions. -/
  ratio : ∀ u, |u| < ε → crossRatio a b c d (mirrorClosed a b c d u) =
    -(b * Real.sqrt (1 - u ^ 2) / closedRadius a c d u)
  /-- The density at the closed directions. -/
  jacobian : ∀ u, |u| < ε → mirrorJac a b c d (mirrorClosed a b c d u) =
    closedRadius a c d u ^ 2 / (2 * b * (1 - u ^ 2))
  /-- The radial components and the longitudinal cosines at the closed directions. -/
  cosines : ∀ u, |u| < ε → mirrorRad 1 (mirrorClosed a b c d u) = closedRadius a c d u ∧
    mirrorQ a d 1 (mirrorClosed a b c d u) = Real.sqrt (1 - u ^ 2) ∧
    mirrorQ a d 2 (mirrorClosed a b c d u) = Real.sqrt (1 - u ^ 2)
  /-- The coordinates of the closed directions. -/
  cross : ∀ u, |u| < ε → endCross a b c d (mirrorClosed a b c d u) = ![0, 0, u]
  /-- The axis meets the ball only at small parameters. -/
  axis_near : ∀ u, χ (0, u) ∈ Metric.closedBall ![a, 0, 0] ρ → |u| < ε
  /-- The closed directions in the ball have small parameters. -/
  closed_near : ∀ u, mirrorClosed a b c d u ∈ Metric.closedBall ![a, 0, 0] ρ → |u| < ε

variable {a b c d T : ℝ}

/-- **The chart exists.** -/
theorem exists_endMap (hc : MirrorConstants a b c d) (hT : a ^ 2 < T) (hT1 : T < 1) :
    ∃ (ρ : ℝ) (χ : Plane × ℝ → Dir) (ε : ℝ), EndMap a b c d T ρ χ ε := by
  have hbd := div_pos hc.b_pos hc.d_pos
  obtain ⟨χ, ρ₁, hρ₁, hχ, hgood, hleft, hright, ⟨C, hC, hCx⟩, -, hchange⟩ :=
    exists_full_chart (F := endCross a b c d) (G := EndGood a b c d T)
      (D := fun v => (mirrorJac a b c d v)⁻¹) (endCross_center hc) (eventually_endGood hc hT hT1)
      (fun v hv => contDiffAt_endCross a b c d (hv.1.rad hT1).1 (hv.1.rad hT1).2)
      fun v hv => by
        obtain ⟨h1, h2⟩ := abs_det_endCross hc hT1 hv.1
        exact ⟨inv_pos.mpr h1, h2⟩
  have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), mirrorClosed a b c d u ∈ Metric.closedBall ![a, 0, 0] ρ₁ := by
    have h2 := (continuous_mirrorClosed a b c d).tendsto 0
    rw [mirrorClosed_zero] at h2
    exact h2.eventually (Metric.closedBall_mem_nhds _ hρ₁)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (h1.and ((endClosed_data hc).and hc.closed_data))
  have hu {u : ℝ} (h : |u| < ε) := hball (y := u) (by simpa using h)
  have hr := (hc.good_center hT).rad hT1
  have h3 : ∀ᶠ v in 𝓝 (![a, 0, 0] : MirrorTriple), |endCross a b c d v 2| < ε := by
    have h4 : ContinuousAt (fun v => |endCross a b c d v 2|) ![a, 0, 0] :=
      ((continuous_apply (2 : Fin 3)).continuousAt.comp
        (contDiffAt_endCross a b c d hr.1 hr.2).continuousAt).abs
    refine h4.eventually_lt continuousAt_const ?_
    rw [endCross_center hc]
    simpa using hε
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp h3
  let ρ := min ρ₁ (min (ρ₂ / 2) (b / d * ε / 2))
  have r0 : 0 < ρ := lt_min hρ₁ (lt_min (by positivity) (by positivity))
  have r1 : ρ ≤ ρ₁ := min_le_left _ _
  have r2 : ρ ≤ ρ₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : ρ ≤ b / d * ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Metric.closedBall ![a, 0, 0] ρ ⊆ Metric.closedBall (![a, 0, 0] : Dir) ρ₁ :=
    Metric.closedBall_subset_closedBall r1
  refine ⟨ρ, χ, ε,
    { ball_pos := r0
      range_pos := hε
      smooth := hχ
      good := hgood
      ball_good := fun v hv => (hleft v (hsub hv)).1
      left := fun v hv => (hleft v (hsub hv)).2
      right := fun x hx => hright x (hsub hx)
      compact := ⟨C, hC, fun x hx => hCx x (hsub hx)⟩
      change := fun f hf => by
        simpa only [inv_inv] using hchange f fun v hv => hf v fun h => hv (hsub h)
      unit := fun u h => ?_
      closed := fun u h => ?_
      radius := fun u h => (hu h).2.1.1
      ratio := fun u h => (hu h).2.1.2.2.1
      jacobian := fun u h => (hu h).2.1.2.2.2
      cosines := fun u h => ⟨(hu h).2.2.1, (hu h).2.2.2.2.1, (hu h).2.2.2.2.2.1⟩
      cross := fun u h => (hu h).2.1.2.1
      axis_near := fun u h => ?_
      closed_near := fun u h => ?_ }⟩
  · have h4 := (hu h).2.1.2.2.2
    have h5 := (abs_det_endCross hc hT1 (hleft _ (hu h).1).1.1).1
    rw [h4] at h5
    by_contra h6
    exact h5.not_ge (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [hc.b_pos]) (not_lt.mp h6)))
  · refine (hleft _ (hu h).1).2 _ ((hu h).2.1.2.1.trans ?_)
    funext i
    fin_cases i <;> rfl
  · have h4 := hball₂ _ (Metric.closedBall_subset_ball (by linarith) h)
    rwa [hright _ (hsub h)] at h4
  · have h4 := (dist_le_pi_dist (mirrorClosed a b c d u) ![a, 0, 0] 2).trans
      (Metric.mem_closedBall.mp h)
    have h5 : dist (mirrorClosed a b c d u 2) ((![a, 0, 0] : Dir) 2) = b / d * |u| := by
      change dist (b * u / d) 0 = _
      rw [dist_zero_right, Real.norm_eq_abs, mul_div_right_comm, abs_mul, abs_of_pos hbd]
    rw [h5] at h4
    have h6 : b / d * |u| < b / d * ε := by nlinarith [mul_pos hbd hε]
    exact lt_of_mul_lt_mul_left h6 hbd.le

/-- The density of the principal value in the chart: the density of the change of variables times
the ratio. -/
def endWeight (a b c d : ℝ) (v : Dir) : ℝ := mirrorJac a b c d v * crossRatio a b c d v

/-- The components of the reflected point of the chart. -/
theorem crossFlip_apply (x : Plane × ℝ) :
    planeTriple (crossFlip x) = ![-x.1 0, x.1 1, x.2] := by
  funext i
  fin_cases i
  · change (stretch crossUnit (-1) x.1) 0 = -x.1 0
    simp [stretch, inner_crossUnit]
    simp [crossUnit]
    ring
  · change (stretch crossUnit (-1) x.1) 1 = x.1 1
    simp [stretch, crossUnit]
  · rfl

/-- The central direction lies on the hyperplane of the pole. -/
theorem poleCoord_center (a : ℝ) : poleCoord (-1) (![a, 0, 0] : Dir) = 0 := by
  simp [poleCoord]

/-- The reflection at the pole is an involution. -/
theorem poleReflection_twice (v : Dir) : poleReflection (-1) (poleReflection (-1) v) = v := by
  funext i
  fin_cases i
  · rfl
  · change -1 * (-1 * v 1) = v 1
    ring
  · change -1 * (-1 * v 2) = v 2
    ring

/-- The reflection at the pole maps the ball to itself. -/
theorem poleReflection_mem {ρ : ℝ} {v : Dir} (hv : v ∈ Metric.closedBall ![a, 0, 0] ρ) :
    poleReflection (-1) v ∈ Metric.closedBall ![a, 0, 0] ρ :=
  reflection_mem (Or.inr rfl) (poleCoord_center a) (by rwa [poleReflection_twice])

namespace EndMap

variable {ρ ε : ℝ} {χ : Plane × ℝ → Dir}

/-- The reflection of the chart is the reflection at the pole. -/
theorem flip (h : EndMap a b c d T ρ χ ε) {x : Plane × ℝ}
    (hx : χ x ∈ Metric.closedBall ![a, 0, 0] ρ) :
    χ (crossFlip x) = poleReflection (-1) (χ x) := by
  refine h.left _ (poleReflection_mem hx) _ ?_
  rw [endCross_reflection, h.right x hx, crossFlip_apply]
  rfl

/-- The density in the chart is smooth. -/
theorem contDiff_weight (h : EndMap a b c d T ρ χ ε) (hT1 : T < 1) :
    ContDiff ℝ ∞ fun x => endWeight a b c d (χ x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hg := h.good x
  have hr := hg.1.rad hT1
  exact ((contDiffAt_mirrorJac hT1 hg.1).mul
    (contDiffAt_crossRatio a b c d hr.1 hr.2)).comp x h.smooth.contDiffAt

/-- The chart returns to the point after two reflections. -/
theorem flip_flip (x : Plane × ℝ) : crossFlip (crossFlip x) = x := by
  have h1 := crossFlip_apply (crossFlip x)
  have h2 := crossFlip_apply x
  have e0 : (crossFlip x).1 0 = -x.1 0 := congrFun h2 0
  have e1 : (crossFlip x).1 1 = x.1 1 := congrFun h2 1
  refine Prod.ext ?_ rfl
  ext i
  fin_cases i
  · have h3 : (crossFlip (crossFlip x)).1 0 = -(crossFlip x).1 0 := congrFun h1 0
    exact h3.trans ((congrArg Neg.neg e0).trans (neg_neg _))
  · have h3 : (crossFlip (crossFlip x)).1 1 = (crossFlip x).1 1 := congrFun h1 1
    exact h3.trans e1

/-- **The principal value in the chart.** -/
theorem change_pole (h : EndMap a b c d T ρ χ ε) (hT1 : T < 1) {n : Dir → ℂ}
    (hn : ∀ v ∉ Metric.closedBall ![a, 0, 0] ρ, n v = 0) (F : Dir → ℂ) :
    ∫ v, (n v * F v - n (poleReflection (-1) v) * F (poleReflection (-1) v)) /
        (2 * (poleCoord (-1) v : ℂ)) =
      ∫ x, crossQuotient (fun x => (endWeight a b c d (χ x) : ℂ) * n (χ x) * F (χ x)) x := by
  rw [h.change _ fun v hv => by
    have h1 : n (poleReflection (-1) v) = 0 := hn _ fun h2 =>
      hv (reflection_mem (Or.inr rfl) (poleCoord_center a) h2)
    simp [hn v hv, h1]]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : χ x ∈ Metric.closedBall ![a, 0, 0] ρ
  · have hr := (h.good x).1.rad hT1
    have h1 : x.1 0 = poleCoord (-1) (χ x) * crossRatio a b c d (χ x) :=
      (congrFun (h.right x hx) 0).symm.trans (endCross_across a b c d hr.1 hr.2)
    have h2 : (crossRatio a b c d (χ x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.good x).2.ne
    beta_reduce
    rw [crossQuotient, h.flip hx, h1, endWeight, endWeight, mirrorJac_reflection,
      crossRatio_reflection]
    push_cast
    by_cases h3 : (poleCoord (-1) (χ x) : ℂ) = 0
    · simp [h3]
    · field_simp
  · have h1 : n (χ (crossFlip x)) = 0 := hn _ fun h2 => hx (by
      have h3 := h.flip h2
      rw [flip_flip] at h3
      rw [h3]
      exact poleReflection_mem h2)
    have h2 : n (poleReflection (-1) (χ x)) = 0 := hn _ fun h2 =>
      hx (reflection_mem (Or.inr rfl) (poleCoord_center a) h2)
    simp [crossQuotient, h1, h2, hn _ hx]

/-- Points of the hyperplane near the centre. -/
theorem polePlane_mem {r : ℝ} {p : ℝ × ℝ} (hp : p ∈ Metric.closedBall ((a, 0) : ℝ × ℝ) r) :
    polePlane (-1) p ∈ Metric.closedBall ![a, 0, 0] r := by
  have h1 := Metric.mem_closedBall.mp hp
  rw [Prod.dist_eq, max_le_iff] at h1
  have h0 : 0 ≤ r := dist_nonneg.trans h1.1
  refine (dist_pi_le_iff h0).mpr fun i => ?_
  fin_cases i
  · exact h1.1
  · exact h1.2
  · change dist (-1 * p.2) 0 ≤ r
    rw [neg_one_mul, dist_zero_right, norm_neg, ← dist_zero_right]
    exact h1.2

/-- The chart on the hyperplane of the pole. -/
theorem chart_plane (h : EndMap a b c d T ρ χ ε) (hT1 : T < 1) {p : ℝ × ℝ}
    (hp : p ∈ Metric.closedBall ((a, 0) : ℝ × ℝ) ρ) :
    χ (planeSlice (planeMap a b c d p)) = polePlane (-1) p := by
  have hg := h.ball_good _ (polePlane_mem hp)
  have hr := hg.1.rad hT1
  refine h.left _ (polePlane_mem hp) _ ?_
  funext i
  fin_cases i
  · refine (endCross_across a b c d hr.1 hr.2).trans ?_
    rw [poleCoord_plane, zero_mul]
    simp [planeTriple, planeSlice_apply]
  · simp [planeTriple, planeSlice_apply, planeMap]
  · simp [planeTriple, planeSlice_apply, planeMap]

/-- **The integral over the hyperplane of the pole in the chart.** The cutoff `β` is one where the
density `q` does not vanish. -/
theorem change_plane (h : EndMap a b c d T ρ χ ε) (hc : MirrorConstants a b c d) (hT1 : T < 1)
    {β : Dir → ℂ} (hβ : ∀ v ∉ Metric.closedBall ![a, 0, 0] ρ, β v = 0) {q : ℝ × ℝ → ℂ}
    (hq : ∀ p, q p ≠ 0 → p ∈ Metric.closedBall ((a, 0) : ℝ × ℝ) ρ ∧ β (polePlane (-1) p) = 1)
    (F : Dir → ℂ) :
    ∫ p, q p * F (polePlane (-1) p) = ∫ y, -(endWeight a b c d (χ (planeSlice y)) : ℂ) *
      (β (χ (planeSlice y)) * q (χ (planeSlice y) 0, χ (planeSlice y) 1)) *
        F (χ (planeSlice y)) := by
  let B : Set (ℝ × ℝ) := Metric.closedBall ((a, 0) : ℝ × ℝ) ρ
  have hgood {p : ℝ × ℝ} (hp : p ∈ B) := h.ball_good _ (polePlane_mem hp)
  refine integral_change volume (Φ := planeMap a b c d)
    (Φ' := fun p => fderiv ℝ (planeMap a b c d) p) (B := B) measurableSet_closedBall
    (fun p hp => (planeMap_differential hc hT1 (hgood hp)).1) (fun p hp p' hp' he => ?_)
    (fun p hp => ?_) (fun y hy => ?_) fun p hp => ?_
  · have h1 := h.chart_plane hT1 hp
    rw [he, h.chart_plane hT1 hp'] at h1
    exact Prod.ext (congrFun h1 0).symm (congrFun h1 1).symm
  · by_contra h1
    exact hp (hq p (left_ne_zero_of_mul h1)).1
  · have h1 : χ (planeSlice y) ∈ Metric.closedBall ![a, 0, 0] ρ := by
      by_contra h2
      exact hy (by simp [hβ _ h2])
    have hr := (h.good (planeSlice y)).1.rad hT1
    have h2 := h.right _ h1
    have h3 : poleCoord (-1) (χ (planeSlice y)) = 0 := by
      have h4 := endCross_across a b c d hr.1 hr.2
      rw [h2] at h4
      have h5 : planeTriple (planeSlice y) 0 = 0 := by simp [planeTriple, planeSlice_apply]
      rw [h5] at h4
      exact (mul_eq_zero.mp h4.symm).resolve_right (h.good _).2.ne
    have h4 : polePlane (-1) (χ (planeSlice y) 0, χ (planeSlice y) 1) = χ (planeSlice y) := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · have h5 : χ (planeSlice y) 1 - -1 * χ (planeSlice y) 2 = 0 := h3
        change -1 * χ (planeSlice y) 1 = χ (planeSlice y) 2
        linarith
    refine ⟨(χ (planeSlice y) 0, χ (planeSlice y) 1), ?_, ?_⟩
    · have h5 := Metric.mem_closedBall.mp h1
      refine Metric.mem_closedBall.mpr ?_
      rw [Prod.dist_eq]
      exact max_le ((dist_le_pi_dist _ _ 0).trans h5) ((dist_le_pi_dist _ _ 1).trans h5)
    · rw [planeMap, h4, h2]
      simp [planeTriple, planeSlice_apply]
  · beta_reduce
    rw [h.chart_plane hT1 hp, (planeMap_differential hc hT1 (hgood hp)).2]
    change _ = _ * (_ * (_ * q p) * _)
    by_cases h1 : q p = 0
    · simp [h1]
    have h2 : (mirrorJac a b c d (polePlane (-1) p) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_det_endCross hc hT1 (hgood hp).1).1.ne'
    have h3 : (crossRatio a b c d (polePlane (-1) p) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hgood hp).2.ne
    rw [(hq p h1).2, endWeight]
    push_cast
    field_simp

end EndMap

end HearingTetrahedra.Wave.PoleEnd
