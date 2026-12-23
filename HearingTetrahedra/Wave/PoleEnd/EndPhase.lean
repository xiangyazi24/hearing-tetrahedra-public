import HearingTetrahedra.Wave.PoleEnd.EndSlopes
import HearingTetrahedra.Wave.PoleMoment.MirrorPoleSection

/-!
# The phase at the end of a glide band

The length of the closed path, the longitudinal difference and the directions in the chart. On
the closed directions with the parameter `u` the length is `(X + Y) √(1 - u²)`, so the centre is
the only critical point, and the longitudinal difference vanishes. The slopes across the
hyperplane of the pole are odd in `u` up to the component in the direction of the normal of the
band.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.PoleMoment

namespace HearingTetrahedra.Wave.PoleEnd

/-- The length of the closed path in the chart. -/
def endLength (a d X Y : ℝ) (χ : Plane × ℝ → Dir) (x : Plane × ℝ) : ℝ :=
  Y * mirrorQ a d 1 (χ x) + X * mirrorQ a d 2 (χ x)

/-- The longitudinal difference in the chart. -/
def endSlope (a d : ℝ) (χ : Plane × ℝ → Dir) (x : Plane × ℝ) : ℝ :=
  mirrorQ a d 1 (χ x) - mirrorQ a d 2 (χ x)

variable {a b c d T ρ ε X Y : ℝ} {χ : Plane × ℝ → Dir}

namespace EndMap

/-- The length and the longitudinal difference are smooth. -/
theorem contDiff_phase (h : EndMap a b c d T ρ χ ε) (hT1 : T < 1) (X Y : ℝ) :
    ContDiff ℝ ∞ (endLength a d X Y χ) ∧ ContDiff ℝ ∞ (endSlope a d χ) := by
  obtain ⟨h1, h2⟩ := h.contDiff_cosines hT1
  exact ⟨(contDiff_const.mul h1).add (contDiff_const.mul h2), h1.sub h2⟩

/-- The values at the closed directions. -/
theorem phase_axis (h : EndMap a b c d T ρ χ ε) (X Y : ℝ) {u : ℝ} (hu : |u| < ε) :
    endLength a d X Y χ (0, u) = (X + Y) * Real.sqrt (1 - u ^ 2) ∧
      endSlope a d χ (0, u) = 0 := by
  obtain ⟨-, h1, h2⟩ := h.cosines u hu
  constructor
  · rw [endLength, h.closed u hu, h1, h2]
    ring
  · rw [endSlope, h.closed u hu, h1, h2, sub_self]

/-- The derivative along the closed directions. -/
theorem fderiv_axis {f : Plane × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {g : ℝ → ℝ} {g' u : ℝ} (hu : |u| < ε) (hfg : ∀ w, |w| < ε → f (0, w) = g w)
    (hg : HasDerivAt g g' u) : fderiv ℝ f (0, u) (0, 1) = g' := by
  have h1 : HasDerivAt (fun w : ℝ => ((0 : Plane), w)) (0, 1) u :=
    (hasDerivAt_const u (0 : Plane)).prodMk (hasDerivAt_id u)
  have h2 := ((hf.differentiable (by simp) (0, u)).hasFDerivAt).comp_hasDerivAt u h1
  refine h2.unique (hg.congr_of_eventuallyEq ?_)
  filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hu] with w hw
  exact hfg w hw

/-- The longitudinal difference is stationary along the closed directions, and the centre is the
only critical point of the length. -/
theorem phase_crit (h : EndMap a b c d T ρ χ ε) (hT1 : T < 1) (hL : 0 < X + Y) {u : ℝ}
    (hu : |u| < ε) : fderiv ℝ (endSlope a d χ) (0, u) (0, 1) = 0 ∧
      (u ≠ 0 → fderiv ℝ (endLength a d X Y χ) (0, u) (0, 1) ≠ 0) := by
  obtain ⟨h1, h2⟩ := h.contDiff_phase hT1 X Y
  refine ⟨fderiv_axis h2 hu (fun w hw => (h.phase_axis X Y hw).2) (hasDerivAt_const u 0),
    fun h0 => ?_⟩
  have h3 := ((((hasDerivAt_id u).pow 2).const_sub 1).sqrt (h.unit u hu).ne').const_mul (X + Y)
  rw [fderiv_axis h1 hu (fun w hw => (h.phase_axis X Y hw).1) h3]
  have h4 : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (h.unit u hu)).ne'
  refine mul_ne_zero hL.ne' (div_ne_zero ?_ (mul_ne_zero two_ne_zero h4))
  simpa using h0

/-- Both functions are stationary at the centre. -/
theorem phase_center (h : EndMap a b c d T ρ χ ε) (hc : MirrorConstants a b c d) (X Y : ℝ) :
    fderiv ℝ (endLength a d X Y χ) 0 = 0 ∧ fderiv ℝ (endSlope a d χ) 0 = 0 := by
  have h00 : χ 0 = ![a, 0, 0] := by
    have h1 := h.closed 0 (by simpa using h.range_pos)
    rwa [mirrorClosed_zero] at h1
  have hD (j : Fin 3) (hj : j ≠ 0) :
      HasFDerivAt (fun x => mirrorQ a d j (χ x)) (0 : Plane × ℝ →L[ℝ] ℝ) 0 := by
    have h1 := (h.smooth.differentiable (by simp) 0).hasFDerivAt
    have h2 := hasFDerivAt_mirrorQ_center hc hj
    rw [← h00] at h2
    exact (h2.comp 0 h1).congr_fderiv (ContinuousLinearMap.zero_comp _)
  constructor
  · have h1 := ((hD 1 (by decide)).const_mul Y).add ((hD 2 (by decide)).const_mul X)
    rw [smul_zero, smul_zero, add_zero] at h1
    exact h1.fderiv
  · have h1 := (hD 1 (by decide)).sub (hD 2 (by decide))
    rw [sub_zero] at h1
    exact h1.fderiv

/-- The slopes of the length and of the longitudinal difference across the hyperplane. -/
theorem phase_slope (h : EndMap a b c d T ρ χ ε) (hc : MirrorConstants a b c d) (hT1 : T < 1)
    (X Y : ℝ) {u : ℝ} (hu : χ (0, u) ∈ Metric.ball ![a, 0, 0] ρ) :
    crossDeriv crossUnit (endLength a d X Y χ) (0, u) =
        (X - Y) * (u / (2 * Real.sqrt (1 - u ^ 2))) ∧
      crossDeriv crossUnit (endSlope a d χ) (0, u) = -(u / Real.sqrt (1 - u ^ 2)) := by
  obtain ⟨h1, h2⟩ := h.contDiff_phase hT1 X Y
  obtain ⟨c1, c2⟩ := h.contDiff_cosines hT1
  obtain ⟨s1, s2⟩ := h.slope_cosines hc hT1 hu
  have d1 := hasDerivAt_across (c1.differentiable (by simp) (0, u))
  have d2 := hasDerivAt_across (c2.differentiable (by simp) (0, u))
  rw [s1] at d1
  rw [s2] at d2
  constructor
  · refine ((hasDerivAt_across (h1.differentiable (by simp) (0, u))).unique
      ((d1.const_mul Y).add (d2.const_mul X))).trans ?_
    ring
  · refine ((hasDerivAt_across (h2.differentiable (by simp) (0, u))).unique (d1.sub d2)).trans ?_
    ring

/-- The transverse cosines are smooth in the chart. -/
theorem contDiff_transverse (h : EndMap a b c d T ρ χ ε) (hT1 : T < 1) :
    ContDiff ℝ ∞ (fun x => mirrorH a (-b) c d 2 (χ x)) ∧
      ContDiff ℝ ∞ (fun x => mirrorU a (-b) c d 2 (χ x)) := by
  constructor
  · exact contDiff_iff_contDiffAt.mpr fun x => (contDiffAt_mirrorComponent _ _ _ 2
      ((h.good x).1.rad hT1).2).comp x h.smooth.contDiffAt
  · exact contDiff_iff_contDiffAt.mpr fun x => (contDiffAt_mirrorComponent _ _ _ 2
      ((h.good x).1.rad hT1).2).comp x h.smooth.contDiffAt

/-- The vertical cosine of the incoming side in the coordinates. -/
theorem mirrorU_cross (a b c d : ℝ) (v : MirrorTriple) :
    mirrorU a (-b) c d 2 v = endCross a b c d v 2 - endCross a b c d v 0 / 2 := by
  change _ = mirrorU a b c d 1 v - (mirrorU a b c d 1 v - mirrorU a (-b) c d 2 v) / 2 -
    (mirrorU a b c d 1 v - mirrorU a (-b) c d 2 v) / 2
  ring

/-- The transverse cosines at the closed directions. -/
theorem transverse_axis (h : EndMap a b c d T ρ χ ε) {u : ℝ} (hu : |u| < ε) :
    mirrorH a (-b) c d 2 (χ (0, u)) = 0 ∧ mirrorU a (-b) c d 2 (χ (0, u)) = u := by
  have h1 := h.cross u hu
  rw [h.closed u hu]
  constructor
  · have h2 : poleReflection (-1) (mirrorClosed a b c d u) = mirrorClosed a b c d u := by
      funext i
      fin_cases i
      · rfl
      · change -1 * (b * u / d) = -(b * u) / d
        ring
      · change -1 * (-(b * u) / d) = b * u / d
        ring
    have h3 := (mirrorH_reflection a b c d (mirrorClosed a b c d u)).1
    rw [h2] at h3
    have h4 : mirrorH a b c d 1 (mirrorClosed a b c d u) -
        mirrorH a (-b) c d 2 (mirrorClosed a b c d u) = 0 := congrFun h1 1
    linarith
  · rw [mirrorU_cross, h1]
    simp

/-- The slope of the vertical cosine is constant. -/
theorem slope_vertical (h : EndMap a b c d T ρ χ ε) (hT1 : T < 1) {u : ℝ}
    (hu : χ (0, u) ∈ Metric.ball ![a, 0, 0] ρ) :
    crossDeriv crossUnit (fun x => mirrorU a (-b) c d 2 (χ x)) (0, u) = -(1 / 2) := by
  have h1 := hasDerivAt_across ((h.contDiff_transverse hT1).2.differentiable (by simp) (0, u))
  have h2 := ((hasDerivAt_id (0 : ℝ)).div_const 2).const_sub u
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [h.line_near hu] with t ht
  rw [mirrorU_cross, ht.1]
  rfl

variable {e G : Point ≃ᵃⁱ[ℝ] Point} {ψ φ : ℝ} {o : OrthonormalBasis (Fin 3) ℝ Point}
  {p₀ : Point} {s : ℝ → ℝ}

/-- The closed directions in the frame. -/
theorem dir_axis (h : EndMap a b c d T ρ χ ε) (hf : MirrorFrame e ψ φ a b c d X Y o p₀ G)
    (hs : SmoothCosineBelow s T) {u : ℝ} (hu : |u| < ε) :
    closingDir e s φ (χ (0, u)) = -(Real.sqrt (1 - u ^ 2) • o 0 + u • o 2) := by
  obtain ⟨h1, h2⟩ := h.transverse_axis hu
  rw [closingDir_eq hf hs (h.good (0, u)).1.2.1, h1, h2, h.closed u hu, (h.cosines u hu).2.2,
    zero_smul, add_zero]

/-- The slope of the directions across the hyperplane. -/
theorem dir_slope (h : EndMap a b c d T ρ χ ε) (hc : MirrorConstants a b c d) (hT1 : T < 1)
    (hf : MirrorFrame e ψ φ a b c d X Y o p₀ G) (hs : SmoothCosineBelow s T) {u : ℝ}
    (hu : χ (0, u) ∈ Metric.ball ![a, 0, 0] ρ) :
    crossDeriv crossUnit (fun x => closingDir e s φ (χ x)) (0, u) =
      -((u / (2 * Real.sqrt (1 - u ^ 2))) • o 0 +
        crossDeriv crossUnit (fun x => mirrorH a (-b) c d 2 (χ x)) (0, u) • o 1 +
          (-(1 / 2 : ℝ)) • o 2) := by
  have hD : ContDiff ℝ ∞ fun x => closingDir e s φ (χ x) :=
    (contDiff_closingDir e hs.1 φ).comp h.smooth
  obtain ⟨c1, c2⟩ := h.contDiff_transverse hT1
  have d0 := hasDerivAt_across ((h.contDiff_cosines hT1).2.differentiable (by simp) (0, u))
  have d1 := hasDerivAt_across (c1.differentiable (by simp) (0, u))
  have d2 := hasDerivAt_across (c2.differentiable (by simp) (0, u))
  rw [(h.slope_cosines hc hT1 hu).2] at d0
  rw [h.slope_vertical hT1 hu] at d2
  refine (hasDerivAt_across (hD.differentiable (by simp) (0, u))).unique
    ((((d0.smul_const (o 0)).add (d1.smul_const (o 1))).add
      (d2.smul_const (o 2))).neg.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  exact closingDir_eq hf hs (h.good (acrossLine u t)).1.2.1

end EndMap

end HearingTetrahedra.Wave.PoleEnd
