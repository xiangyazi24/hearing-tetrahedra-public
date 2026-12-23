import HearingTetrahedra.Wave.PoleEnd.EndDirections
import HearingTetrahedra.Wave.PoleEnd.EndMap

/-!
# Slopes across the hyperplane of the pole

At the closed directions the derivatives of the chart, of the developed cosines and of the
numerator in the coordinate across the hyperplane of the pole are explicit. They follow from the
symmetry of the chart under the reflection at the pole and from the value of the coordinate
itself.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.PoleMoment

namespace HearingTetrahedra.Wave.PoleEnd

/-- The points of the chart on the line across the hyperplane of the pole. -/
def acrossLine (u t : ℝ) : Plane × ℝ := (t • crossUnit, u)

/-- The line starts at the closed direction. -/
theorem acrossLine_zero (u : ℝ) : acrossLine u 0 = (0, u) := by simp [acrossLine]

/-- The coordinates of the points of the line. -/
theorem acrossLine_triple (u t : ℝ) : planeTriple (acrossLine u t) = ![t, 0, u] := by
  funext i
  fin_cases i <;> simp [planeTriple, acrossLine, crossUnit]

/-- The derivative across the hyperplane is the derivative along the line. -/
theorem hasDerivAt_across {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane × ℝ → F} {u : ℝ} (hf : DifferentiableAt ℝ f (0, u)) :
    HasDerivAt (fun t => f (acrossLine u t)) (crossDeriv crossUnit f (0, u)) 0 := by
  have h1 : HasDerivAt (acrossLine u) (crossUnit, 0) 0 := by
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const crossUnit).prodMk (hasDerivAt_const (0 : ℝ) u)
    rw [one_smul] at h2
    exact h2
  have h3 : HasFDerivAt f (fderiv ℝ f (0, u)) (acrossLine u 0) := by
    rw [acrossLine_zero]
    exact hf.hasFDerivAt
  exact h3.comp_hasDerivAt (0 : ℝ) h1

/-- Derivatives at the origin of two functions that are reflections of each other. -/
theorem deriv_reflected {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}
    {f' g' : F} (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), g t = f (-t)) : g' = -f' := by
  have h1 : HasDerivAt f f' (-(0 : ℝ)) := by rwa [neg_zero]
  have h2 := h1.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  rw [neg_one_smul] at h2
  exact hg.unique (h2.congr_of_eventuallyEq h)

variable {a b c d T ρ ε : ℝ} {χ : Plane × ℝ → Dir}

namespace EndMap

/-- The chart on the line across the hyperplane near a closed direction. -/
theorem line_near (h : EndMap a b c d T ρ χ ε) {u : ℝ}
    (hu : χ (0, u) ∈ Metric.ball ![a, 0, 0] ρ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), endCross a b c d (χ (acrossLine u t)) = ![t, 0, u] ∧
      χ (acrossLine u (-t)) = poleReflection (-1) (χ (acrossLine u t)) := by
  have h1 : Continuous fun t => χ (acrossLine u t) :=
    h.smooth.continuous.comp (by unfold acrossLine; fun_prop)
  have h2 := h1.tendsto 0
  beta_reduce at h2
  rw [acrossLine_zero] at h2
  filter_upwards [h2.eventually (Metric.isOpen_ball.mem_nhds hu)] with t ht
  have h3 := Metric.ball_subset_closedBall ht
  have h4 := (h.right _ h3).trans (acrossLine_triple u t)
  refine ⟨h4, h.left _ (poleReflection_mem h3) _ ?_⟩
  rw [endCross_reflection, h4, acrossLine_triple]
  simp

/-- The closed directions near the centre lie in the open ball. -/
theorem closed_mem (h : EndMap a b c d T ρ χ ε) :
    ∀ᶠ u in 𝓝 (0 : ℝ), |u| < ε ∧ χ (0, u) ∈ Metric.ball ![a, 0, 0] ρ := by
  have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < ε := by
    refine continuous_abs.continuousAt.eventually_lt continuousAt_const ?_
    simpa using h.range_pos
  have h2 : Continuous fun u : ℝ => χ (0, u) := h.smooth.continuous.comp (by fun_prop)
  have h3 := h2.tendsto 0
  beta_reduce at h3
  rw [h.closed 0 (by simpa using h.range_pos), mirrorClosed_zero] at h3
  exact h1.and (h3.eventually (Metric.ball_mem_nhds _ h.ball_pos))

/-- **The slope of the chart.** -/
theorem slope_chart (h : EndMap a b c d T ρ χ ε) (hc : MirrorConstants a b c d) (hT1 : T < 1)
    {u : ℝ} (hu : χ (0, u) ∈ Metric.ball ![a, 0, 0] ρ) :
    crossDeriv crossUnit χ (0, u) =
      (-(closedRadius a c d u / (2 * b * Real.sqrt (1 - u ^ 2)))) • ![0, 1, 1] := by
  have hε := h.axis_near u (Metric.ball_subset_closedBall hu)
  have hd := hasDerivAt_across (h.smooth.differentiable (by simp) (0, u))
  have hi (i : Fin 3) := hasDerivAt_pi.mp hd i
  generalize crossDeriv crossUnit χ (0, u) = δ at hi ⊢
  have hn := h.line_near hu
  have e0 : δ 0 = 0 := by
    have h1 := deriv_reflected (hi 0) (hi 0) (by
      filter_upwards [hn] with t ht
      rw [ht.2]
      rfl)
    linarith
  have e1 : δ 2 = δ 1 := by
    have h1 := deriv_reflected (hi 1) (hi 2).neg (by
      filter_upwards [hn] with t ht
      rw [ht.2]
      change -χ (acrossLine u t) 2 = -1 * χ (acrossLine u t) 2
      ring)
    linarith
  have hg := h.good (0, u)
  have hr := hg.1.rad hT1
  have hR : DifferentiableAt ℝ (fun x => crossRatio a b c d (χ x)) (0, u) :=
    ((contDiffAt_crossRatio a b c d hr.1 hr.2).comp _ h.smooth.contDiffAt).differentiableAt
      (by simp)
  have h2 := ((hi 1).add (hi 2)).mul (hasDerivAt_across hR)
  have h3 : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have h4 := h3.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [hn] with t ht
    have h5 := (h.good (acrossLine u t)).1.rad hT1
    have h6 := (endCross_across a b c d h5.1 h5.2).symm.trans (congrFun ht.1 0)
    refine Eq.trans h6.symm ?_
    change (χ (acrossLine u t) 1 - -1 * χ (acrossLine u t) 2) * _ =
      (χ (acrossLine u t) 1 + χ (acrossLine u t) 2) * _
    ring))
  have h5 : χ (acrossLine u 0) = mirrorClosed a b c d u := by rw [acrossLine_zero, h.closed u hε]
  have h6 : mirrorClosed a b c d u 1 + mirrorClosed a b c d u 2 = 0 := by
    change -(b * u) / d + b * u / d = 0
    ring
  simp only [Pi.add_apply, h5, h.ratio u hε, h6, zero_mul, add_zero, e1] at h4
  have p1 := h.radius u hε
  have p2 := Real.sqrt_pos.mpr (h.unit u hε)
  have p3 := hc.b_pos
  have e2 : δ 1 = -(closedRadius a c d u / (2 * b * Real.sqrt (1 - u ^ 2))) := by
    rw [← neg_div, eq_div_iff (by positivity)]
    field_simp at h4
    linarith
  funext i
  fin_cases i
  · change δ 0 = _ * 0
    rw [e0, mul_zero]
  · change δ 1 = _ * 1
    rw [e2, mul_one]
  · change δ 2 = _ * 1
    rw [e1, e2, mul_one]

/-- The longitudinal cosines are smooth in the chart. -/
theorem contDiff_cosines (h : EndMap a b c d T ρ χ ε) (hT1 : T < 1) :
    ContDiff ℝ ∞ (fun x => mirrorQ a d 1 (χ x)) ∧ ContDiff ℝ ∞ (fun x => mirrorQ a d 2 (χ x)) := by
  constructor
  · exact contDiff_iff_contDiffAt.mpr fun x =>
      (contDiffAt_mirrorQ a d 1 ((h.good x).1.rad hT1).1).comp x h.smooth.contDiffAt
  · exact contDiff_iff_contDiffAt.mpr fun x =>
      (contDiffAt_mirrorQ a d 2 ((h.good x).1.rad hT1).2).comp x h.smooth.contDiffAt

/-- **The slopes of the longitudinal cosines.** -/
theorem slope_cosines (h : EndMap a b c d T ρ χ ε) (hc : MirrorConstants a b c d) (hT1 : T < 1)
    {u : ℝ} (hu : χ (0, u) ∈ Metric.ball ![a, 0, 0] ρ) :
    crossDeriv crossUnit (fun x => mirrorQ a d 1 (χ x)) (0, u) =
        -(u / (2 * Real.sqrt (1 - u ^ 2))) ∧
      crossDeriv crossUnit (fun x => mirrorQ a d 2 (χ x)) (0, u) =
        u / (2 * Real.sqrt (1 - u ^ 2)) := by
  have hε := h.axis_near u (Metric.ball_subset_closedBall hu)
  obtain ⟨hQ1, hQ2⟩ := h.contDiff_cosines hT1
  have d1 := hasDerivAt_across (hQ1.differentiable (by simp) (0, u))
  have d2 := hasDerivAt_across (hQ2.differentiable (by simp) (0, u))
  have h1 : crossDeriv crossUnit (fun x => mirrorQ a d 1 (χ x)) (0, u) =
      -(u / (2 * Real.sqrt (1 - u ^ 2))) := by
    have hd := hasDerivAt_across (h.smooth.differentiable (by simp) (0, u))
    rw [h.slope_chart hc hT1 hu] at hd
    have hi (i : Fin 3) := hasDerivAt_pi.mp hd i
    have h5 : χ (acrossLine u 0) = mirrorClosed a b c d u := by
      rw [acrossLine_zero, h.closed u hε]
    have hr := (h.good (acrossLine u 0)).1.rad hT1
    have h2 := ((((hi 0).pow 2).const_sub 1).sub ((hi 1).pow 2)).sqrt hr.1.ne'
    have h3 := ((hi 0).const_mul a).add (h2.const_mul d)
    refine (d1.unique h3).trans ?_
    have h6 : Real.sqrt (1 - mirrorClosed a b c d u 0 ^ 2 - mirrorClosed a b c d u 1 ^ 2) =
        closedRadius a c d u := (h.cosines u hε).1
    have h7 : mirrorClosed a b c d u 1 = -(b * u) / d := rfl
    simp only [Pi.sub_apply, Pi.pow_apply, h5, h6]
    rw [h7]
    have p1 := (h.radius u hε).ne'
    have p2 := (Real.sqrt_pos.mpr (h.unit u hε)).ne'
    have p3 := hc.b_pos.ne'
    have p4 := hc.d_pos.ne'
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero]
    push_cast
    field_simp
    ring
  refine ⟨h1, ?_⟩
  rw [deriv_reflected d1 d2 (by
    filter_upwards [h.line_near hu] with t ht
    rw [ht.2, (mirrorQ_reflection a d _).1]), h1, neg_neg]

/-- **The slope of the numerator** is the first amplitude of the value at the end. -/
theorem slope_numer (h : EndMap a b c d T ρ χ ε) (hc : MirrorConstants a b c d) (hT1 : T < 1)
    {n : Dir → ℂ} (hn : ContDiff ℝ ∞ n) {u : ℝ} (hu : χ (0, u) ∈ Metric.ball ![a, 0, 0] ρ) :
    crossDeriv crossUnit (fun x => (endWeight a b c d (χ x) : ℂ) * n (χ x)) (0, u) =
      endFirst a b c d n u := by
  have hε := h.axis_near u (Metric.ball_subset_closedBall hu)
  have hW := h.contDiff_weight hT1
  have d1 := hasDerivAt_across (hW.differentiable (by simp) (0, u))
  have h1 : crossDeriv crossUnit (fun x => endWeight a b c d (χ x)) (0, u) = 0 := by
    have h2 := deriv_reflected d1 d1 (by
      filter_upwards [h.line_near hu] with t ht
      rw [ht.2, endWeight, endWeight, mirrorJac_reflection, crossRatio_reflection])
    linarith
  rw [h1] at d1
  have d2 := hasDerivAt_across (h.smooth.differentiable (by simp) (0, u))
  rw [h.slope_chart hc hT1 hu] at d2
  have h5 : χ (acrossLine u 0) = mirrorClosed a b c d u := by
    rw [acrossLine_zero, h.closed u hε]
  have d3 := ((hn.differentiable (by simp) (χ (acrossLine u 0))).hasFDerivAt).comp_hasDerivAt
    (0 : ℝ) d2
  have hP : ContDiff ℝ ∞ fun x => (endWeight a b c d (χ x) : ℂ) * n (χ x) :=
    (Complex.ofRealCLM.contDiff.comp hW).mul (hn.comp h.smooth)
  have d4 := hasDerivAt_across (hP.differentiable (by simp) (0, u))
  refine (d4.unique (d1.ofReal_comp.mul d3)).trans ?_
  have p1 : (closedRadius a c d u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.radius u hε).ne'
  have p2 : (Real.sqrt (1 - u ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (h.unit u hε)).ne'
  have p3 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.b_pos.ne'
  have p4 : (1 - (u : ℂ) ^ 2) ≠ 0 := by
    have h6 := Complex.ofReal_ne_zero.mpr (h.unit u hε).ne'
    push_cast at h6
    exact h6
  rw [Complex.ofReal_zero, zero_mul, zero_add, map_smul, Complex.real_smul]
  rw [h5, endWeight, h.ratio u hε, h.jacobian u hε, endFirst]
  push_cast
  field_simp
  ring

end EndMap

end HearingTetrahedra.Wave.PoleEnd
