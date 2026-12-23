import HearingTetrahedra.Wave.RowEvaluation.FluxNear
import HearingTetrahedra.Wave.RowEvaluation.PoleMatching

/-!
# The phase at a section and the reflections of the marks

The phase at a section contains the smooth norm of the relative frequency, which does not change
under linear isometries. This gives the slope of the phase across the hyperplane of the pole
along the closed directions, and the reflections of the variables of the marks under which odd
functions have the integral zero.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

section Radial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A smooth function of the norm that is one on the ball of radius `r` and zero outside the ball
of radius `R`. -/
def radialCutoff (r R : ℝ) (v : V) : ℝ :=
  Real.smoothTransition ((R ^ 2 - ‖v‖ ^ 2) / (R ^ 2 - r ^ 2))

/-- The cutoff is smooth. -/
theorem contDiff_radialCutoff (r R : ℝ) : ContDiff ℝ ∞ (radialCutoff r R : V → ℝ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

omit [InnerProductSpace ℝ V] in
/-- The cutoff is one on the inner ball. -/
theorem radialCutoff_one {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) {v : V} (hv : ‖v‖ ≤ r) :
    radialCutoff r R v = 1 := by
  have h1 : 0 < R ^ 2 - r ^ 2 := by nlinarith
  refine Real.smoothTransition.one_of_one_le ((one_le_div h1).mpr ?_)
  nlinarith [norm_nonneg v]

omit [InnerProductSpace ℝ V] in
/-- The cutoff is zero outside the outer ball. -/
theorem radialCutoff_zero {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) {v : V} (hv : R ≤ ‖v‖) :
    radialCutoff r R v = 0 := by
  have h1 : 0 < R ^ 2 - r ^ 2 := by nlinarith
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ h1.le)
  nlinarith [norm_nonneg v]

omit [InnerProductSpace ℝ V] in
/-- The support of the cutoff. -/
theorem tsupport_radialCutoff {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    tsupport (radialCutoff r R : V → ℝ) ⊆ Metric.closedBall 0 R := by
  refine closure_minimal (fun v hv => ?_) Metric.isClosed_closedBall
  by_contra h
  rw [mem_closedBall_zero_iff, not_le] at h
  exact hv (radialCutoff_zero hr hR h.le)

omit [InnerProductSpace ℝ V] in
/-- The cutoff takes values between zero and one. -/
theorem norm_one_sub_radialCutoff (r R : ℝ) (v : V) : ‖1 - (radialCutoff r R v : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 := Real.smoothTransition.nonneg ((R ^ 2 - ‖v‖ ^ 2) / (R ^ 2 - r ^ 2))
  have h2 := Real.smoothTransition.le_one ((R ^ 2 - ‖v‖ ^ 2) / (R ^ 2 - r ^ 2))
  constructor <;> simp only [radialCutoff] <;> linarith

/-- The cutoff is invariant under linear isometries. -/
theorem radialCutoff_map (r R : ℝ) (S : V ≃ₗᵢ[ℝ] V) (v : V) :
    radialCutoff r R (S v) = radialCutoff r R v := by
  rw [radialCutoff, radialCutoff, S.norm_map]

/-- A smooth function of the norm that equals the norm outside the ball of radius `1 / 2`. -/
def radialNorm (v : V) : ℝ := (1 - radialCutoff (1 / 4) (1 / 2) v) * ‖v‖

/-- The function is smooth. -/
theorem contDiff_radialNorm : ContDiff ℝ ∞ (radialNorm : V → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : V) (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
    rw [radialNorm, radialCutoff_one (by norm_num) (by norm_num) (mem_closedBall_zero_iff.mp hw),
      sub_self, zero_mul]
  · exact (contDiffAt_const.sub (contDiff_radialCutoff _ _).contDiffAt).mul (contDiffAt_norm ℝ hv)

omit [InnerProductSpace ℝ V] in
/-- The function equals the norm away from the origin. -/
theorem radialNorm_eq {v : V} (hv : 1 / 2 < ‖v‖) : radialNorm v = ‖v‖ := by
  rw [radialNorm, radialCutoff_zero (by norm_num) (by norm_num) hv.le, sub_zero, one_mul]

/-- The function is invariant under linear isometries. -/
theorem radialNorm_map (S : V ≃ₗᵢ[ℝ] V) (v : V) : radialNorm (S v) = radialNorm v := by
  rw [radialNorm, radialNorm, radialCutoff_map, S.norm_map]

end Radial

section Phase

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The phase at a section with the short time as a parameter. -/
def timedPhase (Ψ ζ : W × ℝ → ℝ) (ν : W × ℝ → V) (z : W × (FluxParam V × ℝ)) : ℝ :=
  fluxPhase radialNorm Ψ ζ ν z.2.2 (z.1, z.2.1)

/-- The phase with the short time is smooth. -/
theorem contDiff_timedPhase {Ψ ζ : W × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ)
    {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν) : ContDiff ℝ ∞ (timedPhase Ψ ζ ν) :=
  contDiff_fluxPhase contDiff_radialNorm hΨ hζ hν

/-- The slope of the phase at the time zero. -/
theorem fderiv_timedPhase_zero {Ψ ζ : W × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ)
    {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν) (w : W) (u : ℝ) (t : ℝ × (V × V)) (e : W) (h : ℝ) :
    fderiv ℝ (timedPhase Ψ ζ ν) (w, ((u, t), 0)) (e, ((h, 0), 0)) =
      t.1 * fderiv ℝ ζ (w, u) (e, h) + fderiv ℝ Ψ (w, u) (e, h) := by
  let j : W × ℝ →L[ℝ] W × (FluxParam V × ℝ) :=
    (ContinuousLinearMap.fst ℝ W ℝ).prod (((ContinuousLinearMap.snd ℝ W ℝ).prod 0).prod 0)
  let c : W × (FluxParam V × ℝ) := (0, ((0, t), 0))
  have h1 : (fun y : W × ℝ => timedPhase Ψ ζ ν (j y + c)) =
      fun y => t.1 * ζ y + Ψ y + ⟪t.2.1, t.2.2⟫ := by
    funext y
    simp [timedPhase, fluxPhase, j, c]
  have h2 : j (w, u) + c = (w, ((u, t), 0)) := by simp [j, c]
  have h3 : HasFDerivAt (fun y : W × ℝ => j y + c) j (w, u) := j.hasFDerivAt.add_const c
  have h4 : HasFDerivAt (timedPhase Ψ ζ ν) (fderiv ℝ (timedPhase Ψ ζ ν) (j (w, u) + c))
      (j (w, u) + c) := ((contDiff_timedPhase hΨ hζ hν).differentiable (by simp) _).hasFDerivAt
  have h5 := h4.comp (w, u) h3
  have h6 : HasFDerivAt (fun y => t.1 * ζ y + Ψ y + ⟪t.2.1, t.2.2⟫)
      (t.1 • fderiv ℝ ζ (w, u) + fderiv ℝ Ψ (w, u)) (w, u) :=
    ((((hζ.differentiable (by simp) (w, u)).hasFDerivAt).const_mul t.1).add
      (hΨ.differentiable (by simp) (w, u)).hasFDerivAt).add_const _
  have h7 := (h5.congr_of_eventuallyEq (Eventually.of_forall fun y =>
    (congrFun h1 y).symm)).unique h6
  have h8 := congrArg (fun T => T (e, h)) h7
  rw [h2] at h8
  simpa [j] using h8

/-- The slope of the phase across the hyperplane of the pole. -/
theorem crossDeriv_timedPhase {Ψ ζ : W × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ)
    {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν) (e : W) (q : FluxParam V) (s : ℝ) :
    crossDeriv e (timedPhase Ψ ζ ν) (0, (q, s)) =
      q.2.1 * crossDeriv e ζ (0, q.1) + crossDeriv e Ψ (0, q.1) -
        s * fderiv ℝ radialNorm (ν (0, q.1) - q.2.2.2) (crossDeriv e ν (0, q.1)) := by
  have h1 := (((contDiff_timedPhase hΨ hζ hν).differentiable (by simp)
    (0, (q, s))).hasFDerivAt).comp 0 (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : W) (q, s))
  have h2 := h1.unique (hasFDerivAt_fluxPhase contDiff_radialNorm hΨ hζ hν s 0 q)
  have h3 := congrArg (fun T => T e) h2
  simpa [crossDeriv, sub_eq_add_neg] using h3

/-- The slope of the smooth norm is invariant under linear isometries. -/
theorem fderiv_radialNorm_map (S : V ≃ₗᵢ[ℝ] V) (y x : V) :
    fderiv ℝ radialNorm (S y) (S x) = fderiv ℝ radialNorm y x := by
  let I : V →L[ℝ] V := S.toContinuousLinearEquiv
  have hd (y : V) : HasFDerivAt radialNorm (fderiv ℝ radialNorm y) y :=
    (contDiff_radialNorm.differentiable (by simp) y).hasFDerivAt
  have h1 : HasFDerivAt (fun y => radialNorm (S y)) ((fderiv ℝ radialNorm (S y)).comp I) y :=
    (hd (S y)).comp y I.hasFDerivAt
  have h2 := h1.unique ((hd y).congr_of_eventuallyEq (Eventually.of_forall (radialNorm_map S)))
  exact congrArg (fun T => T x) h2

/-- The isometry `S` in the variables of the marks, together with the factor `σ` in the circle
coordinate. -/
def markReflection (σ : ℝ) (S : V ≃ₗᵢ[ℝ] V) (q : FluxParam V) : FluxParam V :=
  (σ * q.1, (q.2.1, (S q.2.2.1, S q.2.2.2)))

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The reflection preserves the volume. -/
theorem measurePreserving_markReflection {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (S : V ≃ₗᵢ[ℝ] V) :
    MeasurePreserving (markReflection σ S) := by
  have h1 : MeasurePreserving (fun u : ℝ => σ * u) := by
    rcases hσ with rfl | rfl
    · have h2 : (fun u : ℝ => 1 * u) = id := funext one_mul
      exact h2 ▸ MeasurePreserving.id (volume : Measure ℝ)
    · simpa only [neg_mul, one_mul] using Measure.measurePreserving_neg (volume : Measure ℝ)
  exact h1.prod ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (S.measurePreserving.prod S.measurePreserving))

/-- An odd function has the integral zero. -/
theorem integral_eq_zero_of_odd {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (S : V ≃ₗᵢ[ℝ] V)
    {F : FluxParam V → ℂ} (hF : Continuous F)
    (h : ∀ q, F (markReflection σ S q) = -F q) : ∫ q, F q = 0 := by
  have hm := measurePreserving_markReflection hσ S
  have h1 : ∫ q, F (markReflection σ S q) = ∫ q, F q := by
    have h2 := integral_map (μ := volume) hm.measurable.aemeasurable (f := F)
      hF.aestronglyMeasurable
    rw [hm.map_eq] at h2
    exact h2.symm
  simp only [h, integral_neg] at h1
  exact self_eq_neg.mp h1.symm

end Phase

/-- A closed set that does not meet a compact set at the time zero does not meet it at small
times. -/
theorem exists_time_free {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsCompact A)
    {B : Set (X × ℝ)} (hB : IsClosed B) (h : ∀ x ∈ A, (x, (0 : ℝ)) ∉ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ A, ∀ s : ℝ, |s| ≤ η → (x, s) ∉ B := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ A, (x, s) ∉ B := by
    refine hA.eventually_forall_of_forall_eventually fun x hx => ?_
    have h2 : Continuous fun z : ℝ × X => (z.2, z.1) := by fun_prop
    have h3 : ((0 : ℝ), x) ∈ (fun z : ℝ × X => (z.2, z.1)) ⁻¹' Bᶜ := h x hx
    filter_upwards [(hB.isOpen_compl.preimage h2).mem_nhds h3] with z hz using hz
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨η / 2, by positivity, fun x hx s hs => hball ?_ x hx⟩
  rw [dist_zero_right, Real.norm_eq_abs]
  linarith

end HearingTetrahedra.Wave.RowEvaluation
