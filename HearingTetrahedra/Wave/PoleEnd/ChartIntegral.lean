import HearingTetrahedra.Wave.PoleMoment.PlaneChart

/-!
# Integrals in a chart without a condition on the integrand

The integrand of a principal value is a difference quotient, and it need not be continuous. The
change of variables holds for every function supported in the ball of the chart.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.PoleMoment

namespace HearingTetrahedra.Wave.PoleEnd

/-- **Change of variables.** The function `f` vanishes outside `B`, the function `h` outside the
image of `B`, and their values differ by the modulus of the Jacobian. -/
theorem integral_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Φ : E → E} {Φ' : E → E →L[ℝ] E} {B : Set E} (hB : MeasurableSet B)
    (hd : ∀ p ∈ B, HasFDerivAt Φ (Φ' p) p) (hinj : InjOn Φ B) {f h : E → ℂ}
    (hf : ∀ p ∉ B, f p = 0) (hh : ∀ y, h y ≠ 0 → y ∈ Φ '' B)
    (hv : ∀ p ∈ B, f p = ((|(Φ' p).det| : ℝ) : ℂ) * h (Φ p)) : ∫ p, f p ∂μ = ∫ y, h y ∂μ := by
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul μ hB
    (fun p hp => (hd p hp).hasFDerivWithinAt) hinj h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ '' B) (f := h) fun y hy => by
      by_contra h3
      exact hy (hh y h3), h1,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (f := f) hf]
  refine setIntegral_congr_fun hB fun p hp => ?_
  rw [hv p hp, Complex.real_smul]

/-- The integral in the plane-and-line coordinates. -/
theorem integral_triple (f : MirrorTriple → ℂ) :
    ∫ z, f z = ∫ x : Plane × ℝ, f (planeTriple x) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have h3 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  let E : Plane × ℝ ≃ᵐ MirrorTriple := (MeasurableEquiv.prodComm.trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm)).trans e
  have hE : (E : Plane × ℝ → MirrorTriple) = planeTriple := by
    funext x i
    fin_cases i <;> rfl
  have hm : MeasurePreserving (E : Plane × ℝ → MirrorTriple)
      ((volume : Measure Plane).prod (volume : Measure ℝ)) volume :=
    he.comp (((MeasurePreserving.id (volume : Measure ℝ)).prod h3).comp
      Measure.measurePreserving_swap)
  have h1 := hm.integral_comp E.measurableEmbedding f
  rw [hE] at h1
  exact h1.symm

/-- **A chart with plane-and-line coordinates.** The modulus of the Jacobian of `F` is the
positive function `D`. The chart inverts `F` on a ball, which it reaches only from a compact set,
and has the density `1 / D` for every function supported in the ball. -/
theorem exists_full_chart {F : MirrorTriple → MirrorTriple} {G : MirrorTriple → Prop}
    {D : MirrorTriple → ℝ} {v₀ : MirrorTriple} (hF0 : F v₀ = 0) (hev : ∀ᶠ v in 𝓝 v₀, G v)
    (hsm : ∀ v, G v → ContDiffAt ℝ ∞ F v)
    (hD : ∀ v, G v → 0 < D v ∧ |(fderiv ℝ F v).det| = D v) :
    ∃ χ : Plane × ℝ → MirrorTriple, ∃ ρ : ℝ, 0 < ρ ∧ ContDiff ℝ ∞ χ ∧ (∀ x, G (χ x)) ∧
      (∀ v ∈ Metric.closedBall v₀ ρ, G v ∧ ∀ x, F v = planeTriple x → χ x = v) ∧
      (∀ x, χ x ∈ Metric.closedBall v₀ ρ → F (χ x) = planeTriple x) ∧
      (∃ C : Set (Plane × ℝ), IsCompact C ∧ ∀ x, χ x ∈ Metric.closedBall v₀ ρ → x ∈ C) ∧
      InjOn F (Metric.closedBall v₀ ρ) ∧
      ∀ f : MirrorTriple → ℂ, (∀ v ∉ Metric.closedBall v₀ ρ, f v = 0) →
        ∫ v, f v = ∫ x, (((D (χ x))⁻¹ : ℝ) : ℂ) * f (χ x) := by
  obtain ⟨inv, ρ, hρ, hinv, hgood, hleft, hright, hinj⟩ := exists_smooth_inverse hF0 hev hsm
    fun v hv h => by
      have h1 := hD v hv
      rw [h, abs_zero] at h1
      exact h1.1.ne h1.2
  let U : Set MirrorTriple := Metric.closedBall v₀ ρ
  have hFc : ContinuousOn F U := fun v hv =>
    (hsm v (hleft v hv).2).continuousAt.continuousWithinAt
  let back : MirrorTriple → Plane × ℝ := fun z => (!₂[z 0, z 1], z 2)
  have hback : Continuous back := by
    refine Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
      (continuous_apply 2)
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
  have hbackT : ∀ x, back (planeTriple x) = x := by
    intro x
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> rfl
  have hFU : IsCompact (F '' U) := (isCompact_closedBall _ _).image_of_continuousOn hFc
  refine ⟨fun x => inv (planeTriple x), ρ, hρ, hinv.comp contDiff_planeTriple, fun x => hgood _,
    fun v hv => ⟨(hleft v hv).2, fun x hx => ?_⟩, fun x hx => hright _ hx,
    ⟨back '' (F '' U), hFU.image hback, fun x hx =>
      ⟨planeTriple x, ⟨_, hx, hright _ hx⟩, hbackT x⟩⟩, hinj, fun f hfs => ?_⟩
  · beta_reduce
    rw [← hx]
    exact (hleft v hv).1
  refine Eq.trans ?_ (integral_triple fun z => (((D (inv z))⁻¹ : ℝ) : ℂ) * f (inv z))
  refine integral_change volume (Φ' := fun v => fderiv ℝ F v) (B := U) measurableSet_closedBall
    (fun v hv => ((hsm v (hleft v hv).2).differentiableAt (by simp)).hasFDerivAt) hinj hfs
    (fun z hz => ?_) fun v hv => ?_
  · have h1 : inv z ∈ U := by
      by_contra h
      exact right_ne_zero_of_mul hz (hfs _ h)
    exact ⟨inv z, h1, hright z h1⟩
  · have h3 := hD v (hleft v hv).2
    rw [(hleft v hv).1, h3.2, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h3.1.ne',
      Complex.ofReal_one, one_mul]

end HearingTetrahedra.Wave.PoleEnd
