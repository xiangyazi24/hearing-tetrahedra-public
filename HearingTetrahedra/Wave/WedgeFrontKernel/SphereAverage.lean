import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import HearingTetrahedra.Wave.WedgeFrontKernel.ContourRotation

/-!
# Plane waves over the sphere of directions

The integral over the unit sphere of a function of one component of the direction does not
depend on the axis. With the second derivative of a time test this writes the free kernel as a
superposition of plane waves in spherical coordinates.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- Two interval integrals of a continuous function can be interchanged. -/
theorem interval_swap {F : ℝ → ℝ → ℂ} (hF : Continuous (uncurry F)) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  have h : Integrable (uncurry F)
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc c d))) := by
    have h1 : IntegrableOn (uncurry F) (uIcc a b ×ˢ uIcc c d) :=
      hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
    have h2 := h1.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_smul]
  rw [integral_integral_swap h, smul_comm]

/-- The integral over the sphere of a function of the component along an axis of latitude
`φ`, with the length `R` as factor. -/
def sphereMean (f : ℝ → ℂ) (R φ : ℝ) : ℂ :=
  ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), ∫ α in (-Real.pi)..Real.pi, (Real.cos θ : ℂ) *
    f (R * (Real.cos φ * (Real.cos θ * Real.cos α) + Real.sin φ * Real.sin θ))

/-- The component of the direction along the axis. -/
def axisComponent (R φ θ α : ℝ) : ℝ :=
  R * (Real.cos φ * (Real.cos θ * Real.cos α) + Real.sin φ * Real.sin θ)

/-- The derivative of the integrand in the latitude of the axis. -/
def axisDerivative (g : ℝ → ℂ) (R φ θ α : ℝ) : ℂ :=
  (Real.cos θ : ℂ) * (g (axisComponent R φ θ α) *
    ((R * (-Real.sin φ * (Real.cos θ * Real.cos α) + Real.cos φ * Real.sin θ) : ℝ) : ℂ))

/-- The derivative of the first component of the rotation field. -/
def latitudeDerivative (f g : ℝ → ℂ) (R φ θ α : ℝ) : ℂ :=
  ((-Real.sin θ * Real.cos α : ℝ) : ℂ) * f (axisComponent R φ θ α) +
    ((Real.cos θ * Real.cos α : ℝ) : ℂ) * (g (axisComponent R φ θ α) *
      ((R * (Real.cos φ * (-Real.sin θ * Real.cos α) + Real.sin φ * Real.cos θ) : ℝ) : ℂ))

/-- The derivative of the second component of the rotation field. -/
def longitudeDerivative (f g : ℝ → ℂ) (R φ θ α : ℝ) : ℂ :=
  ((Real.sin θ * Real.cos α : ℝ) : ℂ) * f (axisComponent R φ θ α) +
    ((Real.sin θ * Real.sin α : ℝ) : ℂ) * (g (axisComponent R φ θ α) *
      ((R * (Real.cos φ * (Real.cos θ * -Real.sin α)) : ℝ) : ℂ))

/-- The derivative in the axis is a divergence. -/
theorem axisDerivative_eq (f g : ℝ → ℂ) (R φ θ α : ℝ) :
    axisDerivative g R φ θ α =
      -(latitudeDerivative f g R φ θ α + longitudeDerivative f g R φ θ α) := by
  have h : ((Real.sin α : ℝ) : ℂ) ^ 2 + ((Real.cos α : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq α
  unfold axisDerivative latitudeDerivative longitudeDerivative
  generalize f (axisComponent R φ θ α) = a
  generalize g (axisComponent R φ θ α) = b
  push_cast
  simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos]
  linear_combination -(b * R * (Real.cos φ : ℂ) * (Real.cos θ : ℂ) * (Real.sin θ : ℂ)) * h

variable {f g : ℝ → ℂ}

/-- The component of the direction is continuous in all angles. -/
theorem continuous_axisComponent {X : Type*} [TopologicalSpace X] {φ θ α : X → ℝ}
    (hφ : Continuous φ) (hθ : Continuous θ) (hα : Continuous α) (R : ℝ) :
    Continuous fun x => axisComponent R (φ x) (θ x) (α x) := by
  unfold axisComponent
  fun_prop

/-- The derivative in the axis is continuous in all angles. -/
theorem continuous_axisDerivative (hg : Continuous g) (R : ℝ) {X : Type*} [TopologicalSpace X]
    {φ θ α : X → ℝ} (hφ : Continuous φ) (hθ : Continuous θ) (hα : Continuous α) :
    Continuous fun x => axisDerivative g R (φ x) (θ x) (α x) := by
  have h1 : Continuous fun x => g (axisComponent R (φ x) (θ x) (α x)) :=
    hg.comp (continuous_axisComponent hφ hθ hα R)
  unfold axisDerivative
  exact Continuous.mul (by fun_prop) (h1.mul (by fun_prop))

/-- The derivative of the first component is continuous in all angles. -/
theorem continuous_latitudeDerivative (hf : Continuous f) (hg : Continuous g) (R : ℝ)
    {X : Type*} [TopologicalSpace X] {φ θ α : X → ℝ} (hφ : Continuous φ) (hθ : Continuous θ)
    (hα : Continuous α) : Continuous fun x => latitudeDerivative f g R (φ x) (θ x) (α x) := by
  have h1 : Continuous fun x => g (axisComponent R (φ x) (θ x) (α x)) :=
    hg.comp (continuous_axisComponent hφ hθ hα R)
  have h2 : Continuous fun x => f (axisComponent R (φ x) (θ x) (α x)) :=
    hf.comp (continuous_axisComponent hφ hθ hα R)
  unfold latitudeDerivative
  exact (Continuous.mul (by fun_prop) h2).add
    (Continuous.mul (by fun_prop) (h1.mul (by fun_prop)))

/-- The derivative of the second component is continuous in all angles. -/
theorem continuous_longitudeDerivative (hf : Continuous f) (hg : Continuous g) (R : ℝ)
    {X : Type*} [TopologicalSpace X] {φ θ α : X → ℝ} (hφ : Continuous φ) (hθ : Continuous θ)
    (hα : Continuous α) : Continuous fun x => longitudeDerivative f g R (φ x) (θ x) (α x) := by
  have h1 : Continuous fun x => g (axisComponent R (φ x) (θ x) (α x)) :=
    hg.comp (continuous_axisComponent hφ hθ hα R)
  have h2 : Continuous fun x => f (axisComponent R (φ x) (θ x) (α x)) :=
    hf.comp (continuous_axisComponent hφ hθ hα R)
  unfold longitudeDerivative
  exact (Continuous.mul (by fun_prop) h2).add
    (Continuous.mul (by fun_prop) (h1.mul (by fun_prop)))

/-- The chain rule for a function of the component of the direction. -/
theorem hasDerivAt_component (hf : ∀ t, HasDerivAt f (g t) t) {u c : ℝ → ℝ} {u' c' t : ℝ}
    (hu : HasDerivAt u u' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun t => ((c t : ℝ) : ℂ) * f (u t))
      ((c' : ℂ) * f (u t) + (c t : ℂ) * (g (u t) * (u' : ℂ))) t := by
  have h4 : HasDerivAt (fun t => f (u t)) (u' • g (u t)) t := HasDerivAt.scomp t (hf (u t)) hu
  refine (hc.ofReal_comp.mul h4).congr_deriv ?_
  rw [Complex.real_smul]
  ring

/-- The first component of the rotation field has no flux. -/
theorem integral_latitudeDerivative (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) (R φ α : ℝ) :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), latitudeDerivative f g R φ θ α = 0 := by
  have h1 (θ : ℝ) : HasDerivAt (fun θ => ((Real.cos θ * Real.cos α : ℝ) : ℂ) *
      f (axisComponent R φ θ α)) (latitudeDerivative f g R φ θ α) θ := by
    have h2 : HasDerivAt (fun θ => Real.cos θ * Real.cos α) (-Real.sin θ * Real.cos α) θ :=
      (Real.hasDerivAt_cos θ).mul_const _
    have h3 : HasDerivAt (fun θ => axisComponent R φ θ α)
        (R * (Real.cos φ * (-Real.sin θ * Real.cos α) + Real.sin φ * Real.cos θ)) θ :=
      ((h2.const_mul _).add ((Real.hasDerivAt_sin θ).const_mul _)).const_mul _
    have h4 := hasDerivAt_component hd h3 h2
    simpa only [latitudeDerivative] using h4
  have h5 : Continuous fun θ => latitudeDerivative f g R φ θ α :=
    continuous_latitudeDerivative hf hg R continuous_const continuous_id' continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h1 θ)
    (h5.intervalIntegrable _ _), Real.cos_neg, Real.cos_pi_div_two]
  simp

/-- The second component of the rotation field has no flux. -/
theorem integral_longitudeDerivative (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) (R φ θ : ℝ) :
    ∫ α in (-Real.pi)..Real.pi, longitudeDerivative f g R φ θ α = 0 := by
  have h1 (α : ℝ) : HasDerivAt (fun α => ((Real.sin θ * Real.sin α : ℝ) : ℂ) *
      f (axisComponent R φ θ α)) (longitudeDerivative f g R φ θ α) α := by
    have h2 : HasDerivAt (fun α => Real.sin θ * Real.sin α) (Real.sin θ * Real.cos α) α :=
      (Real.hasDerivAt_sin α).const_mul _
    have h3 : HasDerivAt (fun α => axisComponent R φ θ α)
        (R * (Real.cos φ * (Real.cos θ * -Real.sin α))) α :=
      ((((Real.hasDerivAt_cos α).const_mul _).const_mul _).add_const _).const_mul _
    have h4 := hasDerivAt_component hd h3 h2
    simpa only [longitudeDerivative] using h4
  have h5 : Continuous fun α => longitudeDerivative f g R φ θ α :=
    continuous_longitudeDerivative hf hg R continuous_const continuous_const continuous_id'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => h1 α)
    (h5.intervalIntegrable _ _), Real.sin_neg, Real.sin_pi]
  simp

/-- The iterated integral of a continuous function of three variables is continuous in the
remaining one. -/
theorem continuous_inner {F : ℝ × ℝ × ℝ → ℂ} (hF : Continuous F) (φ a b : ℝ) :
    Continuous fun θ => ∫ α in a..b, F (φ, θ, α) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun θ α => F (φ, θ, α)) (hF.comp (continuous_const.prodMk continuous_id)) _ _

/-- The integral over the sphere of the derivative in the axis vanishes. -/
theorem integral_axisDerivative (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) (R φ : ℝ) :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), ∫ α in (-Real.pi)..Real.pi,
      axisDerivative g R φ θ α = 0 := by
  have c1 : Continuous fun z : ℝ × ℝ => latitudeDerivative f g R φ z.1 z.2 :=
    continuous_latitudeDerivative hf hg R continuous_const continuous_fst continuous_snd
  have e1 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), ∫ α in (-Real.pi)..Real.pi,
      latitudeDerivative f g R φ θ α = 0 := by
    rw [interval_swap (F := fun θ α => latitudeDerivative f g R φ θ α) c1]
    simp only [integral_latitudeDerivative hf hg hd, intervalIntegral.integral_zero]
  have i1 (θ : ℝ) : ∫ α in (-Real.pi)..Real.pi, axisDerivative g R φ θ α =
      -∫ α in (-Real.pi)..Real.pi, latitudeDerivative f g R φ θ α := by
    have h1 : Continuous fun α => latitudeDerivative f g R φ θ α :=
      continuous_latitudeDerivative hf hg R continuous_const continuous_const continuous_id'
    have h2 : Continuous fun α => longitudeDerivative f g R φ θ α :=
      continuous_longitudeDerivative hf hg R continuous_const continuous_const continuous_id'
    have h3 := intervalIntegral.integral_add (μ := volume)
      (h1.intervalIntegrable (-Real.pi) Real.pi) (h2.intervalIntegrable (-Real.pi) Real.pi)
    rw [integral_longitudeDerivative hf hg hd, add_zero] at h3
    rw [← h3, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun α _ => axisDerivative_eq f g R φ θ α
  simp only [i1]
  rw [intervalIntegral.integral_neg, e1, neg_zero]

/-- The change of the integrand with the axis. -/
theorem integral_axis (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t) t) (R φ₀ φ₁ θ α : ℝ) :
    ∫ φ in φ₀..φ₁, axisDerivative g R φ θ α = (Real.cos θ : ℂ) * f (axisComponent R φ₁ θ α) -
      (Real.cos θ : ℂ) * f (axisComponent R φ₀ θ α) := by
  have h1 (φ : ℝ) : HasDerivAt (fun φ => (Real.cos θ : ℂ) * f (axisComponent R φ θ α))
      (axisDerivative g R φ θ α) φ := by
    have h3 : HasDerivAt (fun φ => axisComponent R φ θ α)
        (R * (-Real.sin φ * (Real.cos θ * Real.cos α) + Real.cos φ * Real.sin θ)) φ :=
      (((Real.hasDerivAt_cos φ).mul_const _).add
        ((Real.hasDerivAt_sin φ).mul_const _)).const_mul _
    refine (hasDerivAt_component hd h3 (hasDerivAt_const φ (Real.cos θ))).congr_deriv ?_
    rw [axisDerivative, Complex.ofReal_zero, zero_mul, zero_add]
  have h5 : Continuous fun φ => axisDerivative g R φ θ α :=
    continuous_axisDerivative hg R continuous_id' continuous_const continuous_const
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => h1 φ)
    (h5.intervalIntegrable _ _)

/-- The mean over the sphere does not depend on the axis. -/
theorem sphereMean_eq (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t) t) (R φ₀ φ₁ : ℝ) :
    sphereMean f R φ₁ = sphereMean f R φ₀ := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hF : Continuous fun z : ℝ × ℝ × ℝ =>
      (Real.cos z.2.1 : ℂ) * f (axisComponent R z.1 z.2.1 z.2.2) :=
    Continuous.mul (by fun_prop) (hf.comp (continuous_axisComponent continuous_fst
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd) R))
  have s1 (θ : ℝ) : ∫ α in (-Real.pi)..Real.pi, ∫ φ in φ₀..φ₁, axisDerivative g R φ θ α =
      ∫ φ in φ₀..φ₁, ∫ α in (-Real.pi)..Real.pi, axisDerivative g R φ θ α := by
    have h0 : Continuous fun z : ℝ × ℝ => axisDerivative g R z.2 θ z.1 :=
      continuous_axisDerivative hg R continuous_snd continuous_const continuous_fst
    exact interval_swap (F := fun α φ => axisDerivative g R φ θ α) h0 _ _ _ _
  have s2 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), ∫ φ in φ₀..φ₁, ∫ α in (-Real.pi)..Real.pi,
      axisDerivative g R φ θ α = 0 := by
    have h0 : Continuous fun w : (ℝ × ℝ) × ℝ => axisDerivative g R w.1.2 w.1.1 w.2 :=
      continuous_axisDerivative hg R (continuous_snd.comp continuous_fst)
        (continuous_fst.comp continuous_fst) continuous_snd
    have h1 : Continuous fun z : ℝ × ℝ => ∫ α in (-Real.pi)..Real.pi,
        axisDerivative g R z.2 z.1 α :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (z : ℝ × ℝ) α => axisDerivative g R z.2 z.1 α) h0 _ _
    rw [interval_swap (F := fun θ φ => ∫ α in (-Real.pi)..Real.pi,
      axisDerivative g R φ θ α) h1]
    simp only [integral_axisDerivative hf hg hd, intervalIntegral.integral_zero]
  have hFi (φ θ : ℝ) : Continuous fun α =>
      (Real.cos θ : ℂ) * f (axisComponent R φ θ α) :=
    continuous_const.mul (hf.comp
      (continuous_axisComponent continuous_const continuous_const continuous_id' R))
  have h6 (θ : ℝ) := intervalIntegral.integral_sub (μ := volume)
    ((hFi φ₁ θ).intervalIntegrable (-Real.pi) Real.pi)
    ((hFi φ₀ θ).intervalIntegrable (-Real.pi) Real.pi)
  have h7 := intervalIntegral.integral_sub (μ := volume)
    ((continuous_inner hF φ₁ (-Real.pi) Real.pi).intervalIntegrable (-(Real.pi / 2)) (Real.pi / 2))
    ((continuous_inner hF φ₀ (-Real.pi) Real.pi).intervalIntegrable (-(Real.pi / 2)) (Real.pi / 2))
  simp only [← s1, integral_axis hg hd, h6] at s2
  exact sub_eq_zero.mp (h7.symm.trans s2)

/-- The mean over the sphere is an integral over an interval. -/
theorem sphereMean_eq_interval (hg : Continuous g) (hf : ∀ t, HasDerivAt f (g t) t) {R : ℝ}
    (hR : 0 < R) (φ : ℝ) :
    sphereMean f R φ = ((2 * Real.pi / R : ℝ) : ℂ) * ∫ t in (-R)..R, f t := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [sphereMean_eq hg hf R (Real.pi / 2) φ, sphereMean]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, one_mul,
    intervalIntegral.integral_const]
  have h1 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (R * Real.cos θ) • (f ∘ fun θ =>
      R * Real.sin θ) θ = ∫ t in (R * Real.sin (-(Real.pi / 2)))..(R * Real.sin (Real.pi / 2)),
        f t :=
    intervalIntegral.integral_deriv_smul_comp
      (fun θ _ => (Real.hasDerivAt_sin θ).const_mul R) (by fun_prop) hfc
  rw [Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one] at h1
  rw [← h1, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Function.comp_apply, Complex.real_smul]
  push_cast
  field_simp
  ring

end HearingTetrahedra.Wave.WedgeFrontKernel
