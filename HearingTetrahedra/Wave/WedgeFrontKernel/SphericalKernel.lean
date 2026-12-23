import HearingTetrahedra.Wave.WedgeFrontKernel.CircularPassage
import HearingTetrahedra.Wave.WedgeFrontKernel.SphereAverage

/-!
# The free kernel of a circular path as an integral over directions

A circular path of angle `v` and the two radii form a broken line in space whose end points have
the distance of the path. The free kernel at this distance is an integral over spherical
coordinates of the second derivative of the time test at the component of the broken line.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The component of the broken line of angle `v` along the direction of latitude `θ` and
longitude `α`. The variable is `(v, θ, α)`. -/
def directionPhase (p : FrontParam) (q : ℝ × ℝ × ℝ) : ℝ :=
  Real.cos q.2.1 * (p.1 * Real.cos q.2.2 + p.2.1 * Real.cos (q.2.2 - q.1)) +
    p.2.2.1 * Real.sin q.2.1

/-- The component of the broken line is smooth. -/
theorem contDiff_directionPhase :
    ContDiff ℝ ∞ fun z : FrontParam × (ℝ × ℝ × ℝ) => directionPhase z.1 z.2 := by
  unfold directionPhase
  have h1 : ContDiff ℝ ∞ fun z : FrontParam × (ℝ × ℝ × ℝ) => Real.cos z.2.2.1 :=
    Real.contDiff_cos.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun z : FrontParam × (ℝ × ℝ × ℝ) => Real.cos z.2.2.2 :=
    Real.contDiff_cos.comp (by fun_prop)
  have h3 : ContDiff ℝ ∞ fun z : FrontParam × (ℝ × ℝ × ℝ) => Real.cos (z.2.2.2 - z.2.1) :=
    Real.contDiff_cos.comp (by fun_prop)
  have h4 : ContDiff ℝ ∞ fun z : FrontParam × (ℝ × ℝ × ℝ) => Real.sin z.2.2.1 :=
    Real.contDiff_sin.comp (by fun_prop)
  fun_prop

/-- The broken line in polar form. -/
theorem exists_polar_form (p : FrontParam) (v : ℝ) :
    ∃ φ α₀ : ℝ, ∀ θ α : ℝ, directionPhase p (v, θ, α) =
      axisComponent (Real.sqrt (lengthSquare p (Real.cos v))) φ θ (α - α₀) := by
  let c : ℂ := ⟨p.1 + p.2.1 * Real.cos v, p.2.1 * Real.sin v⟩
  let d : ℂ := ⟨‖c‖, p.2.2.1⟩
  have hc : ‖c‖ ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + 2 * (p.1 * p.2.1) * Real.cos v := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [c]
    linear_combination p.2.1 ^ 2 * Real.sin_sq_add_cos_sq v
  have hd : Real.sqrt (lengthSquare p (Real.cos v)) = ‖d‖ := by
    have h1 : lengthSquare p (Real.cos v) = ‖d‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [d, lengthSquare]
      linear_combination -hc
    rw [h1, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨Complex.arg d, Complex.arg c, fun θ α => ?_⟩
  have e1 : ‖c‖ * Real.cos (Complex.arg c) = p.1 + p.2.1 * Real.cos v :=
    Complex.norm_mul_cos_arg c
  have e2 : ‖c‖ * Real.sin (Complex.arg c) = p.2.1 * Real.sin v := Complex.norm_mul_sin_arg c
  have e3 : ‖d‖ * Real.cos (Complex.arg d) = ‖c‖ := Complex.norm_mul_cos_arg d
  have e4 : ‖d‖ * Real.sin (Complex.arg d) = p.2.2.1 := Complex.norm_mul_sin_arg d
  rw [hd, axisComponent, directionPhase, Real.cos_sub, Real.cos_sub]
  linear_combination -(Real.cos θ * (Real.cos α * Real.cos (Complex.arg c) +
    Real.sin α * Real.sin (Complex.arg c))) * e3 - Real.sin θ * e4 -
      Real.cos θ * Real.cos α * e1 - Real.cos θ * Real.sin α * e2

/-- The free kernel as an integral over spherical coordinates. -/
theorem rayKernel_sphere {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioi 0)
    (p : FrontParam) {v : ℝ} (hL : 0 < lengthSquare p (Real.cos v)) :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), ∫ α in (-Real.pi)..Real.pi, (Real.cos θ : ℂ) *
      deriv (deriv φ) (directionPhase p (v, θ, α)) =
        -(4 * Real.pi ^ 2) * rayKernel φ (Real.sqrt (lengthSquare p (Real.cos v))) := by
  obtain ⟨ψ, α₀, h⟩ := exists_polar_form p v
  have hR : 0 < Real.sqrt (lengthSquare p (Real.cos v)) := Real.sqrt_pos.mpr hL
  generalize Real.sqrt (lengthSquare p (Real.cos v)) = R at *
  have d1 : ContDiff ℝ ∞ (deriv φ) := by simpa using hφ.iterate_deriv 1
  have d2 : ContDiff ℝ ∞ (deriv (deriv φ)) := by simpa using d1.iterate_deriv 1
  have h1 := sphereMean_eq_interval (d2.continuous_deriv (by simp))
    (fun t => (d2.differentiable (by simp) t).hasDerivAt) hR ψ
  have h2 : ∫ t in (-R)..R, deriv (deriv φ) t = deriv φ R := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (d1.differentiable (by simp) t).hasDerivAt)
      (d2.continuous.intervalIntegrable _ _)]
    have h3 : -R ∉ tsupport φ := fun h => by linarith [mem_Ioi.mp (hs h)]
    rw [(notMem_tsupport_iff_eventuallyEq.mp h3).deriv_eq]
    simp
  have h4 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), ∫ α in (-Real.pi)..Real.pi,
      (Real.cos θ : ℂ) * deriv (deriv φ) (directionPhase p (v, θ, α)) =
        sphereMean (deriv (deriv φ)) R ψ := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [h]
    let G : ℝ → ℂ := fun α => (Real.cos θ : ℂ) * deriv (deriv φ) (axisComponent R ψ θ α)
    have hG : Function.Periodic G (2 * Real.pi) := fun α => by
      simp only [G, axisComponent, Real.cos_add_two_pi]
    change ∫ α in (-Real.pi)..Real.pi, G (α - α₀) = ∫ α in (-Real.pi)..Real.pi, G α
    rw [intervalIntegral.integral_comp_sub_right]
    have h5 := hG.intervalIntegral_add_eq (-Real.pi - α₀) (-Real.pi)
    have h6 : -Real.pi - α₀ + 2 * Real.pi = Real.pi - α₀ := by ring
    have h7 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rwa [h6, h7] at h5
  rw [h4, h1, h2, rayKernel]
  have h8 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have h9 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- The second derivative of a time test. -/
theorem deriv_deriv_timeTest {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (K t : ℝ) :
    deriv (deriv (timeTest ρ K)) t = wave K t * (((deriv (deriv ρ) t : ℝ) : ℂ) +
      2 * (Complex.I * K) * ((deriv ρ t : ℝ) : ℂ) - (K : ℂ) ^ 2 * (ρ t : ℂ)) := by
  have hdρ : ContDiff ℝ ∞ (deriv ρ) := by simpa using hρ.iterate_deriv 1
  have h1 (t : ℝ) : HasDerivAt (fun t => ((ρ t : ℝ) : ℂ)) ((deriv ρ t : ℝ) : ℂ) t :=
    ((hρ.differentiable (by simp) t).hasDerivAt).ofReal_comp
  have h1' (t : ℝ) : HasDerivAt (fun t => ((deriv ρ t : ℝ) : ℂ)) ((deriv (deriv ρ) t : ℝ) : ℂ) t :=
    ((hdρ.differentiable (by simp) t).hasDerivAt).ofReal_comp
  have h2 : deriv (timeTest ρ K) = fun t => ((deriv ρ t : ℝ) : ℂ) * wave K t +
      (ρ t : ℂ) * (Complex.I * K * wave K t) := by
    funext t
    exact ((h1 t).mul (hasDerivAt_wave K t)).deriv
  have h3 := (((h1' t).mul (hasDerivAt_wave K t)).add
    ((h1 t).mul ((hasDerivAt_wave K t).const_mul (Complex.I * K)))).deriv
  rw [h2]
  refine h3.trans ?_
  linear_combination ((K : ℂ) ^ 2 * (ρ t : ℂ) * wave K t) * Complex.I_sq

end HearingTetrahedra.Wave.WedgeFrontKernel
