import HearingTetrahedra.Wave.RowEvaluation.OpticalEndAmplitude

/-!
# The numerator on the hyperplane of the pole

On the hyperplane of the pole the numerator is the residue of the kernel divided by the radial
component. So the product of the numerator with the radial component is constant on the closed
directions near the centre, and in particular it is even.
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The residue of the kernel** at a simple pole. -/
theorem tendsto_mul_angularKernel {ν θ : ℝ} (hν : ν ≠ 0) (hsin : Real.sin (Real.pi * ν) ≠ 0)
    (hθ : Real.cos (ν * θ) = Real.cos (Real.pi * ν)) :
    Tendsto (fun x => x * angularKernel ν (θ + x)) (𝓝[≠] 0)
      (𝓝 (-ν * Real.sin (Real.pi * ν) / (2 * Real.pi) * (-(Real.sin (ν * θ)) * ν)⁻¹)) := by
  have hS : Real.sin (ν * θ) ≠ 0 := by
    intro h
    have h1 := Real.sin_sq_add_cos_sq (ν * θ)
    have h2 := Real.sin_sq_add_cos_sq (Real.pi * ν)
    rw [h, hθ] at h1
    exact hsin (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
  have h1 : HasDerivAt (fun x : ℝ => Real.cos (ν * (θ + x))) (-(Real.sin (ν * θ)) * ν) 0 := by
    have h2 : HasDerivAt (fun x : ℝ => ν * (θ + x)) ν 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add θ).const_mul ν
    simpa using h2.cos
  have h3 := (h1.tendsto_slope_zero.inv₀ (mul_ne_zero (neg_ne_zero.mpr hS) hν)).const_mul
    (-ν * Real.sin (Real.pi * ν) / (2 * Real.pi))
  refine h3.congr fun x => ?_
  simp only [zero_add, add_zero, smul_eq_mul, hθ]
  rw [angularKernel, mul_inv, inv_inv, div_eq_mul_inv _ (_ - _)]
  ring

/-- The angle between a direction and the radial plane has the reciprocal radial component as its
derivative. -/
theorem hasDerivAt_rayAzimuth (ψ : ℝ) {η y : ℝ} (h : 0 < 1 - η ^ 2 - y ^ 2) :
    HasDerivAt (rayAzimuth ψ η) (radialCosine η y)⁻¹ y := by
  have hr : 0 < radialCosine η y := Real.sqrt_pos.mpr h
  have hsq : radialCosine η y ^ 2 = 1 - η ^ 2 - y ^ 2 := Real.sq_sqrt h.le
  have h1 : HasDerivAt (fun y : ℝ => 1 - η ^ 2 - y ^ 2) (-(2 * y)) y := by
    simpa using ((hasDerivAt_id y).pow 2).const_sub (1 - η ^ 2)
  have h2 : HasDerivAt (radialCosine η) (-(2 * y) / (2 * radialCosine η y)) y := h1.sqrt h.ne'
  have h3 := (((hasDerivAt_id y).div h2 hr.ne').arctan).const_add ψ
  refine h3.congr_deriv ?_
  have h4 : 1 - η ^ 2 = radialCosine η y ^ 2 + y ^ 2 := by linarith
  simp only [Pi.div_apply, id]
  generalize radialCosine η y = R at hr ⊢
  have h5 : R ^ 2 + y ^ 2 ≠ 0 := by positivity
  have h6 : 1 + (y / R) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **The numerator on the hyperplane of the pole.** Its product with the radial component is the
residue of the kernel, up to a constant. -/
theorem radial_mul_numer {ν ψ φ : ℝ} {bc : Dir → ℝ} {n : Dir → ℂ} (hn : Continuous n)
    (hnum : ∀ x, poleCoord (-1) x ≠ 0 → n x = twoDensity ν ψ φ bc x * (poleCoord (-1) x : ℂ))
    (hν : ν ≠ 0) (hsin : Real.sin (Real.pi * ν) ≠ 0)
    (hpole : Real.cos (ν * (ψ + φ)) = Real.cos (Real.pi * ν)) {v : Dir} (hv : v 2 = -v 1)
    (hrad : 0 < 1 - v 0 ^ 2 - v 1 ^ 2) (hbc : bc =ᶠ[𝓝 v] 1) :
    (radialCosine (v 0) (v 1) : ℂ) * n v = -Complex.I *
      ((-ν * Real.sin (Real.pi * ν) / (2 * Real.pi) *
        (-(Real.sin (ν * (ψ + φ))) * ν)⁻¹ : ℝ) : ℂ) := by
  let w : Dir := ![0, 1, 1]
  let R : ℝ → ℝ := radialCosine (v 0)
  let α : ℝ → ℝ := rayAzimuth 0 (v 0)
  let X : ℝ → ℝ := fun t => α (v 1 + t) - α (v 1 - t)
  let c := -ν * Real.sin (Real.pi * ν) / (2 * Real.pi) * (-(Real.sin (ν * (ψ + φ))) * ν)⁻¹
  have hazi (θ y : ℝ) : rayAzimuth θ (v 0) y = θ + α y := by simp only [α, rayAzimuth, zero_add]
  have hRn (y : ℝ) : R (-y) = R y := by simp only [R, radialCosine, neg_sq]
  have hαn (y : ℝ) : α (-y) = -α y := by
    have h1 : radialCosine (v 0) (-y) = radialCosine (v 0) y := hRn y
    simp only [α, rayAzimuth, h1, neg_div, Real.arctan_neg, zero_add]
  have hline (t : ℝ) : (v + t • w) 0 = v 0 ∧ (v + t • w) 1 = v 1 + t ∧
      (v + t • w) 2 = -(v 1 - t) := by
    refine ⟨?_, ?_, ?_⟩
    · change v 0 + t * 0 = v 0
      ring
    · change v 1 + t * 1 = v 1 + t
      ring
    · change v 2 + t * 1 = _
      rw [hv]
      ring
  have hR0 : 0 < R (v 1) := Real.sqrt_pos.mpr hrad
  have hcont : Continuous fun t : ℝ => v + t • w := by fun_prop
  have hlim : Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) := by simpa using hcont.tendsto 0
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have hX : HasDerivAt X (2 * (R (v 1))⁻¹) 0 := by
    have h1 := hasDerivAt_rayAzimuth 0 hrad
    have h2 : HasDerivAt (fun t : ℝ => v 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    have h3 : HasDerivAt (fun t : ℝ => v 1 - t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub _
    have h4 := (HasDerivAt.comp (0 : ℝ) (by rw [add_zero]; exact h1) h2).sub
      (HasDerivAt.comp (0 : ℝ) (by rw [sub_zero]; exact h1) h3)
    exact h4.congr_deriv (by ring)
  have hX0 : X 0 = 0 := by simp only [X, add_zero, sub_zero, sub_self]
  have hd : 2 * (R (v 1))⁻¹ ≠ 0 := mul_ne_zero two_ne_zero (inv_ne_zero hR0.ne')
  have hXne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), X t ≠ 0 := by
    have h1 := hX.eventually_ne (c := 0) hd
    exact h1
  have hXlim : Tendsto X (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hXne⟩
    have h1 := hX.continuousAt.tendsto
    rw [hX0] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hXneg : Tendsto (fun t => -X t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hXne.mono fun t ht => neg_ne_zero.mpr ht⟩
    simpa using (hXlim.mono_right nhdsWithin_le_nhds).neg
  have hratio : Tendsto (fun t => t / X t) (𝓝[≠] 0) (𝓝 (R (v 1) / 2)) := by
    have h1 := hX.tendsto_slope_zero.inv₀ hd
    have h2 : (2 * (R (v 1))⁻¹)⁻¹ = R (v 1) / 2 := by rw [mul_inv, inv_inv]; ring
    rw [h2] at h1
    refine h1.congr fun t => ?_
    simp only [zero_add, hX0, sub_zero, smul_eq_mul, mul_inv, inv_inv, div_eq_mul_inv]
  have hres := tendsto_mul_angularKernel hν hsin hpole
  have hR : Tendsto (fun t => R (v 1 + t) * R (v 1 - t)) (𝓝[≠] 0) (𝓝 (R (v 1) * R (v 1))) := by
    have h1 : Continuous fun t : ℝ => R (v 1 + t) * R (v 1 - t) := by
      simp only [R]
      unfold radialCosine
      fun_prop
    have h2 := h1.tendsto 0
    simp only [add_zero, sub_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hG : Tendsto (fun t => -(t / X t * (X t * angularKernel ν (ψ + φ + X t) +
      -X t * angularKernel ν (ψ + φ + -X t))) / (R (v 1 + t) * R (v 1 - t))) (𝓝[≠] 0)
      (𝓝 (-(R (v 1) / 2 * (c + c)) / (R (v 1) * R (v 1)))) :=
    (hratio.mul ((hres.comp hXlim).add (hres.comp hXneg))).neg.div hR
      (mul_ne_zero hR0.ne' hR0.ne')
  have hl1 : Tendsto (fun t : ℝ => (n (v + t • w) + n (v + (-t) • w)) / 2) (𝓝[≠] 0)
      (𝓝 (n v)) := by
    have h1 := (hn.tendsto v).comp hlim
    have h2 := ((h1.add (h1.comp hneg)).div_const 2).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    have h3 : (n v + n v) / 2 = n v := by ring
    rwa [h3] at h2
  have val (t : ℝ) (ht : t ≠ 0) (hb : bc (v + t • w) = 1) : n (v + t • w) = Complex.I *
      (((angularKernel ν (ψ - φ + (α (v 1 + t) + α (v 1 - t))) - angularKernel ν (ψ + φ + X t)) /
        (R (v 1 + t) * R (v 1 - t)) : ℝ) : ℂ) * ((2 * t : ℝ) : ℂ) := by
    obtain ⟨e0, e1, e2⟩ := hline t
    have hp : poleCoord (-1) (v + t • w) = 2 * t := by
      rw [poleCoord, e1, e2]
      ring
    have hr : radialCosine (v 0) (-(v 1 - t)) = R (v 1 - t) := hRn _
    rw [hnum _ (by rw [hp]; exact mul_ne_zero two_ne_zero ht), hp, twoDensity, hb, one_mul,
      frontDensity, e0, e1, e2, hazi, hazi, hαn, hr]
    have a1 : ψ + α (v 1 + t) - (φ + -α (v 1 - t)) = ψ - φ + (α (v 1 + t) + α (v 1 - t)) := by
      ring
    have a2 : ψ + α (v 1 + t) + (φ + -α (v 1 - t)) = ψ + φ + X t := by
      simp only [X]
      ring
    rw [a1, a2]
  have hquot : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (n (v + t • w) + n (v + (-t) • w)) / 2 = Complex.I *
      ((-(t / X t * (X t * angularKernel ν (ψ + φ + X t) +
        -X t * angularKernel ν (ψ + φ + -X t))) / (R (v 1 + t) * R (v 1 - t)) : ℝ) : ℂ) := by
    have hb := hlim.eventually hbc
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds,
      (hneg.eventually hb).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin, hXne]
      with t b1 b2 h0 hx
    have hXn : X (-t) = -X t := by simp only [X, sub_neg_eq_add, ← sub_eq_add_neg]; ring
    rw [val t h0 b1, val (-t) (neg_ne_zero.mpr h0) b2, hXn, ← sub_eq_add_neg (v 1),
      sub_neg_eq_add, add_comm (α (v 1 - t))]
    have h1 : (X t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    push_cast
    field_simp
    ring
  have key := tendsto_nhds_unique (hl1.congr' hquot)
    (((Complex.continuous_ofReal.tendsto _).comp hG).const_mul Complex.I)
  rw [key]
  have h1 : (R (v 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
  change (R (v 1) : ℂ) * (Complex.I * ((-(R (v 1) / 2 * (c + c)) / (R (v 1) * R (v 1)) : ℝ) : ℂ)) =
    -Complex.I * (c : ℂ)
  push_cast
  field_simp
  ring

variable {a b c d : ℝ}

/-- **The numerator is even on the closed directions**, up to the radial component. -/
theorem MirrorConstants.numer_even (h : MirrorConstants a b c d) {ν ψ φ : ℝ} {bc : Dir → ℝ}
    {n : Dir → ℂ} (hn : Continuous n)
    (hnum : ∀ x, poleCoord (-1) x ≠ 0 → n x = twoDensity ν ψ φ bc x * (poleCoord (-1) x : ℂ))
    (hν : ν ≠ 0) (hsin : Real.sin (Real.pi * ν) ≠ 0)
    (hpole : Real.cos (ν * (ψ + φ)) = Real.cos (Real.pi * ν)) (hbc : bc =ᶠ[𝓝 ![a, 0, 0]] 1) :
    ∀ᶠ u in 𝓝 (0 : ℝ), (closedRadius a c d (-u) : ℂ) * n (mirrorClosed a b c d (-u)) =
      (closedRadius a c d u : ℂ) * n (mirrorClosed a b c d u) := by
  have hcl : Tendsto (mirrorClosed a b c d) (𝓝 0) (𝓝 ![a, 0, 0]) := by
    have h2 := (continuous_mirrorClosed a b c d).tendsto 0
    rwa [mirrorClosed_zero] at h2
  have hrpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < closedRadius a c d u := by
    have h4 : Continuous (closedRadius a c d) := by unfold closedRadius; fun_prop
    exact continuousAt_const.eventually_lt h4.continuousAt (by simpa [closedRadius] using h.d_pos)
  have key : ∀ᶠ u in 𝓝 (0 : ℝ), (closedRadius a c d u : ℂ) * n (mirrorClosed a b c d u) =
      -Complex.I * ((-ν * Real.sin (Real.pi * ν) / (2 * Real.pi) *
        (-(Real.sin (ν * (ψ + φ))) * ν)⁻¹ : ℝ) : ℂ) := by
    filter_upwards [h.closed_data, hrpos, hcl.eventually hbc.eventually_nhds] with u hdata hR hbu
    have hrad : radialCosine (mirrorClosed a b c d u 0) (mirrorClosed a b c d u 1) =
        closedRadius a c d u := hdata.1
    rw [← hrad]
    refine radial_mul_numer hn hnum hν hsin hpole ?_ ?_ hbu
    · change b * u / d = -(-(b * u) / d)
      ring
    · rw [← hrad] at hR
      exact Real.sqrt_pos.mp hR
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  filter_upwards [key, hneg.eventually key] with u h1 h2
  rw [h1, h2]

end HearingTetrahedra.Wave.RowEvaluation
