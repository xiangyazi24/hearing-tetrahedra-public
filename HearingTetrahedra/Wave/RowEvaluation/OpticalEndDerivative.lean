import HearingTetrahedra.Wave.RowEvaluation.OpticalEndNumerator

/-!
# The derivative of the numerator at the closed directions

At a direction on the hyperplane of the pole the derivative of the numerator in the direction
across the hyperplane is the regular term of the front minus the finite part of the kernel at
the pole, up to the radial factor. For the closed directions of an optical two-mirror row this
is the running wedge term of the row minus its frozen value.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The angle between a direction with the component `y` and the radial plane. -/
private def tilt (η y : ℝ) : ℝ := Real.arctan (y / radialCosine η y)

private theorem radial_neg (η y : ℝ) : radialCosine η (-y) = radialCosine η y := by
  rw [radialCosine, radialCosine, neg_sq]

private theorem tilt_neg (η y : ℝ) : tilt η (-y) = -tilt η y := by
  rw [tilt, radial_neg, neg_div, Real.arctan_neg, tilt]

private theorem azimuth_eq (ψ η y : ℝ) : rayAzimuth ψ η y = ψ + tilt η y := rfl

private theorem continuousAt_tilt {η y : ℝ} (h : 0 < 1 - η ^ 2 - y ^ 2) :
    ContinuousAt (tilt η) y := by
  have h1 : ContinuousAt (fun y => radialCosine η y) y := by
    unfold radialCosine
    fun_prop
  exact Real.continuous_arctan.continuousAt.comp
    (continuousAt_id.div h1 (Real.sqrt_pos.mpr h).ne')

/-- **The derivative of the numerator across the hyperplane of the pole.** The sum of the azimuths
is a pole, the angle `ψ - φ + 2 α` at the direction `v` of the hyperplane is not, and the cutoff is
one near `v`. -/
theorem fderiv_numer_across {ν ψ φ : ℝ} {bc : Dir → ℝ} {n : Dir → ℂ} (hn : ContDiff ℝ ∞ n)
    (hnum : ∀ x, poleCoord (-1) x ≠ 0 → n x = twoDensity ν ψ φ bc x * (poleCoord (-1) x : ℂ))
    (hν : ν ≠ 0) (hsin : Real.sin (Real.pi * ν) ≠ 0)
    (hpole : Real.cos (ν * (ψ + φ)) = Real.cos (Real.pi * ν)) {v : Dir} (hv : v 2 = -v 1)
    (hrad : 0 < 1 - v 0 ^ 2 - v 1 ^ 2) (hbc : bc =ᶠ[𝓝 v] 1)
    (hreg : Real.cos (ν * (rayAzimuth ψ (v 0) (v 1) - rayAzimuth φ (v 0) (v 2))) ≠
      Real.cos (Real.pi * ν)) :
    fderiv ℝ n v ![0, 1, 1] = 2 * Complex.I / ((radialCosine (v 0) (v 1) ^ 2 : ℝ) : ℂ) *
      ((angularKernel ν (rayAzimuth ψ (v 0) (v 1) - rayAzimuth φ (v 0) (v 2)) - polePart ν : ℝ) :
        ℂ) := by
  let w : Dir := ![0, 1, 1]
  let R : ℝ → ℝ := radialCosine (v 0)
  let α : ℝ → ℝ := tilt (v 0)
  let D : ℝ → ℝ := fun t => ψ - φ + (α (v 1 + t) + α (v 1 - t))
  let X : ℝ → ℝ := fun t => α (v 1 + t) - α (v 1 - t)
  let g : ℝ → ℂ := fun t => n (v + t • w)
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
  have hangle0 : rayAzimuth ψ (v 0) (v 1) - rayAzimuth φ (v 0) (v 2) = D 0 := by
    rw [azimuth_eq, azimuth_eq, hv, tilt_neg]
    simp only [D, α, add_zero, sub_zero]
    ring
  have hc1 : Tendsto (fun t : ℝ => v 1 + t) (𝓝 0) (𝓝 (v 1)) := by
    have h1 : Continuous fun t : ℝ => v 1 + t := by fun_prop
    simpa using h1.tendsto 0
  have hc2 : Tendsto (fun t : ℝ => v 1 - t) (𝓝 0) (𝓝 (v 1)) := by
    have h1 : Continuous fun t : ℝ => v 1 - t := by fun_prop
    simpa using h1.tendsto 0
  have hα := (continuousAt_tilt hrad).tendsto
  have hD : Tendsto D (𝓝 0) (𝓝 (D 0)) := by
    have h1 := ((hα.comp hc1).add (hα.comp hc2)).const_add (ψ - φ)
    simpa only [D, α, add_zero, sub_zero, Function.comp_def] using h1
  have hX : Tendsto X (𝓝 0) (𝓝 0) := by
    have h1 := (hα.comp hc1).sub (hα.comp hc2)
    rwa [sub_self] at h1
  have hR : Tendsto R (𝓝 (v 1)) (𝓝 (R (v 1))) := by
    have h1 : Continuous R := by
      simp only [R]
      unfold radialCosine
      fun_prop
    exact h1.tendsto _
  have hR0 : R (v 1) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  -- the quotient of the numerator
  have hpos : ∀ᶠ y in 𝓝 (v 1), 0 < 1 - v 0 ^ 2 - y ^ 2 := by
    have h1 : Continuous fun y : ℝ => 1 - v 0 ^ 2 - y ^ 2 := by fun_prop
    exact continuousAt_const.eventually_lt h1.continuousAt hrad
  have hXne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), X t ≠ 0 := by
    filter_upwards [(hc1.eventually hpos).filter_mono nhdsWithin_le_nhds,
      (hc2.eventually hpos).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h1 h2 h3 h4
    have h5 := angularTangent_injOn h1 h2 (Real.arctan_injective (sub_eq_zero.mp h4))
    exact h3 (by simp only [mem_singleton_iff]; linarith)
  have hbline : ∀ᶠ t in 𝓝 (0 : ℝ), bc (v + t • w) = 1 := by
    have h1 : Continuous fun t : ℝ => v + t • w := by fun_prop
    have h2 : Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) := by simpa using h1.tendsto 0
    exact h2.eventually hbc
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  let G : ℝ → ℝ := fun t => (2 * angularKernel ν (D t) -
    (angularKernel ν (ψ + φ + X t) + angularKernel ν (ψ + φ - X t))) / (R (v 1 + t) * R (v 1 - t))
  have hquot : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (g t - g (-t)) / (2 * t : ℝ) = Complex.I * (G t : ℂ) := by
    filter_upwards [hbline.filter_mono nhdsWithin_le_nhds,
      (hneg.eventually hbline).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t b1 b2 h0
    have h0' : (t : ℝ) ≠ 0 := h0
    have val (t : ℝ) (ht : t ≠ 0) (hb : bc (v + t • w) = 1) : g t = Complex.I *
        (((angularKernel ν (D t) - angularKernel ν (ψ + φ + X t)) /
          (R (v 1 + t) * R (v 1 - t)) : ℝ) : ℂ) * ((2 * t : ℝ) : ℂ) := by
      obtain ⟨e0, e1, e2⟩ := hline t
      have hp : poleCoord (-1) (v + t • w) = 2 * t := by
        rw [poleCoord, e1, e2]
        ring
      change n (v + t • w) = _
      rw [hnum _ (by rw [hp]; exact mul_ne_zero two_ne_zero ht), hp, twoDensity, hb, one_mul,
        frontDensity, e0, e1, e2, azimuth_eq, azimuth_eq, tilt_neg, radial_neg]
      have a1 : ψ + tilt (v 0) (v 1 + t) - (φ + -tilt (v 0) (v 1 - t)) = D t := by
        simp only [D, α]
        ring
      have a2 : ψ + tilt (v 0) (v 1 + t) + (φ + -tilt (v 0) (v 1 - t)) = ψ + φ + X t := by
        simp only [X, α]
        ring
      rw [a1, a2]
    have hDn : D (-t) = D t := by simp only [D, sub_neg_eq_add, ← sub_eq_add_neg]; ring
    have hXn : X (-t) = -X t := by simp only [X, sub_neg_eq_add, ← sub_eq_add_neg]; ring
    rw [val t h0' b1, val (-t) (neg_ne_zero.mpr h0') b2, hDn, hXn, ← sub_eq_add_neg (ψ + φ),
      sub_neg_eq_add, ← sub_eq_add_neg (v 1)]
    have h1 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0'
    simp only [G]
    push_cast
    field_simp
    ring
  -- the two limits
  have hpt : v + (0 : ℝ) • w = v := by rw [zero_smul, add_zero]
  have hg : HasDerivAt g (fderiv ℝ n v w) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have h2 : HasFDerivAt n (fderiv ℝ n v) (v + (0 : ℝ) • w) := by
      rw [hpt]
      exact (hn.differentiable (by simp) v).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hl1 : Tendsto (fun t : ℝ => (g t - g (-t)) / (2 * t : ℝ)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ n v w)) := by
    have h1 := hg.tendsto_slope_zero
    have h2 : Tendsto (fun t : ℝ => -t) (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hneg.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.mpr ht
    have h3 := (h1.add (h1.comp h2)).div_const 2
    have h4 : (fderiv ℝ n v w + fderiv ℝ n v w) / 2 = fderiv ℝ n v w := by ring
    rw [h4] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h5 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [Function.comp_apply, zero_add, Complex.real_smul]
    push_cast
    field_simp
    ring
  have hker : Tendsto (fun t => angularKernel ν (D t)) (𝓝 0) (𝓝 (angularKernel ν (D 0))) := by
    rw [hangle0] at hreg
    have h1 : ContinuousAt (angularKernel ν) (D 0) := by
      unfold angularKernel
      exact continuousAt_const.div (by fun_prop) (sub_ne_zero.mpr hreg)
    exact h1.tendsto.comp hD
  have hsym : Tendsto (fun t => angularKernel ν (ψ + φ + X t) + angularKernel ν (ψ + φ - X t))
      (𝓝[≠] 0) (𝓝 (2 * polePart ν)) :=
    (tendsto_angularKernel_symm hν hsin hpole).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hX.mono_left nhdsWithin_le_nhds, hXne⟩)
  have hl2 : Tendsto G (𝓝[≠] 0)
      (𝓝 ((2 * angularKernel ν (D 0) - 2 * polePart ν) / (R (v 1) * R (v 1)))) :=
    (((hker.const_mul 2).mono_left nhdsWithin_le_nhds).sub hsym).div
      (((hR.comp hc1).mul (hR.comp hc2)).mono_left nhdsWithin_le_nhds) (mul_ne_zero hR0 hR0)
  have hl3 := ((Complex.continuous_ofReal.tendsto _).comp hl2).const_mul Complex.I
  have key := tendsto_nhds_unique (hl1.congr' hquot) hl3
  change fderiv ℝ n v w = _
  rw [key, hangle0]
  have h1 : (R (v 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0
  change Complex.I * (((2 * angularKernel ν (D 0) - 2 * polePart ν) /
    (R (v 1) * R (v 1)) : ℝ) : ℂ) = 2 * Complex.I / ((R (v 1) ^ 2 : ℝ) : ℂ) *
      ((angularKernel ν (D 0) - polePart ν : ℝ) : ℂ)
  push_cast
  field_simp

/-- The finite part of the kernel is the frozen value of a row at a pole. -/
theorem frozen_pole_value {K : Key} {f : Frozen K} (hf : f.isPole) : f.value = polePart K.nu := by
  cases f with
  | regular θ chart h => exact absurd hf id
  | pole θ chart h => rw [Frozen.value, polePart, Key.e]

end HearingTetrahedra.Wave.RowEvaluation
