import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkSection
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkLimit

/-!
# The front kernel of a two-mirror orbit

The outgoing ray leaves at the azimuth `ψ` and the incoming ray arrives at `φ`. The front kernel
of the wedge is a superposition of plane waves with a density supported near the central
direction `(a, 0, 0)`. If neither angle difference is optical the density is smooth. On the
closed directions it is the running wedge term minus the frozen value.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.ActiveRow

namespace HearingTetrahedra.Wave.RowEvaluation

variable {a b c d T : ℝ}

/-- The density of the front kernel with two azimuths and the cutoff `bc`. -/
def twoDensity (ν ψ φ : ℝ) (bc : Dir → ℝ) (v : Dir) : ℂ :=
  Complex.I * ((bc v * frontDensity ν ψ φ v /
    (radialCosine (v 0) (v 1) * radialCosine (v 0) (v 2)) : ℝ) : ℂ)

/-- The front kernel of a placed wedge is a superposition of plane waves. -/
theorem frontKernel_two (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} (hs : SmoothCosineBelow s T)
    (ν ψ φ : ℝ) {bc : Dir → ℝ}
    (hb : ∀ v, bc v ≠ 0 → v 0 ^ 2 + v 1 ^ 2 < T ∧ v 0 ^ 2 + v 2 ^ 2 < T) (l : ℝ)
    (z : Point × Point) :
    frontKernel ν ψ φ bc l (e z.1) (e z.2) =
      edgeKernel (edgeDir e s ψ) (twoShift e s ψ φ) (twoDensity ν ψ φ bc) l z := by
  rw [frontKernel, edgeKernel, frontConst, dirWave]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases hv : bc v = 0
  · simp [twoDensity, hv]
  have hr (j : Fin 3) (hj : v 0 ^ 2 + v j ^ 2 < T) :
      s (v 0 ^ 2 + v j ^ 2) = radialCosine (v 0) (v j) := by
    rw [hs.2 _ (by rwa [abs_of_nonneg (by positivity)]), radialCosine, sub_sub]
  have h1 : frontPhase ψ φ (e z.1) (e z.2) v =
      dirPhase (edgeDir e s ψ) (twoShift e s ψ φ) z.1 z.2 v := by
    rw [dirPhase_two, inner_rayOut, inner_rayIn, hr 1 (hb v hv).1, hr 2 (hb v hv).2,
      frontPhase]
  beta_reduce
  rw [h1, twoDensity]

/-- The density is smooth with small support if the cutoff has small support about the central
direction and neither angle difference of the central rays is optical. -/
theorem MirrorConstants.exists_twoDensity (hc : MirrorConstants a b c d) {ν ψ φ : ℝ}
    (h0 : Real.cos (ν * (ψ - φ)) ≠ Real.cos (Real.pi * ν))
    (h1 : Real.cos (ν * (ψ + φ)) ≠ Real.cos (Real.pi * ν)) : ∃ ε : ℝ, 0 < ε ∧
      ∀ bc : Dir → ℝ, ContDiff ℝ ∞ bc → tsupport bc ⊆ Metric.ball ![a, 0, 0] ε →
        ContDiff ℝ ∞ (twoDensity ν ψ φ bc) ∧ tsupport (twoDensity ν ψ φ bc) ⊆ tsupport bc := by
  let v₀ : Dir := ![a, 0, 0]
  let g : Dir → ℝ := fun v => frontDensity ν ψ φ v /
    (radialCosine (v 0) (v 1) * radialCosine (v 0) (v 2))
  have hrad : ∀ j : Fin 3, j ≠ 0 → radialCosine (v₀ 0) (v₀ j) = d ∧
      0 < 1 - v₀ 0 ^ 2 - v₀ j ^ 2 ∧ v₀ j = 0 := by
    intro j hj
    have hj0 : v₀ j = 0 := by
      fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
    have h2 : 1 - a ^ 2 - (0 : ℝ) ^ 2 = d ^ 2 := by linear_combination -hc.unit
    refine ⟨hc.radial_center j hj, ?_, hj0⟩
    change 0 < 1 - a ^ 2 - v₀ j ^ 2
    rw [hj0, h2]
    exact pow_pos hc.d_pos 2
  have hrc (j : Fin 3) (hj : j ≠ 0) :
      ContDiffAt ℝ ω (fun v : Dir => radialCosine (v 0) (v j)) v₀ := by
    unfold radialCosine
    exact ContDiffAt.sqrt (by fun_prop) (hrad j hj).2.1.ne'
  have haz (χ : ℝ) (j : Fin 3) (hj : j ≠ 0) :
      ContDiffAt ℝ ω (fun v : Dir => rayAzimuth χ (v 0) (v j)) v₀ := by
    unfold rayAzimuth
    refine contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp v₀ ?_)
    exact ContDiffAt.div (by fun_prop) (hrc j hj) (by rw [(hrad j hj).1]; exact hc.d_pos.ne')
  have hz (χ : ℝ) (j : Fin 3) (hj : j ≠ 0) : rayAzimuth χ (v₀ 0) (v₀ j) = χ := by
    rw [rayAzimuth, (hrad j hj).2.2, zero_div, Real.arctan_zero, add_zero]
  have hg : ContDiffAt ℝ ω g v₀ := by
    refine ContDiffAt.div ?_ ((hrc 1 (by decide)).mul (hrc 2 (by decide))) (by
      rw [(hrad 1 (by decide)).1, (hrad 2 (by decide)).1]
      exact (mul_pos hc.d_pos hc.d_pos).ne')
    unfold frontDensity angularKernel
    refine ContDiffAt.sub ?_ ?_
    · refine contDiffAt_const.div
        ((contDiffAt_const.mul ((haz ψ 1 (by decide)).sub (haz φ 2 (by decide)))).cos.sub
          contDiffAt_const) ?_
      rw [hz ψ 1 (by decide), hz φ 2 (by decide)]
      exact sub_ne_zero.mpr h0
    · refine contDiffAt_const.div
        ((contDiffAt_const.mul ((haz ψ 1 (by decide)).add (haz φ 2 (by decide)))).cos.sub
          contDiffAt_const) ?_
      rw [hz ψ 1 (by decide), hz φ 2 (by decide)]
      exact sub_ne_zero.mpr h1
  obtain ⟨u, hu, hsm⟩ := hg.contDiffOn (m := ∞) (by simp) (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨ε, hε, fun bc hbc hbs => ?_⟩
  have h2 : ContDiff ℝ ∞ fun v => bc v * g v :=
    contDiff_mul_of_support Metric.isOpen_ball hbc hbs (hsm.mono hball)
  have h3 : twoDensity ν ψ φ bc = fun v => Complex.I * ((bc v * g v : ℝ) : ℂ) := by
    funext v
    simp only [twoDensity, g, mul_div_assoc]
  refine ⟨h3 ▸ contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h2),
    closure_mono fun v hv h4 => hv ?_⟩
  simp [twoDensity, h4]

/-- On the closed directions the two azimuths are turned by equal and opposite angles: their sum
is frozen and half their difference has the tangent `c₀ - c₁ u/√(1 - u²)`. -/
theorem MirrorConstants.frontDensity_closed (hc : MirrorConstants a b c d) (ν δ : ℝ) :
    ∀ᶠ u in 𝓝 (0 : ℝ),
      frontDensity ν (δ + Real.arctan (a * c / b)) (δ - Real.arctan (a * c / b))
          (mirrorClosed a b c d u) =
        angularKernel ν (2 * Real.arctan (a * c / b - (1 - c ^ 2) / b *
            (u / Real.sqrt (1 - u ^ 2)))) -
          angularKernel ν (2 * δ) := by
  have hb := hc.b_pos.ne'
  have hd := hc.d_pos.ne'
  have h1u : ∀ᶠ u in 𝓝 (0 : ℝ), u ^ 2 < 1 := by
    have h4 : Continuous fun u : ℝ => u ^ 2 := by fun_prop
    exact h4.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have hD : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < d ^ 2 * Real.sqrt (1 - u ^ 2) - a * c * u := by
    have h4 : Continuous fun u : ℝ => d ^ 2 * Real.sqrt (1 - u ^ 2) - a * c * u := by fun_prop
    exact continuousAt_const.eventually_lt h4.continuousAt (by simpa using pow_pos hc.d_pos 2)
  have hsmall : ∀ᶠ u in 𝓝 (0 : ℝ),
      a * c / b * (-(b * u) / (d ^ 2 * Real.sqrt (1 - u ^ 2) - a * c * u)) < 1 := by
    have h4 : ContinuousAt (fun u : ℝ =>
        a * c / b * (-(b * u) / (d ^ 2 * Real.sqrt (1 - u ^ 2) - a * c * u))) 0 := by
      refine continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      simpa using hd
    exact h4.eventually_lt continuousAt_const (by simp)
  filter_upwards [hc.closed_data, h1u, hD, hsmall] with u hcl hu1 hDu hx
  obtain ⟨r1, r2, -, -, -, -⟩ := hcl
  set s := Real.sqrt (1 - u ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  set x : ℝ := -(b * u) / (d ^ 2 * s - a * c * u) with hxd
  have hr : d * s - a * c * u / d = (d ^ 2 * s - a * c * u) / d := by
    field_simp
  have x1 : mirrorClosed a b c d u 1 / radialCosine (mirrorClosed a b c d u 0)
      (mirrorClosed a b c d u 1) = x := by
    change _ / mirrorRad 1 (mirrorClosed a b c d u) = x
    rw [r1, hr, show mirrorClosed a b c d u 1 = -(b * u) / d from rfl, hxd]
    field_simp
  have x2 : mirrorClosed a b c d u 2 / radialCosine (mirrorClosed a b c d u 0)
      (mirrorClosed a b c d u 2) = -x := by
    change _ / mirrorRad 2 (mirrorClosed a b c d u) = -x
    rw [r2, hr, show mirrorClosed a b c d u 2 = b * u / d from rfl, hxd]
    field_simp
  have hsum : Real.arctan (a * c / b) + Real.arctan x =
      Real.arctan (a * c / b - (1 - c ^ 2) / b * (u / s)) := by
    rw [Real.arctan_add hx]
    congr 1
    have hD' := hDu.ne'
    have hs' := hs0.ne'
    have hden : (1 : ℝ) - a * c / b * x ≠ 0 := (sub_pos.mpr hx).ne'
    have key : a * c * (d ^ 2 * s - a * c * u) - b ^ 2 * u =
        d ^ 2 * (a * c * s - (1 - c ^ 2) * u) := by
      linear_combination (-(u * c ^ 2)) * hc.unit + u * hc.split
    have hleft : a * c / b + x =
        (a * c * (d ^ 2 * s - a * c * u) - b ^ 2 * u) / (b * (d ^ 2 * s - a * c * u)) := by
      rw [hxd]
      field_simp
      ring
    have hone : 1 - a * c / b * x = d ^ 2 * s / (d ^ 2 * s - a * c * u) := by
      rw [hxd]
      field_simp
      ring
    rw [div_eq_iff hden, hleft, hone, key]
    field_simp
  rw [frontDensity, rayAzimuth, rayAzimuth, x1, x2, Real.arctan_neg]
  congr 2
  · rw [← hsum]
    ring
  · ring

/-- On the closed directions the front density is the running term of the row. -/
theorem MirrorConstants.frontDensity_row (hc : MirrorConstants a b c d) (K : Key) {δ η : ℝ}
    (hδ : |δ| < Real.pi / 2) (hη : η = 1 ∨ η = -1) (h0 : a * c / b = η * K.c₀)
    (h1 : (1 - c ^ 2) / b = K.c₁) :
    ∀ᶠ u in 𝓝 (0 : ℝ),
      frontDensity K.nu (δ + Real.arctan (η * K.c₀)) (δ - Real.arctan (η * K.c₀))
          (mirrorClosed a b c d u) =
        mirrorRunning K (K.wedge (Real.tan δ)) (η * u) := by
  filter_upwards [hc.frontDensity_closed K.nu δ] with u hu
  rw [h0, h1] at hu
  have h2 := Real.arctan_tan (abs_lt.mp hδ).1 (abs_lt.mp hδ).2
  have h3 : angularKernel K.nu (2 * Real.arctan (η * K.c₀ - K.c₁ * (u / Real.sqrt (1 - u ^ 2)))) =
      angularKernel K.nu
        (2 * Real.arctan (K.c₀ - K.c₁ * (η * u / Real.sqrt (1 - (η * u) ^ 2)))) := by
    rcases hη with rfl | rfl
    · simp only [one_mul]
    · have h4 : -1 * K.c₀ - K.c₁ * (u / Real.sqrt (1 - u ^ 2)) =
          -(K.c₀ - K.c₁ * (-1 * u / Real.sqrt (1 - (-1 * u) ^ 2))) := by
        rw [neg_one_mul u, neg_sq]
        ring
      rw [h4, Real.arctan_neg, angularKernel, angularKernel, mul_neg, mul_neg, Real.cos_neg]
  rw [hu, h3, mirrorRunning, circleTangent, angularKernel_arctan]
  congr 1
  conv_lhs => rw [← h2]
  exact angularKernel_arctan K (Real.tan δ)

end HearingTetrahedra.Wave.RowEvaluation
