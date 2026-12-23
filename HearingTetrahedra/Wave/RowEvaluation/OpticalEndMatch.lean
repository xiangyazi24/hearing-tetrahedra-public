import HearingTetrahedra.Wave.RowEvaluation.OpticalEndAmplitude
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndWedge

/-!
# The value of an end section at an optical row and its reading

For an optical two-mirror row the amplitude without a factor of the frequency is the running
amplitude of the row near the centre: the regular term is the running wedge term, and the finite
part at the pole is the frozen value. The other amplitude is the constant `-M / (8 π)`. Hence
the value `endValue` is read as `-M / (8 π)` times the glide profile and half of the circle of
the row.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {a b c d : ℝ}

/-- **The first amplitude near the centre** is the running amplitude of the row. -/
theorem MirrorConstants.endFirst_near (h : MirrorConstants a b c d) {r : Row}
    (hpole : r.fixed.isPole) {δ η : ℝ} (hδ : |δ| < Real.pi / 2)
    (hden : r.key.den (Real.tan δ) = 0) (hη : η = 1 ∨ η = -1)
    (hsin : Real.sin (Real.pi * r.key.nu) ≠ 0) (hc₀ : r.key.den r.key.c₀ ≠ 0)
    (hb : b = r.key.Q * r.key.skew) (h0 : a * c / b = η * r.key.c₀)
    (h1 : (1 - c ^ 2) / b = r.key.c₁) {bc : Dir → ℝ} {n : Dir → ℂ} (hn : ContDiff ℝ ∞ n)
    (hbc : bc =ᶠ[𝓝 ![a, 0, 0]] 1)
    (hnum : ∀ x, poleCoord (-1) x ≠ 0 → n x =
      twoDensity r.key.nu (δ + Real.arctan (η * r.key.c₀)) (δ - Real.arctan (η * r.key.c₀)) bc x *
        (poleCoord (-1) x : ℂ)) :
    (fun u => endFirst a b c d n u * (Real.sqrt (1 - u ^ 2) : ℂ)) =ᶠ[𝓝 0]
      runningAmplitude r η := by
  let K := r.key
  let ψ := δ + Real.arctan (η * K.c₀)
  let φ := δ - Real.arctan (η * K.c₀)
  have hν : K.nu ≠ 0 := (div_pos Real.pi_pos K.anglePos).ne'
  have hsum : Real.cos (K.nu * (ψ + φ)) = Real.cos (Real.pi * K.nu) := by
    have h2 := hden
    rw [Key.den, Real.arctan_tan (abs_lt.mp hδ).1 (abs_lt.mp hδ).2, sub_eq_zero] at h2
    rw [← h2]
    congr 1
    simp only [ψ, φ, K]
    ring
  have he : K.e ≠ 0 := by
    rw [Key.e]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hν) hsin)
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hrun0 : mirrorRunning K 0 0 ≠ 0 := by
    have h2 : circleTangent 0 = 0 := by rw [circleTangent, zero_div]
    rw [mirrorRunning, h2, mul_zero, sub_zero, sub_zero, Key.wedge]
    exact div_ne_zero he hc₀
  have hrun : ∀ᶠ u in 𝓝 (0 : ℝ), mirrorRunning K 0 (η * u) ≠ 0 := by
    have h2 : Tendsto (fun u : ℝ => η * u) (𝓝 0) (𝓝 0) := by
      have h3 : Continuous fun u : ℝ => η * u := by fun_prop
      simpa using h3.tendsto 0
    exact h2.eventually ((contDiffAt_mirrorRunning K 0 hc₀).continuousAt.eventually_ne hrun0)
  have hwedge : K.wedge (Real.tan δ) = 0 := by rw [Key.wedge, hden, div_zero]
  have hcl : Tendsto (mirrorClosed a b c d) (𝓝 0) (𝓝 ![a, 0, 0]) := by
    have h2 := (continuous_mirrorClosed a b c d).tendsto 0
    rwa [mirrorClosed_zero] at h2
  have h1u : ∀ᶠ u in 𝓝 (0 : ℝ), u ^ 2 < 1 := by
    have h4 : Continuous fun u : ℝ => u ^ 2 := by fun_prop
    exact h4.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have hrpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < closedRadius a c d u := by
    have h4 : Continuous (closedRadius a c d) := by unfold closedRadius; fun_prop
    exact continuousAt_const.eventually_lt h4.continuousAt (by simpa [closedRadius] using h.d_pos)
  filter_upwards [h.closed_data, h.frontDensity_row K hδ hη h0 h1, hrun, h1u, hrpos,
    hcl.eventually hbc.eventually_nhds] with u hdata hfront hne hu hR hbu
  obtain ⟨r1, -, -, -, -, -⟩ := hdata
  let v := mirrorClosed a b c d u
  have hrad : radialCosine (v 0) (v 1) = closedRadius a c d u := r1
  have hv : v 2 = -v 1 := by
    change b * u / d = -(-(b * u) / d)
    ring
  have hradpos : 0 < 1 - v 0 ^ 2 - v 1 ^ 2 := by
    have h2 : 0 < radialCosine (v 0) (v 1) := by
      rw [hrad]
      exact hR
    exact Real.sqrt_pos.mp h2
  have hsing : angularKernel K.nu (rayAzimuth ψ (v 0) (v 1) + rayAzimuth φ (v 0) (v 2)) = 0 := by
    have h2 : rayAzimuth ψ (v 0) (v 1) + rayAzimuth φ (v 0) (v 2) = ψ + φ := by
      have h3 : radialCosine (v 0) (-v 1) = radialCosine (v 0) (v 1) := by
        rw [radialCosine, radialCosine, neg_sq]
      rw [rayAzimuth, rayAzimuth, hv, h3, neg_div, Real.arctan_neg]
      ring
    rw [h2, angularKernel, hsum, sub_self, div_zero]
  have hker : angularKernel K.nu (rayAzimuth ψ (v 0) (v 1) - rayAzimuth φ (v 0) (v 2)) =
      mirrorRunning K 0 (η * u) := by
    have h2 : frontDensity K.nu ψ φ v = mirrorRunning K 0 (η * u) := by
      rw [← hwedge]
      exact hfront
    rw [← h2, frontDensity, hsing, sub_zero]
  have hreg : Real.cos (K.nu * (rayAzimuth ψ (v 0) (v 1) - rayAzimuth φ (v 0) (v 2))) ≠
      Real.cos (Real.pi * K.nu) := by
    intro h2
    refine hne ?_
    rw [← hker, angularKernel, h2, sub_self, div_zero]
  have key := fderiv_numer_across hn hnum hν hsin hsum hv hradpos hbu hreg
  have hrunv : mirrorRunning K 0 (η * u) - polePart K.nu =
      mirrorRunning K r.fixed.value (η * u) := by
    rw [frozen_pole_value hpole, mirrorRunning, mirrorRunning, sub_zero]
  rw [hker, hrunv, hrad] at key
  have hs : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hsq : (1 - u ^ 2 : ℝ) = Real.sqrt (1 - u ^ 2) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  change endFirst a b c d n u * (Real.sqrt (1 - u ^ 2) : ℂ) = runningAmplitude r η u
  have h2 : ((closedRadius a c d u ^ 2 / (4 * b * (1 - u ^ 2)) : ℝ) : ℂ) =
      (closedRadius a c d u : ℂ) ^ 2 / (4 * b * (Real.sqrt (1 - u ^ 2) : ℂ) ^ 2) := by
    rw [← Complex.ofReal_pow (Real.sqrt _), ← hsq]
    push_cast
    ring
  have e1 : (closedRadius a c d u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have e2 : (Real.sqrt (1 - u ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have e3 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.b_pos.ne'
  rw [endFirst, key, h2, runningAmplitude, ← hb]
  simp only [K]
  push_cast
  field_simp
  ring

/-- **The second amplitude near the centre** is constant. -/
theorem MirrorConstants.endPlane_near (h : MirrorConstants a b c d) {bc : Dir → ℝ}
    (hbc : bc =ᶠ[𝓝 ![a, 0, 0]] 1) (M : ℝ) :
    (fun u => ((M / (2 * Real.pi) : ℝ) : ℂ) *
      (endPlane a b c d (poleHalf (-1) bc) u * (Real.sqrt (1 - u ^ 2) : ℂ))) =ᶠ[𝓝 0]
        fun _ => ((-(M / (8 * Real.pi)) : ℝ) : ℂ) := by
  have hcl : Tendsto (mirrorClosed a b c d) (𝓝 0) (𝓝 ![a, 0, 0]) := by
    have h2 := (continuous_mirrorClosed a b c d).tendsto 0
    rwa [mirrorClosed_zero] at h2
  have h1u : ∀ᶠ u in 𝓝 (0 : ℝ), u ^ 2 < 1 := by
    have h4 : Continuous fun u : ℝ => u ^ 2 := by fun_prop
    exact h4.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have hrpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < closedRadius a c d u := by
    have h4 : Continuous (closedRadius a c d) := by unfold closedRadius; fun_prop
    exact continuousAt_const.eventually_lt h4.continuousAt (by simpa [closedRadius] using h.d_pos)
  filter_upwards [h.closed_data, h1u, hrpos, hcl.eventually hbc] with u hdata hu hR hbu
  have hrad : radialCosine (mirrorClosed a b c d u 0) (mirrorClosed a b c d u 1) =
      closedRadius a c d u := hdata.1
  have hs : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hR' := hR.ne'
  have hp := Real.pi_ne_zero
  rw [endPlane, poleHalf, closed_mem_plane, hbu]
  simp only [hrad, Pi.one_apply]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp
  ring

/-- The value of an end section for all frequencies, as one part without and one part with a factor
of the frequency. It equals `endValue` at every frequency that is not zero. -/
def endSum (L a b c d : ℝ) (n : Dir → ℂ) (q : ℝ × ℝ → ℂ) (M l : ℝ) : ℂ :=
  (∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) *
      (endFirst a b c d n u * (Real.sqrt (1 - u ^ 2) : ℂ))) +
    l * ∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) *
      (((M / (2 * Real.pi) : ℝ) : ℂ) * (endPlane a b c d q u * (Real.sqrt (1 - u ^ 2) : ℂ)))

/-- **The reading of the value at one end of an optical band.** For the numerator and the density
on the hyperplane that belong to a cutoff with support near the central direction, the delay reads
the value as `-M / (8 π)` times the glide profile plus half of the circle of the row. -/
theorem OpticalWedge.exists_value_reading {v : Fin 4 → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} {R : PhysicalRow v hv L hL} (hR : OpticalTwoMirror R.row)
    {k l : Face} {A : Point} {e : Point ≃ᵃⁱ[ℝ] Point} {y : Path} {x : ℝ} {r : ℕ} {W : WedgeEnd r}
    {O : DirectedOrbit v L} {η : ℝ} (h : OpticalWedge R k l A e y x W O η a b c d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ (bc : Dir → ℝ) (n : Dir → ℂ),
      ContDiff ℝ ∞ n → ContDiff ℝ ∞ (poleHalf W.sign bc) →
      tsupport bc ⊆ Metric.ball W.central (b / d) → bc =ᶠ[𝓝 W.central] 1 →
      (∀ u, poleCoord W.sign u ≠ 0 → n u =
        twoDensity (Real.pi / W.opening) W.outAzimuth W.inAzimuth bc u *
          (poleCoord W.sign u : ℂ)) →
      ∀ (M : ℝ) (ρ : ℝ → ℝ) (ε : ℝ), WindowCutoff ρ L ε →
        RapidDecay fun κ => delayReading (fun T => ((T * ρ T : ℝ) : ℂ))
          (endSum L a b c d n (poleHalf W.sign bc) M) κ -
            (((-(M / (8 * Real.pi)) : ℝ) : ℂ) * glideProfile L κ +
              rowCircle χ L R.row κ / 2) := by
  have hchart := R.frozen_chart
  have hden : R.row.key.den (Real.tan (areaFrozenAngle v L hL R.ρ R.row.key)) = 0 := by
    rw [Key.den, Real.arctan_tan (abs_lt.mp hchart).1 (abs_lt.mp hchart).2, sub_eq_zero]
    have h1 := optical_frozen R hR
    rw [← mul_assoc] at h1
    rw [Key.nu, ← h1]
    congr 1
    ring
  have hnu : R.row.key.nu = Real.pi / W.opening := by rw [Key.nu, h.opening]
  have hsin : Real.sin (Real.pi * R.row.key.nu) ≠ 0 := by
    rw [hnu]
    exact h.fits.opening_sin
  have hc₀ : R.row.key.den R.row.key.c₀ ≠ 0 := by
    intro h1
    have hopt := h.fits.optical
    rw [h.sign, neg_one_mul, sub_neg_eq_add] at hopt
    refine not_both_optical h.fits.opening_mem.1 h.fits.out_mem h.fits.in_mem ?_ hopt
    rw [Key.den, sub_eq_zero] at h1
    rw [← hnu, ← h1, h.out, h.into]
    rcases h.eta with h2 | h2 <;> rw [h2]
    · rw [one_mul]
      congr 1
      ring
    · rw [neg_one_mul, Real.arctan_neg, ← Real.cos_neg]
      congr 1
      ring
  obtain ⟨δ, hδ, read⟩ := exists_end_value_reading hR.1 hc₀ hL h.eta
  refine ⟨δ, hδ, fun χ hχ bc n hn hq hbs hb1 hnum M ρ ε hρ => ?_⟩
  have hcen : W.central = ![a, 0, 0] := by rw [WedgeEnd.central, h.slope]
  rw [hcen] at hbs hb1
  rw [h.sign] at hq hnum ⊢
  rw [← hnu, h.out, h.into] at hnum
  obtain ⟨A1, A2⟩ := h.constants.endFirst_facts hn le_rfl
    ((tsupport_numer hn.continuous hnum).trans hbs)
  obtain ⟨B1, B2⟩ := h.constants.endPlane_facts hq le_rfl hbs ((M / (2 * Real.pi) : ℝ) : ℂ)
  exact read χ hχ _ _ _ A1 B1 A2 B2
    (h.constants.endFirst_near hR.2 hchart hden h.eta hsin hc₀ h.horizontal h.offset h.offset_one
      hn hb1 hnum) (h.constants.endPlane_near hb1 M) ρ ε hρ

end HearingTetrahedra.Wave.RowEvaluation
