import HearingTetrahedra.Wave.WedgeKernel.TraceBoundMass

/-!
# Local trace bounds from radial mass estimates

A radial mass bound with constant independent of the angular order gives a
summable local resolvent trace. The spectral Jacobian converts the spatial
radial mass into the input of the heat-time Tonelli estimate, and the angular
orders form a real `p`-series with exponent `4 / 3`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel

namespace HearingTetrahedra.Wave.WedgeKernel

/-- A radial mass bound with an order-independent constant proves the local trace bound. -/
theorem localTraceBound_of_radial_mass {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi)
    {F : GapModes} {S : Set Point} {Z : Set ℝ}
    (hS : ∀ ξ, ξ ∈ S ↔ ξ 1 ∈ Z) (hF : F.measure = radialMeasure S)
    (hfreq : ∀ a, F.frequency a = axialFrequency a)
    (R C : ℝ) (hC : 0 ≤ C)
    (hmass : ∀ ρ ζ (j : ℕ), 0 < ρ →
      ENNReal.ofReal (F.mass R (radialIndex ρ ζ 0 j)) ≤
        ENNReal.ofReal (C * localSpatial (((j : ℝ) + 1) * (Real.pi / β)) (2 * max R 0) ρ))
    (hdummy : ∀ ρ ζ t (j : ℕ), 0 < ρ →
      F.mass R (radialIndex ρ ζ t j) = F.mass R (radialIndex ρ ζ 0 j)) :
    Integrable (fun a => F.mass R a * ((1 + F.frequency a ^ 2) ^ 3)⁻¹) F.measure := by
  let R0 := max R 0
  let S0 := 2 * R0
  let A := max 1 (S0 ^ 2 / 2)
  let I := ∫ t in Ioi (0 : ℝ), traceTimeMajorant (A ^ (4 / 3 : ℝ)) t
  let μ : ℕ → ℝ := fun j => ((j : ℝ) + 1) * (Real.pi / β)
  let D := C * S0 * S0 * I
  have hR0 : 0 ≤ R0 := le_max_right _ _
  have hS0 : 0 ≤ S0 := by positivity
  have hμ (j : ℕ) : 1 < μ j := by
    have hν : 1 < Real.pi / β := (one_lt_div hβ.1).mpr hβ.2
    dsimp [μ]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hlocal (ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) :
      ρ * localSpatial (μ j) S0 ρ ≤ S0 * localRadial (μ j) S0 ρ := by
    have hμ0 : 0 ≤ μ j := by linarith [hμ j]
    unfold localSpatial localRadial
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on ((integrableOn_spatialRadial hμ0 hS0).const_mul ρ)
      ((integrableOn_modeRadial hμ0 hρ hS0).const_mul S0) measurableSet_Icc fun r hr => ?_
    unfold spatialRadial modeRadial
    calc
      _ = r * (ρ * WedgeFront.besselJ (μ j) |ρ * r| ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr.2 (mul_nonneg hρ.le (sq_nonneg _))
  have hmassm : Measurable (F.mass R) := by
    unfold GapModes.mass
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right (ν := volume.restrict (Metric.closedBall 0 R))
    exact F.measurable_mode.norm.pow_const 2 |>.stronglyMeasurable
  have hweight : Measurable fun a => ((1 + F.frequency a ^ 2) ^ 3)⁻¹ :=
    ((F.measurable_frequency.pow_const 2).const_add 1 |>.pow_const 3).inv
  let φ : ModeIndex → ℝ≥0∞ := fun a => ENNReal.ofReal
    (F.mass R a * ((1 + F.frequency a ^ 2) ^ 3)⁻¹)
  have hφ : Measurable φ := (hmassm.mul hweight).ennreal_ofReal
  have hd (ρ ζ t : ℝ) (j : ℕ) (hρ : 0 < ρ) :
      φ (radialIndex ρ ζ t j) = φ (radialIndex ρ ζ 0 j) := by
    dsimp [φ]
    rw [hdummy ρ ζ t j hρ, hfreq, hfreq]
    rfl
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    traceTimeMajorant_nonneg (Real.rpow_nonneg (by positivity) _) ht
  have hD : 0 ≤ D := by positivity
  have horder (j : ℕ) :
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * ∫⁻ ζ in Z, φ (radialIndex ρ ζ 0 j) ≤
        ENNReal.ofReal (D / μ j ^ (4 / 3 : ℝ)) := by
    have hg : Measurable fun p : ℝ × ℝ => ENNReal.ofReal
        (localRadial (μ j) S0 p.1 * ((1 + p.1 ^ 2 + p.2 ^ 2) ^ 3)⁻¹) :=
      (((measurable_localRadial (by linarith [hμ j] : 0 ≤ μ j)).comp measurable_fst).mul
        (by fun_prop)).ennreal_ofReal
    have hpoint (ρ : ℝ) (hρ : 0 < ρ) (ζ : ℝ) :
        ENNReal.ofReal ρ * φ (radialIndex ρ ζ 0 j) ≤
          ENNReal.ofReal (C * S0) * ENNReal.ofReal
            (localRadial (μ j) S0 ρ * ((1 + ρ ^ 2 + ζ ^ 2) ^ 3)⁻¹) := by
      have hm := hmass ρ ζ j hρ
      have hreal : F.mass R (radialIndex ρ ζ 0 j) ≤ C * localSpatial (μ j) S0 ρ :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC localSpatial_nonneg)).mp hm
      have hw : 0 ≤ ((1 + ρ ^ 2 + ζ ^ 2) ^ 3)⁻¹ := by positivity
      have ht := mul_le_mul_of_nonneg_right hreal hw
      have htρ := mul_le_mul_of_nonneg_left ht hρ.le
      dsimp [φ]
      rw [hfreq, show axialFrequency (radialIndex ρ ζ 0 j) ^ 2 = ρ ^ 2 + ζ ^ 2 by
        simp [axialFrequency, radialIndex, Real.sq_sqrt (add_nonneg (sq_nonneg ρ) (sq_nonneg ζ))],
        ← add_assoc, ← ENNReal.ofReal_mul hρ.le, ← ENNReal.ofReal_mul (mul_nonneg hC hS0)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ρ * (C * localSpatial (μ j) S0 ρ * ((1 + ρ ^ 2 + ζ ^ 2) ^ 3)⁻¹) := htρ
        _ = C * (ρ * localSpatial (μ j) S0 ρ) * ((1 + ρ ^ 2 + ζ ^ 2) ^ 3)⁻¹ := by ring
        _ ≤ C * (S0 * localRadial (μ j) S0 ρ) * ((1 + ρ ^ 2 + ζ ^ 2) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlocal ρ hρ j) hC) hw
        _ = C * S0 * (localRadial (μ j) S0 ρ * ((1 + ρ ^ 2 + ζ ^ 2) ^ 3)⁻¹) := by ring
    calc
      _ ≤ ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ ζ, ENNReal.ofReal (C * S0) * ENNReal.ofReal
          (localRadial (μ j) S0 ρ * ((1 + ρ ^ 2 + ζ ^ 2) ^ 3)⁻¹) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro ρ hρ
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact (lintegral_mono (hpoint ρ hρ)).trans (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal (C * S0) * ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ ζ, ENNReal.ofReal
          (localRadial (μ j) S0 ρ * ((1 + ρ ^ 2 + ζ ^ 2) ^ 3)⁻¹) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun ρ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (C * S0) * ∫⁻ p, ENNReal.ofReal
          (localRadial (μ j) S0 p.1 * ((1 + p.1 ^ 2 + p.2 ^ 2) ^ 3)⁻¹) ∂modeMeasure := by
        rw [modeMeasure, lintegral_prod _ hg.aemeasurable]
      _ ≤ ENNReal.ofReal (C * S0) * ENNReal.ofReal (S0 * I / μ j ^ (4 / 3 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact lintegral_localRadial_le (hμ j) hS0
      _ = ENNReal.ofReal (D / μ j ^ (4 / 3 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hC hS0)]
        congr 1
        simp only [D]
        ring
  have hs0 : Summable fun j : ℕ => 1 / μ j ^ (4 / 3 : ℝ) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 4 / 3))
    have h' := h.mul_left ((Real.pi / β) ^ (4 / 3 : ℝ))⁻¹
    refine h'.congr fun j => ?_
    dsimp [μ]
    rw [Real.mul_rpow (by positivity) (div_nonneg Real.pi_pos.le hβ.1.le)]
    push_cast
    field_simp
  have hs : Summable fun j : ℕ => D / μ j ^ (4 / 3 : ℝ) := by
    simpa only [mul_one_div] using hs0.mul_left D
  rw [hF]
  refine ⟨(hmassm.mul hweight).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a =>
    mul_nonneg (F.mass_nonneg R a) (by positivity))]
  change (∫⁻ a, φ a ∂radialMeasure S) < ∞
  rw [lintegral_radialMeasure hS hφ hd]
  exact lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => horder j) hs.tsum_ofReal_lt_top

/-- The explicit full-wedge modes have finite local third-resolvent trace. -/
theorem localTraceBound_standardWedge {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) :
    LocalTraceBound (standardModes (.wedge β)) := by
  intro R
  apply localTraceBound_of_radial_mass hβ (S := univ) (Z := univ)
    (fun ξ => by simp) rfl (fun a => rfl) R (2 * max R 0 / Real.pi) (by positivity)
  · intro ρ ζ j hρ
    exact ofReal_standardWedge_mass_le hβ hρ
  · intro ρ ζ t j hρ
    rfl

/-- The explicit cut-wedge modes have finite local third-resolvent trace. -/
theorem localTraceBound_standardEdgeProduct {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) :
    LocalTraceBound (standardModes (.edgeProduct β)) := by
  intro R
  apply localTraceBound_of_radial_mass hβ (S := {ξ | 0 < ξ 1}) (Z := Ioi 0)
    (fun ξ => Iff.rfl) rfl (fun a => rfl) R (8 * max R 0 / Real.pi) (by positivity)
  · intro ρ ζ j hρ
    exact ofReal_standardEdgeProduct_mass_le hβ hρ
  · intro ρ ζ t j hρ
    rfl

end HearingTetrahedra.Wave.WedgeKernel
