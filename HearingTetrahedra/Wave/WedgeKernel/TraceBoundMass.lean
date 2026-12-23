import HearingTetrahedra.Wave.WedgeKernel.TraceBoundCoordinates
import HearingTetrahedra.Wave.LocalModel.WedgeRegularity

/-!
# Local mass bounds for the wedge modes

The angular and axial factors of a wedge mode have absolute value at most one.
Consequently the local mass is controlled by the square of its radial Bessel
factor on a bounded cylinder, with the exact angular and axial normalization.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.WedgeFront

namespace HearingTetrahedra.Wave.WedgeKernel

/-- The angular factor is bounded by the radial factor times its normalization. -/
theorem abs_wedgeFactor_le {β : ℝ} (hβ : 0 < β) (a : ModeIndex) (x : Point) :
    |wedgeFactor β a x| ≤ Real.sqrt (2 / β) *
      |besselJ (((a.2 : ℝ) + 1) * (Real.pi / β)) (|a.1 0| * ‖planePart x‖)| := by
  unfold wedgeFactor
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := mul_le_mul_of_nonneg_left
    (Real.abs_sin_le_one (((a.2 : ℝ) + 1) * (Real.pi / β) * Complex.arg (planePart x)))
    (show 0 ≤ Real.sqrt (2 / β) *
      |besselJ (((a.2 : ℝ) + 1) * (Real.pi / β)) (|a.1 0| * ‖planePart x‖)| by positivity)
  simpa [mul_assoc] using h

/-- The squared norm of a full-wedge mode is bounded by its radial square. -/
theorem wedgeMode_norm_sq_le {β : ℝ} (hβ : 0 < β) (a : ModeIndex) (x : Point) :
    ‖wedgeMode β a x‖ ^ 2 ≤ (1 / (Real.pi * β)) * (wedgeSet β).indicator
      (fun x => besselJ (((a.2 : ℝ) + 1) * (Real.pi / β)) (|a.1 0| * ‖planePart x‖) ^ 2) x := by
  by_cases hx : x ∈ wedgeSet β
  · rw [wedgeMode, indicator_of_mem hx, indicator_of_mem hx]
    let J := besselJ (((a.2 : ℝ) + 1) * (Real.pi / β)) (|a.1 0| * ‖planePart x‖)
    have hC : ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)‖ ^ 2 = 1 / (2 * Real.pi) := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by positivity), one_div]
    have hF : ‖(wedgeFactor β a x : ℂ)‖ ^ 2 ≤ (2 / β) * J ^ 2 := by
      rw [Complex.norm_real]
      calc
        |wedgeFactor β a x| ^ 2 ≤
            (Real.sqrt (2 / β) * |J|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_wedgeFactor_le hβ a x) 2
        _ = (2 / β) * J ^ 2 := by
          rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    have hE : ‖Complex.exp (Complex.I * ((a.1 1 * x 2 : ℝ) : ℂ))‖ = 1 := by
      rw [show Complex.I * ((a.1 1 * x 2 : ℝ) : ℂ) =
        ((a.1 1 * x 2 : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hE, mul_one]
    calc
      _ = ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)‖ ^ 2 * ‖(wedgeFactor β a x : ℂ)‖ ^ 2 := by ring
      _ ≤ (1 / (2 * Real.pi)) * ((2 / β) * J ^ 2) := by
        rw [hC]
        exact mul_le_mul_of_nonneg_left hF (by positivity)
      _ = (1 / (Real.pi * β)) * J ^ 2 := by
        field_simp [hβ.ne', Real.pi_ne_zero]
  · simp [wedgeMode, indicator_of_notMem hx]

/-- The squared norm of a cut-wedge mode is bounded by four times the full-wedge
radial normalization. -/
theorem edgeProductMode_norm_sq_le {β : ℝ} (hβ : 0 < β) (a : ModeIndex) (x : Point) :
    ‖edgeProductMode β a x‖ ^ 2 ≤ (4 / (Real.pi * β)) * (edgeProductSet β).indicator
      (fun x => besselJ (((a.2 : ℝ) + 1) * (Real.pi / β)) (|a.1 0| * ‖planePart x‖) ^ 2) x := by
  by_cases hx : x ∈ edgeProductSet β
  · rw [edgeProductMode, indicator_of_mem hx, indicator_of_mem hx]
    let J := besselJ (((a.2 : ℝ) + 1) * (Real.pi / β)) (|a.1 0| * ‖planePart x‖)
    have habs : |Real.sqrt (2 / Real.pi) * wedgeFactor β a x * Real.sin (a.1 1 * x 2)| ≤
        Real.sqrt (2 / Real.pi) * (Real.sqrt (2 / β) * |J|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ ≤ Real.sqrt (2 / Real.pi) * |wedgeFactor β a x| := by
          have h := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (a.1 1 * x 2))
            (show 0 ≤ Real.sqrt (2 / Real.pi) * |wedgeFactor β a x| by positivity)
          simpa [mul_assoc] using h
        _ ≤ _ := mul_le_mul_of_nonneg_left (abs_wedgeFactor_le hβ a x) (Real.sqrt_nonneg _)
    rw [Complex.norm_real]
    calc
      _ ≤ (Real.sqrt (2 / Real.pi) * (Real.sqrt (2 / β) * |J|)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (4 / (Real.pi * β)) * J ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 2 / Real.pi),
          Real.sq_sqrt (by positivity : 0 ≤ 2 / β)]
        field_simp [hβ.ne', Real.pi_ne_zero]
        ring
  · simp [edgeProductMode, indicator_of_notMem hx]

/-- The spatial radial density, with the spatial Jacobian rather than the spectral one. -/
def spatialRadial (μ r s : ℝ) : ℝ := r * besselJ μ (|s * r|) ^ 2

/-- The spatial radial density is jointly measurable. -/
theorem measurable_spatialRadial_uncurry {μ : ℝ} (hμ : 0 ≤ μ) :
    Measurable (Function.uncurry (spatialRadial μ)) :=
  measurable_fst.mul (((measurable_besselJ_mul hμ).comp measurable_swap).pow_const 2)

/-- The spatial radial density is integrable on every compact radius interval. -/
theorem integrableOn_spatialRadial {μ ρ R : ℝ} (hμ : 0 ≤ μ) (hR : 0 ≤ R) :
    IntegrableOn (fun r => spatialRadial μ r ρ) (Icc 0 R) := by
  have hmeas : AEStronglyMeasurable (fun r => spatialRadial μ r ρ) (volume.restrict (Icc 0 R)) :=
    (measurable_spatialRadial_uncurry hμ |>.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  let C : ℝ := ((|ρ| * R / 2) ^ μ / Real.Gamma (μ + 1)) * Real.exp ((|ρ| * R) ^ 2 / 4)
  have hconst : IntegrableOn (fun _ : ℝ => R * C ^ 2) (Icc 0 R) := integrableOn_const (by simp)
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hr0 : 0 ≤ r := hr.1
  have hrR : r ≤ R := hr.2
  have hz : |ρ * r| ≤ |ρ| * R := by
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_left hrR (abs_nonneg ρ)
  have hb : |besselJ μ (|ρ * r|)| ≤ C := by
    refine (abs_besselJ_le_modifiedBesselI hμ (abs_nonneg _)).trans ?_
    refine (modifiedBesselI_le_exp hμ (abs_nonneg _)).trans ?_
    dsimp [C]
    have hμpow : (|ρ * r| / 2) ^ μ ≤ (|ρ| * R / 2) ^ μ :=
      Real.rpow_le_rpow (by positivity) (by linarith) hμ
    have hexp : Real.exp ((|ρ * r|) ^ 2 / 4) ≤ Real.exp ((|ρ| * R) ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr
      have habs : 0 ≤ |ρ * r| := abs_nonneg _
      have habsR : 0 ≤ |ρ| * R := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hrR (abs_nonneg ρ)]
    have hlead := div_le_div_of_nonneg_right hμpow
      (Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1)).le
    exact mul_le_mul hlead hexp (Real.exp_pos _).le (by positivity)
  have hs : besselJ μ (|ρ * r|) ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [spatialRadial, Real.norm_of_nonneg (mul_nonneg hr0 (sq_nonneg _))]
  exact mul_le_mul hrR hs (sq_nonneg _) hR

/-- The local spatial radial mass at one spectral frequency. -/
def localSpatial (μ R s : ℝ) : ℝ := ∫ r in Icc 0 R, spatialRadial μ r s

/-- The local spatial radial mass is nonnegative on a nonnegative radius interval. -/
theorem localSpatial_nonneg {μ R s : ℝ} : 0 ≤ localSpatial μ R s :=
  setIntegral_nonneg measurableSet_Icc fun _ hr => mul_nonneg hr.1 (sq_nonneg _)

/-- Polar and cylindrical coordinates evaluate the radial square integral on a bounded
cylinder. -/
theorem lintegral_cylinder_spatialRadial {β R S μ ρ : ℝ} (hβ : 0 < β) (hβπ : β < Real.pi)
    (hμ : 0 ≤ μ) (hR : 0 ≤ R) (hρ : 0 < ρ) :
    ∫⁻ x in (wedgeSet β ∩ {x | x 2 ∈ Icc (-R) R} ∩
        {x | ‖planePart x‖ ∈ Ioc 0 S}), ENNReal.ofReal
        (besselJ μ (|ρ| * ‖planePart x‖) ^ 2) =
      ENNReal.ofReal (2 * R * β) * ∫⁻ r in Ioc 0 S, ENNReal.ofReal (spatialRadial μ r ρ) := by
  let Q : Set Point := {x | ‖planePart x‖ ∈ Ioc 0 S}
  have hpn : Measurable fun x : Point => ‖planePart x‖ := by
    unfold planePart
    fun_prop
  have hQ : MeasurableSet Q := measurableSet_Ioc.preimage hpn
  have hJ : Measurable fun x : Point => ENNReal.ofReal
      (besselJ μ (|ρ| * ‖planePart x‖) ^ 2) := by
    have h := (measurable_besselJ hμ |ρ| (abs_nonneg ρ)).comp hpn
    convert h.pow_const 2 |>.ennreal_ofReal using 1
    simp [abs_of_nonneg (norm_nonneg _), mul_comm]
  have hQp : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc 0 S} := measurableSet_Ioc.preimage measurable_fst
  have he (z : ℝ) (p : ℝ × ℝ) (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 β) :
      ENNReal.ofReal p.1 * (Q.indicator (fun x => ENNReal.ofReal
        (besselJ μ (|ρ| * ‖planePart x‖) ^ 2)) (cylinderEquiv (z, Complex.polarCoord.symm p))) =
        {p : ℝ × ℝ | p.1 ∈ Ioc 0 S}.indicator
          (fun p => ENNReal.ofReal (spatialRadial μ p.1 ρ)) p := by
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos (mem_Ioi.mp hp.1)]
    have hpw : planePart (cylinderEquiv (z, Complex.polarCoord.symm p)) =
        Complex.polarCoord.symm p := planePart_cylinderEquiv _ _
    by_cases hr : p.1 ∈ Ioc 0 S
    · rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 ∈ Ioc 0 S} from hr),
        indicator_of_mem (show cylinderEquiv (z,
          Complex.polarCoord.symm p) ∈ Q from by
            simpa only [Q, hpw, hnorm, mem_ofPred_eq] using hr)]
      simp only [hpw, hnorm, spatialRadial, abs_of_pos (mul_pos hρ (mem_Ioi.mp hp.1)),
        abs_of_pos hρ, ← ENNReal.ofReal_mul hp.1.le]
    · rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 ∈ Ioc 0 S} from hr),
        indicator_of_notMem (show cylinderEquiv (z,
          Complex.polarCoord.symm p) ∉ Q from by
            simpa only [Q, hpw, hnorm, mem_ofPred_eq] using hr), mul_zero]
  calc
    _ = ∫⁻ x in wedgeSet β ∩ {x | x 2 ∈ Icc (-R) R}, Q.indicator (fun x =>
        ENNReal.ofReal (besselJ μ (|ρ| * ‖planePart x‖) ^ 2)) x := by
      rw [lintegral_indicator hQ, Measure.restrict_restrict hQ, Set.inter_comm]
    _ = ∫⁻ z in Icc (-R) R, ∫⁻ w in hankelSector β, Q.indicator (fun x =>
        ENNReal.ofReal (besselJ μ (|ρ| * ‖planePart x‖) ^ 2)) (cylinderEquiv (z, w)) :=
      lintegral_wedge_cylinder β _ (hJ.indicator hQ)
    _ = ∫⁻ z in Icc (-R) R, ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo 0 β,
        {p : ℝ × ℝ | p.1 ∈ Ioc 0 S}.indicator
          (fun p => ENNReal.ofReal (spatialRadial μ p.1 ρ)) p := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro z hz
      beta_reduce
      rw [lintegral_hankelSector hβπ]
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      exact he z p hp
    _ = ∫⁻ z in Icc (-R) R, ∫⁻ p in Ioc 0 S ×ˢ Ioo 0 β,
        ENNReal.ofReal (spatialRadial μ p.1 ρ) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro z hz
      rw [lintegral_indicator hQp, Measure.restrict_restrict hQp]
      have hset : {p : ℝ × ℝ | p.1 ∈ Ioc 0 S} ∩ (Ioi (0 : ℝ) ×ˢ Ioo 0 β) =
          Ioc 0 S ×ˢ Ioo 0 β := by
        ext p
        simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_Ioc, mem_ofPred_eq]
        tauto
      rw [hset]
    _ = ∫⁻ z in Icc (-R) R, ∫⁻ r in Ioc 0 S, ∫⁻ θ in Ioo 0 β,
        ENNReal.ofReal (spatialRadial μ r ρ) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro z hz
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (spatialRadial μ p.1 ρ) :=
        ((measurable_spatialRadial_uncurry hμ).comp
          (measurable_fst.prodMk measurable_const)).ennreal_ofReal
      exact lintegral_prod _ hm.aemeasurable
    _ = _ := by
      simp_rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, Real.volume_Icc,
        show R - -R = 2 * R by ring]
      have hβ0 : 0 ≤ β := hβ.le
      have h2R : 0 ≤ 2 * R := by positivity
      rw [mul_assoc, ← ENNReal.ofReal_mul hβ0, mul_comm, mul_comm β]

/-- The local mass of a standard full-wedge mode is bounded by its radial mass on the
cylinder of radius `2 * max R 0`. -/
theorem ofReal_standardWedge_mass_le {β R ρ ζ : ℝ} {j : ℕ}
    (hβ : β ∈ Ioo 0 Real.pi) (hρ : 0 < ρ) :
    ENNReal.ofReal ((standardModes (.wedge β)).mass R (radialIndex ρ ζ 0 j)) ≤
      ENNReal.ofReal ((2 * max R 0 / Real.pi) *
        localSpatial (((j : ℝ) + 1) * (Real.pi / β)) (2 * max R 0) ρ) := by
  let R0 := max R 0
  let S := 2 * R0
  let μ := ((j : ℝ) + 1) * (Real.pi / β)
  let a := radialIndex ρ ζ 0 j
  have hR0 : 0 ≤ R0 := le_max_right _ _
  have hμ : 1 < μ := by
    have hν : 1 < Real.pi / β := (one_lt_div hβ.1).mpr hβ.2
    dsimp [μ]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hmode : (standardModes (.wedge β)).mode a = wedgeMode β a := by
    change wedgeMode (max β 0) a = _
    rw [max_eq_left hβ.1.le]
  have hcont : Continuous (wedgeMode β a) := by
    rw [← hmode]
    exact (isEigenfunction_standardWedge hβ a).continuous
  have hint : IntegrableOn (fun x => ‖(standardModes (.wedge β)).mode a x‖ ^ 2)
      (Metric.closedBall 0 R) := by
    rw [hmode]
    exact (hcont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hcyl : MeasurableSet (wedgeSet β ∩ {x | x 2 ∈ Icc (-R0) R0} ∩
      {x | ‖planePart x‖ ∈ Ioc 0 S}) := by
    apply MeasurableSet.inter (MeasurableSet.inter (measurableSet_wedgeSet β) ?_)
      (measurableSet_Ioc.preimage
        (by unfold planePart; fun_prop : Measurable fun x : Point => ‖planePart x‖))
    exact measurableSet_Icc.preimage (by fun_prop : Measurable fun x : Point => x 2)
  have hball (x : Point) (hx : x ∈ Metric.closedBall (0 : Point) R) (hxw : x ∈ wedgeSet β) :
      x ∈ wedgeSet β ∩ {x | x 2 ∈ Icc (-R0) R0} ∩ {x | ‖planePart x‖ ∈ Ioc 0 S} := by
    have hnorm : ‖x‖ ≤ R0 := (mem_closedBall_zero_iff.mp hx).trans (le_max_left _ _)
    have hi (i : Fin 3) : |x i| ≤ R0 := by
      have h := PiLp.norm_apply_le x i
      rw [Real.norm_eq_abs] at h
      exact h.trans hnorm
    have hplane : ‖planePart x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [planePart]
      ring
    have hp : ‖planePart x‖ ≤ S := by
      have h0 := pow_le_pow_left₀ (abs_nonneg (x 0)) (hi 0) 2
      have h1 := pow_le_pow_left₀ (abs_nonneg (x 1)) (hi 1) 2
      have hp2 : ‖planePart x‖ ^ 2 ≤ S ^ 2 := by
        rw [hplane]
        dsimp [S]
        simp only [sq_abs] at h0 h1
        nlinarith [sq_nonneg R0]
      have hp0 := norm_nonneg (planePart x)
      have hS0 : 0 ≤ S := by positivity
      exact (sq_le_sq₀ hp0 hS0).mp hp2
    have hn : planePart x ≠ 0 := by
      intro h
      have ha := hxw
      simp [wedgeSet, h] at ha
    refine ⟨⟨hxw, abs_le.mp (hi 2)⟩, ⟨norm_pos_iff.mpr hn, hp⟩⟩
  have hpoint (x : Point) : (Metric.closedBall (0 : Point) R).indicator
      (fun x => ENNReal.ofReal (‖(standardModes (.wedge β)).mode a x‖ ^ 2)) x ≤
      (wedgeSet β ∩ {x | x 2 ∈ Icc (-R0) R0} ∩ {x | ‖planePart x‖ ∈ Ioc 0 S}).indicator
        (fun x => ENNReal.ofReal (1 / (Real.pi * β)) * ENNReal.ofReal
          (besselJ μ (|ρ| * ‖planePart x‖) ^ 2)) x := by
    by_cases hx : x ∈ Metric.closedBall (0 : Point) R
    · by_cases hxw : x ∈ wedgeSet β
      · rw [indicator_of_mem hx, indicator_of_mem (hball x hx hxw), hmode,
          ← ENNReal.ofReal_mul (div_nonneg (by norm_num)
            (mul_nonneg Real.pi_pos.le hβ.1.le) : 0 ≤ 1 / (Real.pi * β))]
        apply ENNReal.ofReal_le_ofReal
        have h := wedgeMode_norm_sq_le hβ.1 a x
        rw [indicator_of_mem hxw] at h
        simpa [a, μ, radialIndex] using h
      · rw [indicator_of_mem hx, hmode]
        simp [wedgeMode, indicator_of_notMem hxw]
    · simp [indicator_of_notMem hx]
  have hrad : (∫⁻ r in Ioc 0 S, ENNReal.ofReal (spatialRadial μ r ρ)) =
      ENNReal.ofReal (localSpatial μ S ρ) := by
    have hi : IntegrableOn (fun r => spatialRadial μ r ρ) (Ioc 0 S) :=
      (integrableOn_spatialRadial (by linarith : 0 ≤ μ) (by positivity)).mono_set
        Ioc_subset_Icc_self
    rw [localSpatial, integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hi]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg hr.1.le (sq_nonneg _)
  calc
    _ = ∫⁻ x in Metric.closedBall (0 : Point) R,
        ENNReal.ofReal (‖(standardModes (.wedge β)).mode a x‖ ^ 2) := by
      rw [GapModes.mass, ofReal_integral_eq_lintegral_ofReal hint]
      filter_upwards with x
      positivity
    _ = ∫⁻ x, (Metric.closedBall (0 : Point) R).indicator
        (fun x => ENNReal.ofReal (‖(standardModes (.wedge β)).mode a x‖ ^ 2)) x := by
      rw [lintegral_indicator measurableSet_closedBall]
    _ ≤ _ := lintegral_mono hpoint
    _ = ENNReal.ofReal (1 / (Real.pi * β)) *
        ∫⁻ x in (wedgeSet β ∩ {x | x 2 ∈ Icc (-R0) R0} ∩
          {x | ‖planePart x‖ ∈ Ioc 0 S}),
          ENNReal.ofReal (besselJ μ (|ρ| * ‖planePart x‖) ^ 2) := by
      rw [lintegral_indicator hcyl, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (1 / (Real.pi * β)) * (ENNReal.ofReal (2 * R0 * β) *
        ENNReal.ofReal (localSpatial μ S ρ)) := by
      rw [lintegral_cylinder_spatialRadial hβ.1 hβ.2 (by linarith : 0 ≤ μ) hR0 hρ, hrad]
    _ = _ := by
      have h0 : 0 ≤ 2 * R0 * β := mul_nonneg (by positivity) hβ.1.le
      rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul
        (div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le hβ.1.le) :
          0 ≤ 1 / (Real.pi * β))]
      apply congrArg ENNReal.ofReal
      change (1 / (Real.pi * β)) * (2 * R0 * β * localSpatial μ S ρ) =
        (2 * R0 / Real.pi) * localSpatial μ S ρ
      field_simp [Real.pi_ne_zero, hβ.1.ne']

/-- The local mass of a standard cut-wedge mode is bounded by four times the full-wedge
radial normalization on the same cylinder. -/
theorem ofReal_standardEdgeProduct_mass_le {β R ρ ζ : ℝ} {j : ℕ}
    (hβ : β ∈ Ioo 0 Real.pi) (hρ : 0 < ρ) :
    ENNReal.ofReal ((standardModes (.edgeProduct β)).mass R (radialIndex ρ ζ 0 j)) ≤
      ENNReal.ofReal ((8 * max R 0 / Real.pi) *
        localSpatial (((j : ℝ) + 1) * (Real.pi / β)) (2 * max R 0) ρ) := by
  let R0 := max R 0
  let S := 2 * R0
  let μ := ((j : ℝ) + 1) * (Real.pi / β)
  let a := radialIndex ρ ζ 0 j
  have hR0 : 0 ≤ R0 := le_max_right _ _
  have hμ : 1 < μ := by
    have hν : 1 < Real.pi / β := (one_lt_div hβ.1).mpr hβ.2
    dsimp [μ]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hmode : (standardModes (.edgeProduct β)).mode a = edgeProductMode β a := by
    change edgeProductMode (max β 0) a = _
    rw [max_eq_left hβ.1.le]
  have hcont : Continuous (edgeProductMode β a) := by
    rw [← hmode]
    exact (isEigenfunction_standardEdgeProduct hβ a).continuous
  have hint : IntegrableOn (fun x => ‖(standardModes (.edgeProduct β)).mode a x‖ ^ 2)
      (Metric.closedBall 0 R) := by
    rw [hmode]
    exact (hcont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hcyl : MeasurableSet (wedgeSet β ∩ {x | x 2 ∈ Icc (-R0) R0} ∩
      {x | ‖planePart x‖ ∈ Ioc 0 S}) := by
    apply MeasurableSet.inter (MeasurableSet.inter (measurableSet_wedgeSet β) ?_)
      (measurableSet_Ioc.preimage
        (by unfold planePart; fun_prop : Measurable fun x : Point => ‖planePart x‖))
    exact measurableSet_Icc.preimage (by fun_prop : Measurable fun x : Point => x 2)
  have hball (x : Point) (hx : x ∈ Metric.closedBall (0 : Point) R)
      (hxw : x ∈ edgeProductSet β) :
      x ∈ wedgeSet β ∩ {x | x 2 ∈ Icc (-R0) R0} ∩ {x | ‖planePart x‖ ∈ Ioc 0 S} := by
    have hnorm : ‖x‖ ≤ R0 := (mem_closedBall_zero_iff.mp hx).trans (le_max_left _ _)
    have hi (i : Fin 3) : |x i| ≤ R0 := by
      have h := PiLp.norm_apply_le x i
      rw [Real.norm_eq_abs] at h
      exact h.trans hnorm
    have hplane : ‖planePart x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [planePart]
      ring
    have hp : ‖planePart x‖ ≤ S := by
      have h0 := pow_le_pow_left₀ (abs_nonneg (x 0)) (hi 0) 2
      have h1 := pow_le_pow_left₀ (abs_nonneg (x 1)) (hi 1) 2
      have hp2 : ‖planePart x‖ ^ 2 ≤ S ^ 2 := by
        rw [hplane]
        dsimp [S]
        simp only [sq_abs] at h0 h1
        nlinarith [sq_nonneg R0]
      have hp0 := norm_nonneg (planePart x)
      have hS0 : 0 ≤ S := by positivity
      exact (sq_le_sq₀ hp0 hS0).mp hp2
    have hn : planePart x ≠ 0 := by
      intro h
      have ha := hxw.1
      simp [wedgeSet, h] at ha
    refine ⟨⟨hxw.1, abs_le.mp (hi 2)⟩, ⟨norm_pos_iff.mpr hn, hp⟩⟩
  have hpoint (x : Point) : (Metric.closedBall (0 : Point) R).indicator
      (fun x => ENNReal.ofReal (‖(standardModes (.edgeProduct β)).mode a x‖ ^ 2)) x ≤
      (wedgeSet β ∩ {x | x 2 ∈ Icc (-R0) R0} ∩ {x | ‖planePart x‖ ∈ Ioc 0 S}).indicator
        (fun x => ENNReal.ofReal (4 / (Real.pi * β)) * ENNReal.ofReal
          (besselJ μ (|ρ| * ‖planePart x‖) ^ 2)) x := by
    by_cases hx : x ∈ Metric.closedBall (0 : Point) R
    · by_cases hxw : x ∈ edgeProductSet β
      · rw [indicator_of_mem hx, indicator_of_mem (hball x hx hxw), hmode,
          ← ENNReal.ofReal_mul (div_nonneg (by norm_num)
            (mul_nonneg Real.pi_pos.le hβ.1.le) : 0 ≤ 4 / (Real.pi * β))]
        apply ENNReal.ofReal_le_ofReal
        have h := edgeProductMode_norm_sq_le hβ.1 a x
        rw [indicator_of_mem hxw] at h
        simpa [a, μ, radialIndex] using h
      · rw [indicator_of_mem hx, hmode]
        simp [edgeProductMode, indicator_of_notMem hxw]
    · simp [indicator_of_notMem hx]
  have hrad : (∫⁻ r in Ioc 0 S, ENNReal.ofReal (spatialRadial μ r ρ)) =
      ENNReal.ofReal (localSpatial μ S ρ) := by
    have hi : IntegrableOn (fun r => spatialRadial μ r ρ) (Ioc 0 S) :=
      (integrableOn_spatialRadial (by linarith : 0 ≤ μ) (by positivity)).mono_set
        Ioc_subset_Icc_self
    rw [localSpatial, integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hi]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg hr.1.le (sq_nonneg _)
  calc
    _ = ∫⁻ x in Metric.closedBall (0 : Point) R,
        ENNReal.ofReal (‖(standardModes (.edgeProduct β)).mode a x‖ ^ 2) := by
      rw [GapModes.mass, ofReal_integral_eq_lintegral_ofReal hint]
      filter_upwards with x
      positivity
    _ = ∫⁻ x, (Metric.closedBall (0 : Point) R).indicator
        (fun x => ENNReal.ofReal (‖(standardModes (.edgeProduct β)).mode a x‖ ^ 2)) x := by
      rw [lintegral_indicator measurableSet_closedBall]
    _ ≤ _ := lintegral_mono hpoint
    _ = ENNReal.ofReal (4 / (Real.pi * β)) *
        ∫⁻ x in (wedgeSet β ∩ {x | x 2 ∈ Icc (-R0) R0} ∩
          {x | ‖planePart x‖ ∈ Ioc 0 S}),
          ENNReal.ofReal (besselJ μ (|ρ| * ‖planePart x‖) ^ 2) := by
      rw [lintegral_indicator hcyl, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (4 / (Real.pi * β)) * (ENNReal.ofReal (2 * R0 * β) *
        ENNReal.ofReal (localSpatial μ S ρ)) := by
      rw [lintegral_cylinder_spatialRadial hβ.1 hβ.2 (by linarith : 0 ≤ μ) hR0 hρ, hrad]
    _ = _ := by
      have h0 : 0 ≤ 2 * R0 * β := mul_nonneg (by positivity) hβ.1.le
      rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul
        (div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le hβ.1.le) :
          0 ≤ 4 / (Real.pi * β))]
      apply congrArg ENNReal.ofReal
      change (4 / (Real.pi * β)) * (2 * R0 * β * localSpatial μ S ρ) =
        (8 * R0 / Real.pi) * localSpatial μ S ρ
      field_simp [Real.pi_ne_zero, hβ.1.ne']
      ring

end HearingTetrahedra.Wave.WedgeKernel
