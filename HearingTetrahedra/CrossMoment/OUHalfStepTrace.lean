import HearingTetrahedra.CrossMoment.KernelTrace
import HearingTetrahedra.CrossMoment.OUProductBasis
import HearingTetrahedra.CrossMoment.OUSpectralSum
import HearingTetrahedra.CrossMoment.OUBridge

/-! # Trace of the killed OU return from its half-step action
Coordinates are x = r²/2 and the polar angle. The reference Gaussian is
unnormalized. Ordinary area in these coordinates is dx dφ. No value of an
arbitrary almost-everywhere kernel representative on its diagonal is used. -/
noncomputable section
namespace HearingTetrahedra.CrossMoment.OUHalfStepTrace
open MeasureTheory Filter Set OUProductDensity OUProductBasis
open scoped ENNReal

abbrev PolarPoint := ℝ × ℝ

/-- Ordinary polar area after x = r²/2 (no factor 2 or 2π). -/
abbrev polarArea (θ : ℝ) : Measure PolarPoint :=
  ((volume : Measure ℝ).restrict (Ioi 0)).prod (OUProductDensity.angle θ)

theorem wedgeMeasure_eq_density (θ : ℝ) :
    wedgeMeasure θ = (polarArea θ).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-z.1))) := by
  unfold wedgeMeasure gammaWeight polarArea
  simp only [Real.rpow_zero,one_mul]
  exact prod_withDensity_left (by fun_prop)

/-- Scalar representative of the normalized Hilbert basis. -/
theorem basis_ae {θ : ℝ} (hθ : 0 < θ) (s : ℕ × ℕ) :
    ⇑(wedgeHilbertBasis hθ s) =ᵐ[wedgeMeasure θ]
      fun z => ‖modeLp hθ s‖⁻¹ * mode θ s.1 s.2 z := by
  rw [wedgeHilbertBasis_apply]
  filter_upwards [Lp.coeFn_smul (‖modeLp hθ s‖ : ℝ)⁻¹ (modeLp hθ s),
    (mode_memLp hθ s.1 s.2).coeFn_toLp] with z hz hm
  change modeLp hθ s z = mode θ s.1 s.2 z at hm
  simpa only [normalizedMode,Pi.smul_apply,smul_eq_mul,hm] using hz

/-- Action on the explicit polynomial/sine modes suffices; the integral does not change if their L² representatives differ on a null set. -/
theorem normalized_action {θ : ℝ} (hθ : 0 < θ) (K : PolarPoint × PolarPoint → ℝ)
    (a : ℕ × ℕ → ℝ)
    (hact : ∀ s : ℕ × ℕ, ∀ᵐ z ∂wedgeMeasure θ,
      (∫ u, K (z,u) * mode θ s.1 s.2 u ∂wedgeMeasure θ) = a s * mode θ s.1 s.2 z) :
    ∀ s : ℕ × ℕ, ∀ᵐ z ∂wedgeMeasure θ,
      (∫ u, K (z,u) * wedgeHilbertBasis hθ s u ∂wedgeMeasure θ) =
        a s * wedgeHilbertBasis hθ s z := by
  intro s
  filter_upwards [hact s,basis_ae hθ s] with z hz hb
  calc
    _ = ∫ u, ‖modeLp hθ s‖⁻¹ * (K (z,u)*mode θ s.1 s.2 u) ∂wedgeMeasure θ := by
      apply integral_congr_ae
      filter_upwards [basis_ae hθ s] with u hu
      rw [hu]; ring
    _ = _ := by rw [integral_const_mul,hz,hb]; ring

private theorem radial_gamma_finite : IsFiniteMeasure (gammaWeight 0) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
  simpa using gammaWeight_exp (m:=0) (t:=0) (by norm_num) (by norm_num)

private theorem angular_finite (θ : ℝ) : IsFiniteMeasure (OUProductDensity.angle θ) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩

/-- Convert a half-kernel calculation into the full mode sum, counting
spectral coincidences by the product index. -/
theorem square_eq_modeTrace {θ τ : ℝ} (hθ : 0 < θ)
    (K : PolarPoint × PolarPoint → ℝ) (hK : MemLp K 2 ((wedgeMeasure θ).prod (wedgeMeasure θ)))
    (hact : ∀ s : ℕ × ℕ, ∀ᵐ z ∂wedgeMeasure θ,
      (∫ u, K (z,u) * mode θ s.1 s.2 u ∂wedgeMeasure θ) =
        Real.exp (-(τ/2)*modeRate θ s) * mode θ s.1 s.2 z) :
    (∫ zz, K zz ^ 2 ∂(wedgeMeasure θ).prod (wedgeMeasure θ)) =
      OUSpectralSum.modeTrace (Real.pi/θ) τ := by
  let := radial_gamma_finite
  let := angular_finite θ
  have H := kernel_square_hasSum (wedgeHilbertBasis hθ) K hK
    (fun s => Real.exp (-(τ/2)*modeRate θ s)) (normalized_action hθ K _ hact)
  simp only [modeRate_half] at H
  rw [← H.tsum_eq,H.summable.tsum_prod]
  unfold OUSpectralSum.modeTrace
  apply tsum_congr
  intro k
  apply tsum_congr
  intro j
  rw [modeRate_index]
  push_cast
  congr 1
  ring

end HearingTetrahedra.CrossMoment.OUHalfStepTrace
