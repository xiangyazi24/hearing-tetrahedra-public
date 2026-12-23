import HearingTetrahedra.Wave.LocalModel.HankelUnitary
import HearingTetrahedra.Wave.PeriodicTrace.WaveModels
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Radial, angular and axial separation for the wedge modes -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.WedgeFront

namespace HearingTetrahedra.Wave.LocalModel

/-- A standard wedge point in radial, signed angular and axial coordinates. -/
def radialPoint (r θ z : ℝ) : Point :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z]

/-- Standard spectral coordinates; the third coordinate has total mass one
under its eventual dummy interval measure. -/
def radialIndex (ρ ζ t : ℝ) (j : ℕ) : ModeIndex :=
  (WithLp.toLp 2 ![ρ, ζ, t], j)

private theorem radialPoint_plane (r θ z : ℝ) :
    planePart (radialPoint r θ z) = Complex.polarCoord.symm (r, θ) := by
  rw [Complex.polarCoord_symm_apply]
  unfold planePart radialPoint
  simp [Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- The polar wedge chart has the stated radius and signed angle throughout
the strict aperture. -/
theorem radialPoint_geometry {β r θ z : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 β)
    (hβ : β < Real.pi) :
    ‖planePart (radialPoint r θ z)‖ = r ∧
    Complex.arg (planePart (radialPoint r θ z)) = θ ∧
    radialPoint r θ z ∈ wedgeSet β := by
  have hm : θ ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hθ.1, Real.pi_pos], (hθ.2.trans hβ).le⟩
  have harg : Complex.arg (planePart (radialPoint r θ z)) = θ := by
    rw [radialPoint_plane, Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I hr hm
  refine ⟨?_,harg,?_⟩
  · rw [radialPoint_plane, Complex.norm_polarCoord_symm, abs_of_pos hr]
  · change Complex.arg (planePart (radialPoint r θ z)) ∈ Ioo 0 β
    rwa [harg]

/-- The normalized angular mode in the sine convention of WaveModels. -/
def normalizedWedgeSine (β : ℝ) (j : ℕ) (θ : ℝ) : ℝ :=
  Real.sqrt (2 / β) * Real.sin ((j + 1) * (Real.pi / β) * θ)

/-- Separation of the wedge mode. The axial Fourier factor carries exactly
one factor `1 / sqrt(2π)`. -/
theorem wedgeMode_radialPoint {β r θ z ρ ζ t : ℝ} {j : ℕ}
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 β) (hβ : β < Real.pi) (hρ : 0 < ρ) :
    wedgeMode β (radialIndex ρ ζ t j) (radialPoint r θ z) =
      ((normalizedWedgeSine β j θ : ℝ) : ℂ) *
      (besselJ ((j + 1) * (Real.pi / β)) (ρ * r) : ℂ) *
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        Complex.exp (Complex.I * ((ζ * z : ℝ) : ℂ))) := by
  obtain ⟨hn, ha, hm⟩ := radialPoint_geometry (z := z) hr hθ hβ
  have hx : radialPoint r θ z 2 = z := by simp [radialPoint]
  rw [wedgeMode, indicator_of_mem hm]
  unfold wedgeFactor
  rw [hn, ha, hx]
  simp [radialIndex, normalizedWedgeSine, abs_of_pos hρ]
  ring

/-- Separation for the cut wedge. The axial factor uses the half-line
normalization `sqrt(2/π)`, not a full-line factor or a second copy of it. -/
theorem edgeProductMode_radialPoint {β r θ z ρ ζ t : ℝ} {j : ℕ}
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 β) (hβ : β < Real.pi) (hz : 0 < z) (hρ : 0 < ρ) :
    edgeProductMode β (radialIndex ρ ζ t j) (radialPoint r θ z) =
      ((normalizedWedgeSine β j θ : ℝ) : ℂ) *
      (besselJ ((j + 1) * (Real.pi / β)) (ρ * r) : ℂ) *
      ((Real.sqrt (2 / Real.pi) * Real.sin (ζ * z) : ℝ) : ℂ) := by
  obtain ⟨hn, ha, hm⟩ := radialPoint_geometry (z := z) hr hθ hβ
  have he : radialPoint r θ z ∈ edgeProductSet β :=
    ⟨hm, by simpa [radialPoint, PiLp.toLp_apply] using hz⟩
  have hx : radialPoint r θ z 2 = z := by simp [radialPoint]
  rw [edgeProductMode, indicator_of_mem he]
  unfold wedgeFactor
  rw [hn, ha, hx]
  simp [radialIndex, normalizedWedgeSine, abs_of_pos hρ]
  ring

section Parseval

variable {R Z A L S : Type*}
  [MeasurableSpace R] [MeasurableSpace Z] [MeasurableSpace A]
  [MeasurableSpace L] [MeasurableSpace S]
variable {μr : Measure R} {μz : Measure Z} {μa : Measure A}
  {μl : Measure L} {μs : Measure S}
variable [SFinite μr] [SFinite μz] [SFinite μl]

/-- Tonelli assembly of the three slice Parseval equalities. The
dependent radial order is allowed to vary with the sine index; no uniform
estimate in that order is required. The same statement accepts either
axial Fourier or axial sine service. -/
theorem wedge_parseval_from_slices
    (input : Z → R → A → ENNReal)
    (angular : ℕ → Z → R → ENNReal)
    (radial : ℕ → L → Z → ENNReal)
    (axial : ℕ → L → S → ENNReal)
    (hAm : ∀ j, Measurable (Function.uncurry (angular j)))
    (hRm : ∀ j, Measurable (Function.uncurry (radial j)))
    (hA : ∀ z r, (∑' j, angular j z r) = ∫⁻ θ, input z r θ ∂μa)
    (hR : ∀ j z, (∫⁻ ρ, radial j ρ z ∂μl) = ∫⁻ r, angular j z r ∂μr)
    (hZ : ∀ j ρ, (∫⁻ ζ, axial j ρ ζ ∂μs) = ∫⁻ z, radial j ρ z ∂μz) :
    (∑' j, ∫⁻ ρ, ∫⁻ ζ, axial j ρ ζ ∂μs ∂μl) =
      ∫⁻ z, ∫⁻ r, ∫⁻ θ, input z r θ ∂μa ∂μr ∂μz := by
  have hz (j : ℕ) : Measurable (fun z => ∫⁻ r, angular j z r ∂μr) :=
    (hAm j).lintegral_prod_right'
  have hr (j : ℕ) (z : Z) : AEMeasurable (angular j z) μr :=
    ((hAm j).comp (measurable_const.prodMk measurable_id)).aemeasurable
  calc
    _ = ∑' j, ∫⁻ ρ, ∫⁻ z, radial j ρ z ∂μz ∂μl := by
      apply tsum_congr
      intro j
      exact lintegral_congr (hZ j)
    _ = ∑' j, ∫⁻ z, ∫⁻ ρ, radial j ρ z ∂μl ∂μz := by
      apply tsum_congr
      intro j
      exact lintegral_lintegral_swap (hRm j).aemeasurable
    _ = ∑' j, ∫⁻ z, ∫⁻ r, angular j z r ∂μr ∂μz := by
      apply tsum_congr
      intro j
      exact lintegral_congr (hR j)
    _ = ∫⁻ z, ∑' j, ∫⁻ r, angular j z r ∂μr ∂μz :=
      (lintegral_tsum (fun j => (hz j).aemeasurable)).symm
    _ = ∫⁻ z, ∫⁻ r, ∑' j, angular j z r ∂μr ∂μz := by
      apply lintegral_congr
      intro z
      exact (lintegral_tsum (fun j => hr j z)).symm
    _ = _ := lintegral_congr (fun z => lintegral_congr (hA z))

end Parseval

end HearingTetrahedra.Wave.LocalModel
