import HearingTetrahedra.Wave.LocalModel.HankelWedge

/-! # The polar measure of the strict wedge sector -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace HearingTetrahedra.Wave.LocalModel

/-- The strict planar aperture of the standard wedge. -/
def hankelSector (β : ℝ) : Set ℂ := {z | Complex.arg z ∈ Ioo 0 β}

/-- The measured sector uses the radial Jacobian, with no angular or
dummy-coordinate normalization in the physical measure. -/
theorem lintegral_hankelSector {β : ℝ} (hβ : β < Real.pi) (f : ℂ → ℝ≥0∞) :
    (∫⁻ z in hankelSector β, f z) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo 0 β,
        ENNReal.ofReal p.1 * f (Complex.polarCoord.symm p) := by
  let B : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 β
  let T : Set (ℝ × ℝ) := Complex.polarCoord.target
  let g := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (Complex.polarCoord.symm p)
  have hB : MeasurableSet B := measurableSet_Ioi.prod measurableSet_Ioo
  have hT : MeasurableSet T := Complex.polarCoord.open_target.measurableSet
  have hS : MeasurableSet (hankelSector β) :=
    Complex.measurable_arg measurableSet_Ioo
  have hBT : B ⊆ T := by
    rw [show T = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from Complex.polarCoord_target]
    intro p hp
    refine ⟨hp.1, ?_, hp.2.2.trans hβ⟩
    exact (neg_lt_zero.mpr Real.pi_pos).trans hp.2.1
  have he (p : ℝ × ℝ) (hp : p ∈ T) :
      ENNReal.ofReal p.1 * (hankelSector β).indicator f (Complex.polarCoord.symm p) =
        B.indicator g p := by
    have ha : Complex.arg (Complex.polarCoord.symm p) = p.2 := by
      have H := Complex.polarCoord.right_inv hp
      rw [Complex.polarCoord_apply] at H
      exact congrArg Prod.snd H
    have hpos : 0 < p.1 := by
      rw [show T = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from Complex.polarCoord_target] at hp
      exact hp.1
    by_cases hc : p.2 ∈ Ioo 0 β
    · rw [indicator_of_mem (show Complex.polarCoord.symm p ∈ hankelSector β from by
          simpa only [hankelSector, mem_ofPred_eq, ha] using hc),
        indicator_of_mem (show p ∈ B from ⟨hpos, hc⟩)]
    · rw [indicator_of_notMem (show Complex.polarCoord.symm p ∉ hankelSector β from by
          simpa only [hankelSector, mem_ofPred_eq, ha] using hc),
        indicator_of_notMem (show p ∉ B from fun hb => hc hb.2), mul_zero]
  calc
    _ = ∫⁻ z, (hankelSector β).indicator f z := (lintegral_indicator hS _).symm
    _ = ∫⁻ p in T,
        ENNReal.ofReal p.1 * (hankelSector β).indicator f (Complex.polarCoord.symm p) := by
      have hTT : polarCoord.target = T :=
        polarCoord_target.trans Complex.polarCoord_target.symm
      rw [← hTT]
      simpa only [smul_eq_mul] using
        (Complex.lintegral_comp_polarCoord_symm ((hankelSector β).indicator f)).symm
    _ = ∫⁻ p in T, B.indicator g p := setLIntegral_congr_fun hT he
    _ = ∫⁻ p in B, g p := by
      rw [lintegral_indicator hB, Measure.restrict_restrict_of_subset hBT]

end HearingTetrahedra.Wave.LocalModel
