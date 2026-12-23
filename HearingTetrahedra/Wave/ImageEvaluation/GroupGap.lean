import HearingTetrahedra.Wave.LocalModel.EigenRepresentation
import HearingTetrahedra.Wave.LocalModel.SignedImages

/-!
# Gaps with the odd waves of a finite group

A finite signed group of isometries whose chamber agrees with the tetrahedron in an open set gives
a model for the waves of a short gap. Its modes are signed sums of plane waves. They are regular,
and their wave cosines agree with those of the tetrahedron as long as the waves stay in the set.
-/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel

namespace HearingTetrahedra.Wave.ImageEvaluation

/-- The modes of a signed group placed by an isometry. -/
def placedGap (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point) : GapModes where
  measure := planeMeasure
  sigmaFinite := (groupGap I).sigmaFinite
  mode a x := groupMode I a.1 (e x)
  frequency := planeFrequency
  measurable_mode := (groupGap I).measurable_mode.comp
    (measurable_fst.prodMk (e.continuous.measurable.comp measurable_snd))
  measurable_frequency := (groupGap I).measurable_frequency
  frequency_nonneg := (groupGap I).frequency_nonneg

/-- The placed modes represent the Dirichlet form of the placed chamber. -/
theorem represents_placedGap {I : ImageGroup} {U : Opens Point} (h : IsChamber I U)
    (e : Point ≃ᵃⁱ[ℝ] Point) {U' : Opens Point} (hU : (U' : Set Point) = e ⁻¹' U) :
    Represents (placedGap I e) U' :=
  (represents_groupGap h).moved e hU rfl rfl fun _ _ => rfl

private theorem norm_groupMode_le (I : ImageGroup) (ξ x : Point) : ‖groupMode I ξ x‖ ≤
    ‖((Real.sqrt (Fintype.card I.Element) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ)‖ *
      ∑ g, ‖(((I.sign g : ℤˣ) : ℤ) : ℂ)‖ := by
  rw [groupMode]
  refine (norm_indicator_le_norm_self _ _).trans ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq
    (Finset.sum_congr rfl fun g _ => ?_))) (norm_nonneg _)
  rw [norm_mul, planeWave, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The placed modes are regular. -/
theorem regular_placedGap {I : ImageGroup} {U : Opens Point} (h : IsChamber I U)
    (e : Point ≃ᵃⁱ[ℝ] Point) : (placedGap I e).Regular := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ ξ x, ‖groupMode I ξ x‖ ≤ D := ⟨_, norm_groupMode_le I⟩
  have hsq (a : ModeIndex) (x : Point) : ‖(placedGap I e).mode a x‖ ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hD a.1 (e x)) 2
  have hball (R : ℝ) : volume (Metric.closedBall (0 : Point) R) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have hloc (a R) : IntegrableOn (fun x => ‖(placedGap I e).mode a x‖ ^ 2)
      (Metric.closedBall (0 : Point) R) := by
    apply Integrable.mono' (integrableOn_const (C := D ^ 2) (hball R))
    · exact (((placedGap I e).measurable_apply a).norm.pow_const 2).aestronglyMeasurable
    · exact .of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hsq a x
  refine ⟨hloc, fun R => ?_, (represents_placedGap h e
    (U' := ⟨e ⁻¹' U, U.isOpen.preimage e.continuous⟩) rfl).bessel⟩
  change Integrable (fun a => (placedGap I e).mass R a *
    ((1 + planeFrequency a ^ 2) ^ 3)⁻¹) planeMeasure
  have h1 : Integrable (fun a : ModeIndex =>
      (D ^ 2 * volume.real (Metric.closedBall (0 : Point) R)) *
      ((1 + planeFrequency a ^ 2) ^ 3)⁻¹) planeMeasure :=
    (Integrable.comp_fst integrable_sixth_decay (Measure.dirac (0 : ℕ))).const_mul _
  apply h1.mono'
  · have hm : Measurable ((placedGap I e).mass R) := by
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right
        (f := fun a x => ‖(placedGap I e).mode a x‖ ^ 2)
      exact ((placedGap I e).measurable_mode.norm.pow_const 2).stronglyMeasurable
    have hf : Measurable planeFrequency := (continuous_norm.comp continuous_fst).measurable
    exact (hm.mul (((hf.pow_const 2).const_add 1).pow_const 3).inv).aestronglyMeasurable
  · refine .of_forall fun a => ?_
    rw [Real.norm_of_nonneg (mul_nonneg ((placedGap I e).mass_nonneg R a) (by positivity))]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ∫ x in Metric.closedBall (0 : Point) R, D ^ 2 :=
        integral_mono (hloc a R) (integrableOn_const (hball R)) (hsq a)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- Waves of the tetrahedron and of a signed group agree while they stay in a set in which the
tetrahedron agrees with the placed chamber. -/
theorem sameWaves_placedGap {v : Fin 4 → Point}
    (B : DirichletEigenbasis (tetrahedronInterior v)) {I : ImageGroup} {U : Opens Point}
    (h : IsChamber I U) (e : Point ≃ᵃⁱ[ℝ] Point) {O C : Set Point} (hO : IsOpen O)
    (hU : (tetrahedronInterior v : Set Point) ∩ O = e ⁻¹' I.chamber ∩ O) (hC : IsCompact C)
    {r : ℝ} (hr : 0 ≤ r) (hCO : Metric.cthickening r C ⊆ O) :
    SameWaves (eigenGap B) (placedGap I e) C r := by
  rw [h.chamber] at hU
  exact sameWaves_of_represents (U' := ⟨e ⁻¹' U, U.isOpen.preimage e.continuous⟩)
    (represents_eigenGap B (isBounded_tetrahedronInterior v)) (represents_placedGap h e rfl) hO hU
    hC hr hCO

/-- Free space is the chamber of the trivial group. -/
theorem isChamber_free : IsChamber WaveModel.free.images ⊤ where
  chamber := rfl
  unique_image := ae_of_all _ fun _ => ⟨(), fun _ => ⟨fun _ => rfl, fun _ => mem_univ _⟩⟩
  mirror x _ hx := absurd (mem_univ x) hx

end HearingTetrahedra.Wave.ImageEvaluation
