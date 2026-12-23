import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration of a smooth weight over one real variable

The integral of a smooth compactly supported function over one real variable is again
smooth and compactly supported. A product of an integrable kernel, a compactly supported
continuous weight and a bounded oscillation is integrable.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Convolution

namespace HearingTetrahedra.Wave.ImageEvaluation

/-- Integration over one real variable keeps smoothness of compactly supported functions. -/
theorem contDiff_fiberIntegral {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ContDiff ℝ ∞ fun p => ∫ t, F (p, t) := by
  let k : Set ℝ := (fun q : P × ℝ => -q.2) '' tsupport F
  have hk : IsCompact k := hc.isCompact.image (by fun_prop)
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  have h := contDiffOn_convolution_right_with_param_comp (μ := (volume : Measure ℝ))
    (f := fun _ : ℝ => (1 : ℂ)) (n := (⊤ : ℕ∞)) L (s := (univ : Set P)) (v := fun _ => (0 : ℝ))
    contDiffOn_const (g := fun p t => F (p, -t)) isOpen_univ hk (fun p x _ hx => by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hx ⟨(p, -x), h, neg_neg x⟩) continuous_const.locallyIntegrable
    (hF.comp (g := F) (f := fun q : P × ℝ => (q.1, -q.2))
      (contDiff_fst.prodMk (ContDiff.neg contDiff_snd))).contDiffOn
  rw [contDiffOn_univ] at h
  convert h using 2 with p
  simp [convolution, L]

/-- Integration over one real variable keeps compactness of the support. -/
theorem hasCompactSupport_fiberIntegral {P : Type*} [TopologicalSpace P] [T2Space P]
    {F : P × ℝ → ℂ} (hc : HasCompactSupport F) : HasCompactSupport fun p => ∫ t, F (p, t) := by
  refine HasCompactSupport.intro (hc.isCompact.image continuous_fst) fun p hp => ?_
  have h (t : ℝ) : F (p, t) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hp ⟨_, h, rfl⟩
  simp [h]

/-- An integrable kernel in one variable, a compactly supported continuous weight in both
variables and a continuous function of modulus one in the other variable have an integrable
product. -/
theorem integrable_weight_kernel {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] {μ : Measure X} [SFinite μ]
    [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] [T2Space V]
    [SecondCountableTopology V] {ν : Measure V} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {w : X × V → ℂ} (hw : Continuous w) (hc : HasCompactSupport w) {K : X → ℂ}
    (hK : Integrable K μ) {φ : V → ℂ} (hφ : Continuous φ) (h1 : ∀ s, ‖φ s‖ = 1) :
    Integrable (fun z : X × V => w z * (K z.1 * φ z.2)) (μ.prod ν) := by
  obtain ⟨M, hb⟩ := hc.exists_bound_of_continuous hw
  let S : Set V := Prod.snd '' tsupport w
  have hS : IsCompact S := hc.isCompact.image continuous_snd
  have hi : Integrable (S.indicator (fun _ => (1 : ℂ))) ν :=
    (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
  have hH := hK.mul_prod hi
  apply (hH.norm.const_mul M).mono'
  · exact hw.aestronglyMeasurable.mul (hK.aestronglyMeasurable.comp_fst.mul
      (hφ.comp continuous_snd).aestronglyMeasurable)
  · refine .of_forall fun z => ?_
    by_cases hz : z.2 ∈ S
    · rw [indicator_of_mem hz, mul_one, norm_mul, norm_mul, h1, mul_one]
      exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)
    · have h0 : w z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz ⟨z, h, rfl⟩
      rw [h0, zero_mul, norm_zero, indicator_of_notMem hz]
      simp

end HearingTetrahedra.Wave.ImageEvaluation
