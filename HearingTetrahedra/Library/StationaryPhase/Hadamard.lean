/-
This file is adapted from openai/math, https://github.com/openai/math, file
lean/OAI/DifferentialTopology/MorseLemma.lean.
It is licensed under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
Changes: the proofs use Mathlib's Fréchet derivative instead of the smoothness interface of the
original, and `hadamard_right` with a parameter is new.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Hadamard's smooth integral formula

This is the first step of the Morse-coordinate argument. The construction is joint-smooth in all
input variables, so it can be applied to a parameterized phase. The proof uses ordinary Fréchet
derivatives instead of manifold charts.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped ContDiff

namespace HearingTetrahedra.StationaryPhase

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The derivative in the second factor of a product, as a continuous linear map. -/
private def spatialFDeriv (f : ℝ × E → F) (z : ℝ × E) : E →L[ℝ] F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ E)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Joint smoothness of the spatial Fréchet derivative. -/
private theorem contDiff_spatialFDeriv {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (spatialFDeriv f) := by
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The spatial derivative is the Fréchet derivative of the spatial slice. -/
private theorem hasFDerivAt_spatial {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (z : ℝ × E) :
    HasFDerivAt (fun x => f (z.1, x)) (spatialFDeriv f z) z.2 := by
  have hi : HasFDerivAt (fun x : E => (z.1, x))
      (ContinuousLinearMap.inr ℝ ℝ E) z.2 := hasFDerivAt_prodMk_right z.1 z.2
  exact (hf.differentiable (by simp) z).hasFDerivAt.comp z.2 hi

/-- Smoothness of an interval integral in all remaining variables. -/
private theorem contDiff_intervalIntegral
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : ℝ × X → Y} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ n (fun x => ∫ t in (0 : ℝ)..1, f (t, x)) := by
  suffices step : ∃ g : ℝ × X → X →L[ℝ] Y, ContDiff ℝ ∞ g ∧
      ∀ x, HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, f (t, y))
        (∫ t in (0 : ℝ)..1, g (t, x)) x by
    obtain ⟨g, hg, hd⟩ := step
    cases n with
    | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt)
    | succ n =>
      rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
      exact ⟨fun x => ∫ t in (0 : ℝ)..1, g (t, x),
        contDiff_intervalIntegral (X := X) (Y := X →L[ℝ] Y) (f := g) hg n, hd⟩
  refine ⟨spatialFDeriv f, contDiff_spatialFDeriv hf, fun x => ?_⟩
  let g := spatialFDeriv f
  have hgc : Continuous g := (contDiff_spatialFDeriv hf).continuous
  obtain ⟨B, hB⟩ := (isCompact_uIcc.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn
    hgc.continuousOn
  have hfc (y : X) : Continuous (fun t => f (t, y)) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => f (t, y)) (F' := fun y t => g (t, y)) (bound := fun _ => B)
    (closedBall_mem_nhds x zero_lt_one)
    (.of_forall fun y => (hfc y).aestronglyMeasurable)
    ((hfc x).intervalIntegrable _ _)
    ((hgc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (.of_forall fun t ht y hy => hB (t, y) ⟨uIoc_subset_uIcc ht, hy⟩)
    intervalIntegrable_const
    (.of_forall fun t _ y _ => hasFDerivAt_spatial hf (t, y))
termination_by n

/-- Hadamard's formula with a jointly smooth continuous-linear coefficient. -/
theorem hadamard (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ∃ g : E → E →L[ℝ] F, ContDiff ℝ ∞ g ∧ g 0 = fderiv ℝ f 0 ∧
      ∀ z, f z = f 0 + g z z := by
  let d : ℝ × E → E →L[ℝ] F := fun p => fderiv ℝ f (p.1 • p.2)
  have hd : ContDiff ℝ ∞ d :=
    (hf.fderiv_right (m := ∞) (by simp)).comp (contDiff_fst.smul contDiff_snd)
  let g : E → E →L[ℝ] F := fun z => ∫ t in (0 : ℝ)..1, d (t, z)
  have hg : ContDiff ℝ ∞ g := contDiff_infty.mpr (contDiff_intervalIntegral hd)
  refine ⟨g, hg, by simp [g, d], fun z => ?_⟩
  let w := ContinuousLinearMap.apply ℝ F z
  have hdc : Continuous (fun t => d (t, z)) :=
    hd.continuous.comp (continuous_id.prodMk continuous_const)
  have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ => f (s • z)) (w (d (t, z))) t := by
    have hs : HasDerivAt (fun s : ℝ => s • z) z t := by
      simpa using (hasDerivAt_id t).smul_const z
    exact (hf.differentiable (by simp) (t • z)).hasFDerivAt.comp_hasDerivAt t hs
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hderiv t) ((w.continuous.comp hdc).intervalIntegrable _ _)
  rw [w.intervalIntegral_comp_comm (hdc.intervalIntegrable _ _)] at hi
  have hgz : g z z = f z - f 0 := by
    simpa [g, w, d] using hi
  rw [hgz]
  abel

/-- The derivative in the right factor of an arbitrary product. -/
private def rightDeriv {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P × E → F) (z : P × E) : E →L[ℝ] F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ P E)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Joint smoothness of the right-factor derivative. -/
private theorem contDiff_rightDeriv {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × E → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rightDeriv f) := by
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The right-factor derivative is the derivative of the corresponding slice. -/
private theorem hasFDerivAt_right {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × E → F} (hf : ContDiff ℝ ∞ f) (z : P × E) :
    HasFDerivAt (fun x => f (z.1, x)) (rightDeriv f z) z.2 := by
  have hi : HasFDerivAt (fun x : E => (z.1, x))
      (ContinuousLinearMap.inr ℝ P E) z.2 := hasFDerivAt_prodMk_right z.1 z.2
  exact (hf.differentiable (by simp) z).hasFDerivAt.comp z.2 hi

/-- Hadamard's formula in the right factor, jointly smooth in both factors. -/
theorem hadamard_right {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (f : P × E → F) (hf : ContDiff ℝ ∞ f) :
    ∃ g : P × E → E →L[ℝ] F, ContDiff ℝ ∞ g ∧
      (∀ p, g (p, 0) = fderiv ℝ (fun x => f (p, x)) 0) ∧
      ∀ p x, f (p, x) = f (p, 0) + g (p, x) x := by
  let d : ℝ × (P × E) → E →L[ℝ] F := fun z => rightDeriv f (z.2.1, z.1 • z.2.2)
  have hd : ContDiff ℝ ∞ d := (contDiff_rightDeriv hf).comp
    (contDiff_snd.fst.prodMk (contDiff_fst.smul contDiff_snd.snd))
  let g : P × E → E →L[ℝ] F := fun z => ∫ t in (0 : ℝ)..1, d (t, z)
  have hg : ContDiff ℝ ∞ g := contDiff_infty.mpr (contDiff_intervalIntegral hd)
  refine ⟨g, hg, ?_, ?_⟩
  · intro p
    have hs := (hasFDerivAt_right hf (p, 0)).fderiv
    rw [hs]
    simp [g, d, rightDeriv]
  · intro p x
    let w := ContinuousLinearMap.apply ℝ F x
    have hdc : Continuous (fun t => d (t, (p, x))) :=
      hd.continuous.comp (continuous_id.prodMk continuous_const)
    have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ => f (p, s • x)) (w (d (t, (p, x)))) t := by
      have hs : HasDerivAt (fun s : ℝ => s • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      have hi : HasDerivAt (fun s : ℝ => (p, s • x)) ((0 : P), x) t :=
        (hasDerivAt_const t p).prodMk hs
      exact (hf.differentiable (by simp) (p, t • x)).hasFDerivAt.comp_hasDerivAt t hi
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => hderiv t) ((w.continuous.comp hdc).intervalIntegrable _ _)
    rw [w.intervalIntegral_comp_comm (hdc.intervalIntegrable _ _)] at hi
    have hgz : g (p, x) x = f (p, x) - f (p, 0) := by
      simpa [g, w, d] using hi
    rw [hgz]
    abel

end HearingTetrahedra.StationaryPhase
