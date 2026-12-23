import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.Multilinear.Topology

/-!
# Spatial iterated derivatives of a joint-smooth family

A partial iterated derivative is the full iterated derivative precomposed with the spatial
inclusion. Consequently every partial derivative is jointly continuous for a joint-smooth
family. This supplies the regularity hypothesis for compactly supported Schwartz families.
-/

noncomputable section

open Function
open scoped ContDiff

namespace HearingTetrahedra.StationaryPhase

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A spatial iterated derivative is the full iterated derivative precomposed
with the inclusion of the spatial factor. -/
theorem iteratedFDeriv_spatial (f : P × E → F) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (p : P) (x : E) :
    iteratedFDeriv ℝ n (fun y => f (p, y)) x =
      (iteratedFDeriv ℝ n f (p, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ P E) := by
  have hs : ContDiff ℝ ∞ (fun z : P × E => f ((p, 0) + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have h := (ContinuousLinearMap.inr ℝ P E).iteratedFDeriv_comp_right hs x
    (i := n) (by exact WithTop.coe_le_coe.2 le_top)
  rw [iteratedFDeriv_comp_add_left] at h
  simpa [Function.comp_def] using h

/-- Every spatial iterated derivative of a joint-smooth family is jointly continuous. -/
theorem continuous_iteratedFDeriv_spatial {f : P × E → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    Continuous (fun z : P × E => iteratedFDeriv ℝ n (fun y => f (z.1, y)) z.2) := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin n => P × E) F →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => ContinuousLinearMap.inr ℝ P E)
  have h := L.continuous.comp
    (hf.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.2 le_top))
  exact h.congr fun z => (iteratedFDeriv_spatial f hf n z.1 z.2).symm

end HearingTetrahedra.StationaryPhase
