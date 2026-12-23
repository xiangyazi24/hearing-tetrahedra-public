import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Fibers of a parameter-preserving product chart

A local homeomorphism on a product which fixes the parameter restricts to a local homeomorphism
on every spatial fiber. Its inverse is the corresponding slice of the product inverse. These are
the charts used for the Jacobian transport.
-/

noncomputable section

open Set Function Topology

namespace HearingTetrahedra.StationaryPhase

variable {P E Y : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The spatial fiber of a parameter-preserving product chart. -/
def fiberChart (c : OpenPartialHomeomorph (P × E) (P × Y))
    (hc : ∀ z ∈ c.source, (c z).1 = z.1) (p : P) : OpenPartialHomeomorph E Y where
  source := {x | (p, x) ∈ c.source}
  target := {y | (p, y) ∈ c.target}
  toFun x := (c (p, x)).2
  invFun y := (c.symm (p, y)).2
  map_source' := by
    intro x hx
    have ht := c.map_source hx
    have he : c (p, x) = (p, (c (p, x)).2) := Prod.ext (hc _ hx) rfl
    change (p, (c (p, x)).2) ∈ c.target
    rwa [← he]
  map_target' := by
    intro y hy
    have hs := c.map_target hy
    have hi := c.right_inv hy
    have hf : (c.symm (p, y)).1 = p := by
      have h := hc _ hs
      rw [hi] at h
      exact h.symm
    have he : c.symm (p, y) = (p, (c.symm (p, y)).2) := Prod.ext hf rfl
    change (p, (c.symm (p, y)).2) ∈ c.source
    rwa [← he]
  left_inv' := by
    intro x hx
    have hi := c.left_inv hx
    have he : c (p, x) = (p, (c (p, x)).2) := Prod.ext (hc _ hx) rfl
    rw [he] at hi
    exact congrArg Prod.snd hi
  right_inv' := by
    intro y hy
    have hs := c.map_target hy
    have hi := c.right_inv hy
    have hf : (c.symm (p, y)).1 = p := by
      have h := hc _ hs
      rw [hi] at h
      exact h.symm
    have he : c.symm (p, y) = (p, (c.symm (p, y)).2) := Prod.ext hf rfl
    rw [he] at hi
    exact congrArg Prod.snd hi
  open_source := c.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := c.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := continuous_snd.comp_continuousOn
    (c.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => hx))
  continuousOn_invFun := continuous_snd.comp_continuousOn
    (c.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => hy))

/-- A joint derivative of the spatial inverse slice is a derivative of the
inverse fiber chart. -/
theorem hasFDerivAt_fiberChart_symm {c : OpenPartialHomeomorph (P × E) (P × Y)}
    {hc : ∀ z ∈ c.source, (c z).1 = z.1} {D : P × Y → Y →L[ℝ] E}
    (hD : ∀ z ∈ c.target, HasFDerivAt (fun y : Y => (c.symm (z.1, y)).2) (D z) z.2)
    {p : P} {y : Y} (hy : y ∈ (fiberChart c hc p).target) :
    HasFDerivAt (fiberChart c hc p).symm (D (p, y)) y := by
  exact hD (p, y) hy

end HearingTetrahedra.StationaryPhase
