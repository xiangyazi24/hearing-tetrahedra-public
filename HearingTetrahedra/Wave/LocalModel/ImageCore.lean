import HearingTetrahedra.Dirichlet.FriedrichsEnergy
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Affine

/-! # Signed extension of Dirichlet test functions

Test functions are already ambient zero extensions. The signed difference therefore requires no
smooth gluing across the mirror. We distinguish the full open set from the open chamber, and use
the affine linear part, not the full affine map, for jets.
-/

noncomputable section

namespace HearingTetrahedra.Dirichlet.ImageCore
open TetraGram MeasureTheory Set TopologicalSpace
open scoped Distributions ContDiff InnerProductSpace Topology

variable {U W : Opens Point}

/-- An affine isometry is its linear part followed by translation. -/
private theorem affine_formula (r : Point ≃ᵃⁱ[ℝ] Point) (x : Point) :
    r x = r.linearIsometryEquiv x + r 0 := by
  simpa using r.map_vadd (0 : Point) x

/-- An affine isometry is smooth. -/
private theorem affine_smooth (r : Point ≃ᵃⁱ[ℝ] Point) : ContDiff ℝ ∞ r := by
  have he : (fun x => r.linearIsometryEquiv x + r 0) = r :=
    funext fun x => (affine_formula r x).symm
  rw [← he]
  exact r.linearIsometryEquiv.contDiff.add contDiff_const

/-- Pull a compactly supported scalar test back through an affine isometry. Only
the pullback of its support, rather than the whole ambient space, must lie in W. -/
def pullTest (r : Point ≃ᵃⁱ[ℝ] Point) (h : r ⁻¹' (U : Set Point) ⊆ W) :
    𝓓(U, ℂ) →ₗ[ℂ] 𝓓(W, ℂ) where
  toFun f := {
    toFun := (f : Point → ℂ) ∘ r
    contDiff' := f.contDiff.comp (affine_smooth r)
    hasCompactSupport' := f.hasCompactSupport.comp_homeomorph r.toHomeomorph
    tsupport_subset' := (tsupport_comp_subset_preimage (f : Point → ℂ) r.continuous).trans
      ((preimage_mono f.tsupport_subset).trans h) }
  map_add' _ _ := TestFunction.ext (fun _ => rfl)
  map_smul' _ _ := TestFunction.ext (fun _ => rfl)

end HearingTetrahedra.Dirichlet.ImageCore
