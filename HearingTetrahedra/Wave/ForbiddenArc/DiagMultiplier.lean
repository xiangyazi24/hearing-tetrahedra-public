import HearingTetrahedra.Dirichlet.Diagonal
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Bounded complex multipliers of a Hilbert basis

The symbol is an arbitrary bounded family, not necessarily real or a function
of an eigenvalue. A Hilbert basis transports coordinate multiplication on ℓ²
to the given space. Only the last result uses any Dirichlet data.
-/

noncomputable section

open scoped ENNReal lp ComplexConjugate
open HearingTetrahedra.TetraGram TopologicalSpace

namespace HearingTetrahedra.Wave.ForbiddenArc

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded complex symbol, with its supremum norm. -/
abbrev BoundedSymbol (ι : Type*) := lp (fun _ : ι => ℂ) ⊤

/-- Bundle a bounded scalar family without choosing a bound for it. -/
def boundedSymbolOf (f : ι → ℂ) (hf : BddAbove (Set.range fun i => ‖f i‖)) :
    BoundedSymbol ι :=
  ⟨f, memℓp_infty hf⟩

private theorem scalarOpBound (F : BoundedSymbol ι) (i : ι) :
    ‖F i • ContinuousLinearMap.id ℂ ℂ‖ ≤ ‖F‖ := by
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero F i

private def onCoordinates (F : BoundedSymbol ι) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  lp.mapCLM 2 (fun i => F i • ContinuousLinearMap.id ℂ ℂ)
    (norm_nonneg F) (scalarOpBound F)

private theorem onCoordinates_bound (F : BoundedSymbol ι) :
    ‖onCoordinates F‖ ≤ ‖F‖ :=
  lp.norm_mapCLM_le 2 (fun i => F i • ContinuousLinearMap.id ℂ ℂ)
    (norm_nonneg F) (scalarOpBound F)

/-- Transport pointwise multiplication by a bounded symbol through the basis. -/
def diagMultiplier (B : HilbertBasis ι ℂ H) (F : BoundedSymbol ι) : H →L[ℂ] H :=
  B.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((onCoordinates F).comp B.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The coefficient of the image is the symbol times the input coefficient. -/
@[simp] theorem repr_diagMultiplier (B : HilbertBasis ι ℂ H) (F : BoundedSymbol ι)
    (x : H) (i : ι) : B.repr (diagMultiplier B F x) i = F i * B.repr x i := by
  change B.repr (B.repr.symm (onCoordinates F (B.repr x))) i = _
  rw [B.repr.apply_symm_apply]; rfl

/-- The operator norm is bounded by the supremum of the coefficient norms. -/
theorem norm_diagMultiplier_le (B : HilbertBasis ι ℂ H) (F : BoundedSymbol ι) :
    ‖diagMultiplier B F‖ ≤ ⨆ i, ‖F i‖ := by
  change ‖diagMultiplier B F‖ ≤ ‖F‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
  intro x
  change ‖B.repr.symm (onCoordinates F (B.repr x))‖ ≤ ‖F‖ * ‖x‖
  rw [B.repr.symm.norm_map]
  simpa only [B.repr.norm_map] using
    (onCoordinates F).le_of_opNorm_le (onCoordinates_bound F) (B.repr x)

/-- The constant one symbol gives the identity. -/
@[simp] theorem diagMultiplier_one (B : HilbertBasis ι ℂ H) :
    diagMultiplier B 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply B.repr.injective
  apply lp.ext
  funext i
  change B.repr (diagMultiplier B 1 x) i = B.repr x i
  rw [repr_diagMultiplier]
  exact one_mul _

end HearingTetrahedra.Wave.ForbiddenArc
