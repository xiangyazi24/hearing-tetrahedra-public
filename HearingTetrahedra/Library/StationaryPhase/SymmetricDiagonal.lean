import HearingTetrahedra.Library.StationaryPhase.MorseLemma
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Diagonal coordinates for a symmetric nondegenerate form

The Riesz representation turns a continuous bilinear form into a symmetric operator. Its
spectral basis supplies the diagonal coordinates required by the Morse normal form.
Nondegeneracy of the form implies that every diagonal coefficient is nonzero.
-/

noncomputable section

open Function
open scoped InnerProductSpace BigOperators

namespace HearingTetrahedra.StationaryPhase

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The operator whose inner product represents a continuous bilinear form. -/
def rieszOperator (H : Bilinear E) : E →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap ∘L H

/-- The Riesz operator represents the bilinear form. -/
theorem rieszOperator_apply (H : Bilinear E) (x y : E) :
    ⟪rieszOperator H x, y⟫_ℝ = H x y := by
  exact InnerProductSpace.toDual_symm_apply

/-- A symmetric nondegenerate form is diagonal with nonzero entries in an
orthonormal eigenvector basis. -/
theorem exists_diagonal_form (H : Bilinear E) (hs : ∀ u v, H u v = H v u)
    (hi : H.IsInvertible) :
    ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      ∃ d : Fin (Module.finrank ℝ E) → ℝ, (∀ i, d i ≠ 0) ∧
      ∀ x y, H x y = ∑ i, d i * e x i * e y i := by
  let A := rieszOperator H
  have hS : A.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ
    rw [rieszOperator_apply, real_inner_comm, rieszOperator_apply, hs]
  let b := hS.eigenvectorBasis (n := Module.finrank ℝ E) rfl
  let d := hS.eigenvalues (n := Module.finrank ℝ E) rfl
  have hd (i : Fin (Module.finrank ℝ E)) : d i ≠ 0 := by
    intro hdi
    apply b.orthonormal.ne_zero i
    apply hi.injective
    ext y
    rw [← rieszOperator_apply H (b i) y]
    change ⟪A (b i), y⟫_ℝ = (H 0) y
    rw [show A (b i) = d i • b i from hS.apply_eigenvectorBasis rfl i, hdi]
    simp [A, b]
  refine ⟨b.repr.toContinuousLinearEquiv, d, hd, ?_⟩
  intro x y
  calc
    H x y = ⟪A x, y⟫_ℝ := (rieszOperator_apply H x y).symm
    _ = ∑ i, ⟪A x, b i⟫_ℝ * ⟪b i, y⟫_ℝ := (b.sum_inner_mul_inner (A x) y).symm
    _ = ∑ i, d i * b.repr x i * b.repr y i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show ⟪A x, b i⟫_ℝ = ⟪x, A (b i)⟫_ℝ from hS x (b i),
        show A (b i) = d i • b i from hS.apply_eigenvectorBasis rfl i, inner_smul_right]
      have hx : ⟪x, b i⟫_ℝ = b.repr x i := by
        rw [real_inner_comm, b.repr_apply_apply]
      have hy : ⟪b i, y⟫_ℝ = b.repr y i := (b.repr_apply_apply y i).symm
      rw [hx, hy]

end HearingTetrahedra.StationaryPhase
