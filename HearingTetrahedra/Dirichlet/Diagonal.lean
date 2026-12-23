import HearingTetrahedra.Dirichlet.Eigenbasis
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Diagonal operators in a Dirichlet eigenbasis

Bounded scalar sequences act diagonally on square-summable coordinates. Pulling this action back
through a Dirichlet eigenbasis gives the functional calculus used for the resolvent and heat
semigroup. The diagonal trace is the sum of the corresponding scalar multipliers.
-/

noncomputable section
namespace HearingTetrahedra.Dirichlet

open TetraGram MeasureTheory Set TopologicalSpace Filter Module End
open scoped Distributions ContDiff Topology InnerProductSpace BigOperators NNReal ENNReal lp

/-- A bounded diagonal multiplier acting on square-summable complex sequences. -/
def diagonalSequence (a : ℕ → ℂ) (C : ℝ≥0) (hC : ∀ n, ‖a n‖ ≤ C)
    (x : ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) where
  val := fun n => a n * x n
  property := by
    apply Memℓp.mono' ((lp.memℓp x).const_smul (C : ℝ))
    intro n
    change ‖a n * x n‖ ≤ ‖(C : ℝ) • x n‖
    rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg C.coe_nonneg]
    exact mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)

/-- The linear map induced by a bounded diagonal multiplier. -/
def diagonalLinearMap (a : ℕ → ℂ) (C : ℝ≥0) (hC : ∀ n, ‖a n‖ ≤ C) :
    ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ) where
  toFun := diagonalSequence a C hC
  map_add' x y := by
    ext n
    change a n * (x n + y n) = a n * x n + a n * y n
    ring
  map_smul' c x := by
    ext n
    change a n * (c • x n) = c • (a n * x n)
    simp [mul_left_comm]

/-- A bounded diagonal multiplier as a continuous linear operator. -/
def diagonalMap (a : ℕ → ℂ) (C : ℝ≥0) (hC : ∀ n, ‖a n‖ ≤ C) :
    ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  (diagonalLinearMap a C hC).mkContinuous (C : ℝ) (fun x => by
    calc
      ‖diagonalSequence a C hC x‖ ≤ ‖(C : ℝ) • x‖ := by
        apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        intro n
        change ‖a n * x n‖ ≤ ‖(C : ℝ) • x n‖
        rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg C.coe_nonneg]
        exact mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)
      _ = (C : ℝ) * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg C.coe_nonneg])

/-- The diagonal operator acts coordinatewise. -/
@[simp] theorem diagonalMap_apply (a : ℕ → ℂ) (C : ℝ≥0) (hC : ∀ n, ‖a n‖ ≤ C)
    (x : ℓ²(ℕ, ℂ)) (n : ℕ) : diagonalMap a C hC x n = a n * x n := rfl

/-- A coordinate basis vector is an eigenvector of the diagonal operator. -/
theorem diagonalMap_single (a : ℕ → ℂ) (C : ℝ≥0) (hC : ∀ n, ‖a n‖ ≤ C) (n : ℕ) :
    diagonalMap a C hC (lp.single 2 n (1 : ℂ)) = a n • lp.single 2 n (1 : ℂ) := by
  classical
  ext j
  by_cases hj : j = n
  · subst j
    simp
  · simp [lp.single_apply, hj]

/-- The real bound on a spectral function also bounds its complex eigenvalue multipliers. -/
theorem spectralBound {U : Opens Point} (B : DirichletEigenbasis U) (f : ℝ → ℝ)
    (C : ℝ≥0) (hC : ∀ n, ‖f (B.value n)‖ ≤ C) (n : ℕ) :
    ‖(f (B.value n) : ℂ)‖ ≤ C := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hC n

/-- A bounded real function of the Dirichlet eigenvalues, as an operator on physical L². -/
def spectralFunction {U : Opens Point} (B : DirichletEigenbasis U) (f : ℝ → ℝ)
    (C : ℝ≥0) (hC : ∀ n, ‖f (B.value n)‖ ≤ C) : Physical U →L[ℂ] Physical U :=
  B.basis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((diagonalMap (fun n => (f (B.value n) : ℂ)) C (spectralBound B f C hC)).comp
      B.basis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Every eigenbasis vector is an eigenvector of its spectral function. -/
theorem spectralFunction_apply_basis {U : Opens Point} (B : DirichletEigenbasis U) (f : ℝ → ℝ)
    (C : ℝ≥0) (hC : ∀ n, ‖f (B.value n)‖ ≤ C) (n : ℕ) :
    spectralFunction B f C hC (B.basis n) = (f (B.value n) : ℂ) • B.basis n := by
  change B.basis.repr.symm
    (diagonalMap (fun n => (f (B.value n) : ℂ)) C (spectralBound B f C hC)
      (B.basis.repr (B.basis n))) = _
  rw [B.basis.repr_self, diagonalMap_single, map_smul, B.basis.repr_symm_single]

/-- The trace of an operator read on the eigenbasis. -/
def basisTrace {U : Opens Point} (B : DirichletEigenbasis U)
    (T : Physical U →L[ℂ] Physical U) : ℂ :=
  ∑' n, inner ℂ (B.basis n) (T (B.basis n))

/-- The trace of a spectral function is the sum of its eigenvalue multipliers. -/
theorem basisTrace_spectralFunction {U : Opens Point} (B : DirichletEigenbasis U) (f : ℝ → ℝ)
    (C : ℝ≥0) (hC : ∀ n, ‖f (B.value n)‖ ≤ C) :
    basisTrace B (spectralFunction B f C hC) = ∑' n, (f (B.value n) : ℂ) := by
  unfold basisTrace
  apply tsum_congr
  intro n
  rw [spectralFunction_apply_basis]
  change (innerSL ℂ (B.basis n)) ((f (B.value n) : ℂ) • B.basis n) = _
  have hb : inner ℂ (B.basis n) (B.basis n) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, B.basis.orthonormal.norm_eq_one]
    simp
  rw [map_smul, innerSL_apply_apply, hb]
  simp

end HearingTetrahedra.Dirichlet
