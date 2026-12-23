import HearingTetrahedra.Wave.LocalModel.EigenRepresentation
import HearingTetrahedra.Wave.ForbiddenArc.DiagMultiplier
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # The cosine of a Dirichlet eigenbasis on the energy space

The eigenfunctions, divided by their frequencies, are a Hilbert basis of the energy
space. The wave cosine acts diagonally there. Its pairings with elements of the energy
space are twice differentiable in time, and the second derivative is minus the
Dirichlet form. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel
open ForbiddenArc

section Series

variable {ω : ℕ → ℝ} {a : ℕ → ℂ}

/-- The first derivative of a cosine series with summable second moments. -/
theorem hasDerivAt_cosSeries (hω : ∀ n, 0 ≤ ω n) (ha : Summable fun n => ‖a n‖)
    (ha2 : Summable fun n => ω n ^ 2 * ‖a n‖) (t : ℝ) :
    HasDerivAt (fun t => ∑' n, (Real.cos (ω n * t) : ℂ) * a n)
      (∑' n, (-(ω n * Real.sin (ω n * t)) : ℝ) * a n) t := by
  refine hasDerivAt_tsum (u := fun n => ‖a n‖ + ω n ^ 2 * ‖a n‖) (ha.add ha2)
    (g := fun n t => (Real.cos (ω n * t) : ℂ) * a n)
    (g' := fun n t => ((-(ω n * Real.sin (ω n * t)) : ℝ) : ℂ) * a n)
    (fun n y => ?_) (fun n y => ?_) (y₀ := 0) ?_ t
  · refine HasDerivAt.mul_const ?_ _
    have h : HasDerivAt (fun t => Real.cos (ω n * t)) (-(ω n * Real.sin (ω n * y))) y := by
      refine ((hasDerivAt_id' y).const_mul (ω n)).cos.congr_deriv ?_
      ring
    exact h.ofReal_comp
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (hω n)]
    have h1 := Real.abs_sin_le_one (ω n * y)
    have h2 : ω n * |Real.sin (ω n * y)| ≤ 1 + ω n ^ 2 := by
      have := mul_le_of_le_one_right (hω n) h1
      nlinarith [sq_nonneg (ω n - 1), hω n]
    calc _ ≤ (1 + ω n ^ 2) * ‖a n‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = _ := by ring
  · simpa using ha.of_norm

/-- The second derivative of a cosine series with summable second moments. -/
theorem hasDerivAt_sinSeries (ha : Summable fun n => ‖a n‖)
    (ha2 : Summable fun n => ω n ^ 2 * ‖a n‖) (t : ℝ) :
    HasDerivAt (fun t => ∑' n, ((-(ω n * Real.sin (ω n * t)) : ℝ) : ℂ) * a n)
      (∑' n, ((-(ω n ^ 2 * Real.cos (ω n * t)) : ℝ) : ℂ) * a n) t := by
  refine hasDerivAt_tsum (u := fun n => ‖a n‖ + ω n ^ 2 * ‖a n‖) (ha.add ha2)
    (g := fun n t => ((-(ω n * Real.sin (ω n * t)) : ℝ) : ℂ) * a n)
    (g' := fun n t => ((-(ω n ^ 2 * Real.cos (ω n * t)) : ℝ) : ℂ) * a n)
    (fun n y => ?_) (fun n y => ?_) (y₀ := 0) ?_ t
  · refine HasDerivAt.mul_const ?_ _
    have h : HasDerivAt (fun t => -(ω n * Real.sin (ω n * t)))
        (-(ω n ^ 2 * Real.cos (ω n * y))) y := by
      refine (((hasDerivAt_id' y).const_mul (ω n)).sin.const_mul (ω n)).neg.congr_deriv ?_
      ring
    exact h.ofReal_comp
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_nonneg (sq_nonneg (ω n))]
    have h2 : ω n ^ 2 * |Real.cos (ω n * y)| ≤ 1 + ω n ^ 2 := by
      have := mul_le_of_le_one_right (sq_nonneg (ω n)) (Real.abs_cos_le_one (ω n * y))
      linarith
    calc _ ≤ (1 + ω n ^ 2) * ‖a n‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = _ := by ring
  · simp only [mul_zero, Real.sin_zero, neg_zero, Complex.ofReal_zero, zero_mul]
    exact summable_zero

end Series

/-- A solution of `y'' = -μ² y` on a symmetric interval with zero initial slope is a
multiple of the cosine. -/
theorem eq_cos_of_deriv2 {y y' : ℝ → ℂ} {μ T : ℝ} (hμ : 0 < μ)
    (h1 : ∀ t ∈ Ioo (-T) T, HasDerivAt y (y' t) t)
    (h2 : ∀ t ∈ Ioo (-T) T, HasDerivAt y' (-((μ : ℂ) ^ 2 * y t)) t) (h0 : y' 0 = 0)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) : y t = (Real.cos (μ * t) : ℂ) * y 0 := by
  have hμ' : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hz : (0 : ℝ) ∈ Ioo (-T) T := by
    have := ht.1.trans ht.2
    constructor <;> linarith
  have hc (t : ℝ) : HasDerivAt (fun t => (Real.cos (μ * t) : ℂ))
      (-((μ : ℂ) * Real.sin (μ * t))) t := by
    have h : HasDerivAt (fun t => Real.cos (μ * t)) (-(μ * Real.sin (μ * t))) t := by
      refine ((hasDerivAt_id' t).const_mul μ).cos.congr_deriv ?_
      ring
    simpa using h.ofReal_comp
  have hs (t : ℝ) : HasDerivAt (fun t => (Real.sin (μ * t) : ℂ))
      ((μ : ℂ) * Real.cos (μ * t)) t := by
    have h : HasDerivAt (fun t => Real.sin (μ * t)) (μ * Real.cos (μ * t)) t := by
      refine ((hasDerivAt_id' t).const_mul μ).sin.congr_deriv ?_
      ring
    simpa using h.ofReal_comp
  have key {f : ℝ → ℂ} (hf : ∀ t ∈ Ioo (-T) T, HasDerivAt f 0 t) : f t = f 0 :=
    (convex_Ioo (-T) T).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun s hs => (hf s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hs, (hf s hs).hasFDerivAt.fderiv]
        ext
        simp) ht hz
  have e1 := key (f := fun t => (μ : ℂ) * (y t * Real.cos (μ * t)) - y' t * Real.sin (μ * t))
    (fun s hs' => by
      refine (((h1 s hs').mul (hc s)).const_mul (μ : ℂ)).sub ((h2 s hs').mul (hs s))
        |>.congr_deriv ?_
      ring)
  have e2 := key (f := fun t => (μ : ℂ) * (y t * Real.sin (μ * t)) + y' t * Real.cos (μ * t))
    (fun s hs' => by
      refine (((h1 s hs').mul (hs s)).const_mul (μ : ℂ)).add ((h2 s hs').mul (hc s))
        |>.congr_deriv ?_
      ring)
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, h0, Complex.ofReal_one, mul_one,
    Complex.ofReal_zero, sub_zero, add_zero] at e1 e2
  have hsq : (Real.cos (μ * t) : ℂ) ^ 2 + (Real.sin (μ * t) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (μ * t)
  apply mul_left_cancel₀ hμ'
  linear_combination (Real.cos (μ * t) : ℂ) * e1 + (Real.sin (μ * t) : ℂ) * e2 -
    (μ : ℂ) * y t * hsq

/-- Conjugation exchanges the two factors of an inner product. -/
theorem conj_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x y : F) :
    conj ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ := inner_conj_symm _ _

/-- A discrete positive operator in form language: an injective bounded map from the energy
space to the physical space, and an orthonormal basis of eigenvectors with their
frequencies. -/
structure DiscreteForm (H E : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- The orthonormal eigenvectors. -/
  basis : HilbertBasis ℕ ℂ H
  /-- The inclusion of the energy space. -/
  incl : E →L[ℂ] H
  /-- The inclusion is injective. -/
  incl_injective : Function.Injective incl
  /-- The frequencies. -/
  freq : ℕ → ℝ
  /-- The frequencies are positive. -/
  freq_pos : ∀ n, 0 < freq n
  /-- The eigenvectors in the energy space. -/
  vec : ℕ → E
  /-- They are the eigenvectors. -/
  incl_vec : ∀ n, incl (vec n) = basis n
  /-- The eigenvalue equation in weak form. -/
  inner_vec : ∀ n u, ⟪vec n, u⟫_ℂ = ((freq n ^ 2 : ℝ) : ℂ) * ⟪basis n, incl u⟫_ℂ

namespace DiscreteForm

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : DiscreteForm H E)

private def unitVector (n : ℕ) : E := ((M.freq n : ℂ)⁻¹) • M.vec n

private theorem freq_ne (n : ℕ) : (M.freq n : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (M.freq_pos n).ne'

private theorem inner_unitVector (n : ℕ) (u : E) :
    ⟪M.unitVector n, u⟫_ℂ = (M.freq n : ℂ) * ⟪M.basis n, M.incl u⟫_ℂ := by
  have h := M.freq_ne n
  rw [unitVector, inner_smul_left, M.inner_vec, map_inv₀, Complex.conj_ofReal]
  push_cast
  field_simp

private theorem orthonormal_unitVector : Orthonormal ℂ M.unitVector := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_unitVector, unitVector, map_smul, M.incl_vec, inner_smul_right,
    orthonormal_iff_ite.mp M.basis.orthonormal m n]
  split
  · next hmn => rw [hmn, mul_one, mul_inv_cancel₀ (M.freq_ne n)]
  · simp

/-- A bounded real symbol. -/
def realSymbol (s : ℕ → ℝ) (hs : ∀ n, |s n| ≤ 1) : BoundedSymbol ℕ :=
  boundedSymbolOf (fun n => (s n : ℂ)) ⟨1, by
    rintro _ ⟨n, rfl⟩
    simpa using hs n⟩

/-- The symbol of the wave cosine. -/
def cosSymbol (t : ℝ) : BoundedSymbol ℕ :=
  realSymbol (fun n => Real.cos (M.freq n * t)) fun _ => Real.abs_cos_le_one _

/-- The wave cosine. -/
def cosWave (t : ℝ) : H →L[ℂ] H := diagMultiplier M.basis (M.cosSymbol t)

/-- Coefficients of the wave cosine. -/
theorem inner_cosWave (t : ℝ) (n : ℕ) (x : H) :
    ⟪M.basis n, M.cosWave t x⟫_ℂ = (Real.cos (M.freq n * t) : ℂ) * ⟪M.basis n, x⟫_ℂ := by
  rw [← M.basis.repr_apply_apply, ← M.basis.repr_apply_apply]
  exact repr_diagMultiplier M.basis (M.cosSymbol t) x n

/-- Coefficients of the wave cosine on the left. -/
theorem inner_cosWave_left (t : ℝ) (n : ℕ) (x : H) :
    ⟪M.cosWave t x, M.basis n⟫_ℂ = (Real.cos (M.freq n * t) : ℂ) * ⟪x, M.basis n⟫_ℂ := by
  rw [← conj_inner, inner_cosWave, map_mul, Complex.conj_ofReal, conj_inner]

/-- The expansion of the wave cosine after a bounded map. -/
theorem hasSum_inner_cosWave {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (L : H →L[ℂ] X) (z : X) (t : ℝ) (u : H) :
    HasSum (fun n => (Real.cos (M.freq n * t) : ℂ) * (⟪M.basis n, u⟫_ℂ * ⟪z, L (M.basis n)⟫_ℂ))
      ⟪z, L (M.cosWave t u)⟫_ℂ := by
  have h := (M.basis.hasSum_repr (M.cosWave t u)).mapL ((innerSL ℂ z).comp L)
  refine h.congr_fun fun n => ?_
  rw [map_smul, M.basis.repr_apply_apply, M.inner_cosWave, smul_eq_mul, mul_assoc]
  rfl

variable [CompleteSpace E]

/-- The normalized eigenvectors are a Hilbert basis of the energy space. -/
def energyBasis : HilbertBasis ℕ ℂ E :=
  HilbertBasis.mkOfOrthogonalEqBot M.orthonormal_unitVector (by
    rw [Submodule.eq_bot_iff]
    intro u hu
    apply M.incl_injective
    rw [map_zero]
    apply M.basis.repr.injective
    ext n
    rw [map_zero, M.basis.repr_apply_apply]
    have h1 := (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [inner_unitVector] at h1
    exact (mul_eq_zero.mp h1).resolve_left (M.freq_ne n))

/-- Coefficients in the energy basis are frequencies times ordinary coefficients. -/
theorem inner_energyBasis (n : ℕ) (u : E) :
    ⟪M.energyBasis n, u⟫_ℂ = (M.freq n : ℂ) * ⟪M.basis n, M.incl u⟫_ℂ := by
  rw [energyBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact M.inner_unitVector n u

/-- The wave cosine on the energy space. -/
def cosEnergy (t : ℝ) : E →L[ℂ] E := diagMultiplier M.energyBasis (M.cosSymbol t)

/-- Coefficients of the wave cosine on the energy space. -/
theorem inner_cosEnergy (t : ℝ) (n : ℕ) (u : E) :
    ⟪M.energyBasis n, M.cosEnergy t u⟫_ℂ =
      (Real.cos (M.freq n * t) : ℂ) * ⟪M.energyBasis n, u⟫_ℂ := by
  rw [← M.energyBasis.repr_apply_apply, ← M.energyBasis.repr_apply_apply]
  exact repr_diagMultiplier M.energyBasis (M.cosSymbol t) u n

/-- The two cosines agree. -/
theorem incl_cosEnergy (t : ℝ) (u : E) :
    M.incl (M.cosEnergy t u) = M.cosWave t (M.incl u) := by
  apply M.basis.repr.injective
  ext n
  rw [M.basis.repr_apply_apply, M.basis.repr_apply_apply, inner_cosWave]
  apply mul_left_cancel₀ (M.freq_ne n)
  rw [← inner_energyBasis, inner_cosEnergy, inner_energyBasis]
  ring

omit [CompleteSpace E] in
/-- The pairing with the wave cosine as a cosine series. -/
theorem inner_cosWave_eq_tsum (x y : H) (t : ℝ) :
    ⟪M.cosWave t x, y⟫_ℂ = ∑' n, (Real.cos (M.freq n * t) : ℂ) *
      (⟪x, M.basis n⟫_ℂ * ⟪M.basis n, y⟫_ℂ) := by
  rw [← M.basis.tsum_inner_mul_inner]
  refine tsum_congr fun n => ?_
  rw [inner_cosWave_left, mul_assoc]

/-- The pairing of a wave cosine with an element of the energy space is differentiable,
with zero slope at time zero, and its second derivative is minus the form. -/
theorem exists_deriv_cosWave (u v : E) : ∃ y' : ℝ → ℂ, y' 0 = 0 ∧
    (∀ t, HasDerivAt (fun t => ⟪M.cosWave t (M.incl u), M.incl v⟫_ℂ) (y' t) t) ∧
    ∀ t, HasDerivAt y' (-⟪M.cosEnergy t u, v⟫_ℂ) t := by
  set a : ℕ → ℂ := fun n => ⟪M.incl u, M.basis n⟫_ℂ * ⟪M.basis n, M.incl v⟫_ℂ with ha
  have hs : Summable fun n => ‖a n‖ := (M.basis.summable_inner_mul_inner _ _).norm
  have he (n : ℕ) : ⟪u, M.energyBasis n⟫_ℂ * ⟪M.energyBasis n, v⟫_ℂ =
      ((M.freq n ^ 2 : ℝ) : ℂ) * a n := by
    rw [← conj_inner _ u, inner_energyBasis, inner_energyBasis, map_mul,
      Complex.conj_ofReal, conj_inner]
    push_cast
    ring
  have hs2 : Summable fun n => M.freq n ^ 2 * ‖a n‖ := by
    refine ((M.energyBasis.summable_inner_mul_inner u v).norm).congr fun n => ?_
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨fun t => ∑' n, ((-(M.freq n * Real.sin (M.freq n * t)) : ℝ) : ℂ) * a n,
    by simp, fun t => ?_, fun t => ?_⟩
  · simp only [inner_cosWave_eq_tsum]
    exact hasDerivAt_cosSeries (fun n => (M.freq_pos n).le) hs hs2 t
  · convert hasDerivAt_sinSeries hs hs2 t using 1
    rw [← M.energyBasis.tsum_inner_mul_inner, ← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [← conj_inner, inner_cosEnergy, map_mul, Complex.conj_ofReal, conj_inner,
      mul_assoc, he]
    push_cast
    ring

omit [CompleteSpace E] in
/-- The form against an eigenvector, on the left. -/
theorem inner_vec_right (n : ℕ) (u : E) :
    ⟪u, M.vec n⟫_ℂ = ((M.freq n ^ 2 : ℝ) : ℂ) * ⟪M.incl u, M.basis n⟫_ℂ := by
  rw [← conj_inner, M.inner_vec, map_mul, Complex.conj_ofReal, conj_inner]

end DiscreteForm

/-- A real factor leaves the first argument of an inner product. -/
theorem inner_real_smul_left {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (c : ℝ) (x y : F) : ⟪(c : ℂ) • x, y⟫_ℂ = (c : ℂ) * ⟪x, y⟫_ℂ := by
  rw [inner_smul_left, Complex.conj_ofReal]

/-- The Dirichlet eigenbasis of a bounded open set as a discrete form. -/
def dirichletForm {U : Opens Point} (B : DirichletEigenbasis U)
    (hU : Bornology.IsBounded (U : Set Point)) : DiscreteForm (Physical U) (Energy U) where
  basis := B.basis
  incl := inclusion U
  incl_injective := inclusion_injective hU
  freq := eigenFrequency B
  freq_pos := fun n => Real.sqrt_pos.mpr (B.value_pos n)
  vec := fun n => (B.graph_eigen n).choose
  incl_vec := fun n => (B.graph_eigen n).choose_spec.1
  inner_vec := fun n u => by
    have h := (B.graph_eigen n).choose_spec.2 u
    rw [eigenFrequency, Real.sq_sqrt (B.value_pos n).le]
    exact h.trans (inner_real_smul_left (F := Physical U) _ _ _)

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
