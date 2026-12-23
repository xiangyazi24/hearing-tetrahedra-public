import Mathlib.FieldTheory.Differential.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic

/-!
# Algebraic extensions of differential fields

Extension of derivations and descent of logarithmic derivative relations by trace and norm,
as used in Ax (1971), *On Schanuel's conjectures*.
-/

namespace HearingTetrahedra.AxSchanuel

open scoped BigOperators Differential
open Differential IntermediateField

/-- A derivation of a characteristic-zero field extends to every algebraic extension.
The derivatives on the simple finite subextensions are compatible with their inclusions
into larger finite subextensions. -/
theorem exists_derivation_extension {F K : Type*} [Field F] [CharZero F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] (D : Derivation ℤ F F) :
    ∃ d : Derivation ℤ K K, ∀ a : F,
      d (algebraMap F K a) = algebraMap F K (D a) := by
  let : Differential F := ⟨D⟩
  let L (x : K) : IntermediateField F K := IntermediateField.adjoin F {x}
  have finiteSimple (x : K) : FiniteDimensional F (L x) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have memSimple (x : K) : x ∈ L x :=
    IntermediateField.subset_adjoin F {x} (by simp)
  let s (x : K) : L x := ⟨x, memSimple x⟩
  let f (x : K) : K := (L x).val (s x)′
  have hcompat (B : IntermediateField F K) [FiniteDimensional F B] (x : B) :
      f (B.val x) = B.val x′ := by
    let φ : L (B.val x) →ₐ[F] B :=
      IntermediateField.inclusion (IntermediateField.adjoin_simple_le_iff.mpr x.property)
    have hx : φ (s (B.val x)) = x := Subtype.ext rfl
    change (L (B.val x)).val (s (B.val x))′ = B.val x′
    calc
      (L (B.val x)).val (s (B.val x))′ = B.val (φ (s (B.val x))′) := rfl
      _ = B.val (φ (s (B.val x)))′ :=
        congrArg B.val (algHom_deriv' φ φ.injective (s (B.val x)))
      _ = B.val x′ := by rw [hx]
  have hadd (x y : K) : f (x + y) = f x + f y := by
    let B := L x ⊔ L y
    have : FiniteDimensional F B := IntermediateField.finiteDimensional_sup (L x) (L y)
    let X : B := ⟨x, (show L x ≤ B from le_sup_left) (memSimple x)⟩
    let Y : B := ⟨y, (show L y ≤ B from le_sup_right) (memSimple y)⟩
    change f (B.val (X + Y)) = f (B.val X) + f (B.val Y)
    rw [hcompat B (X + Y), hcompat B X, hcompat B Y, map_add, map_add]
  have hmul (x y : K) : f (x * y) = x * f y + y * f x := by
    let B := L x ⊔ L y
    have : FiniteDimensional F B := IntermediateField.finiteDimensional_sup (L x) (L y)
    let X : B := ⟨x, (show L x ≤ B from le_sup_left) (memSimple x)⟩
    let Y : B := ⟨y, (show L y ≤ B from le_sup_right) (memSimple y)⟩
    change f (B.val (X * Y)) =
      B.val X * f (B.val Y) + B.val Y * f (B.val X)
    rw [hcompat B (X * Y), hcompat B X, hcompat B Y, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
  have hbase (a : F) : f (algebraMap F K a) = algebraMap F K (D a) := by
    let B := L (algebraMap F K a)
    change f (B.val (algebraMap F B a)) = B.val (algebraMap F B (D a))
    rw [hcompat B (algebraMap F B a), deriv_algebraMap]
    rfl
  let A : K →+ K :=
    { toFun := f
      map_zero' := by simpa only [map_zero] using hbase 0
      map_add' := hadd }
  let d := Derivation.mk' A.toIntLinearMap (fun x y => by
    change f (x * y) = x • f y + y • f x
    simpa only [smul_eq_mul] using hmul x y)
  exact ⟨d, hbase⟩

/-- A logarithmic derivative relation in a finite extension descends by taking the norm
of each nonzero argument and the trace of the element whose derivative occurs on the right. -/
theorem logDeriv_norm_trace {F L I : Type*} [Field F] [CharZero F] [Field L]
    [Algebra F L] [FiniteDimensional F L] [Fintype I]
    [Differential F] [Differential L] [DifferentialAlgebra F L]
    (u : I → L) (v : L) (c : I → F) (hu : ∀ i, u i ≠ 0)
    (h : ∑ i, algebraMap F L (c i) * logDeriv (u i) = v′) :
    ∑ i, c i * logDeriv (Algebra.norm F (u i)) = (Algebra.trace F L v)′ := by
  classical
  let E := AlgebraicClosure F
  obtain ⟨d, hd⟩ := exists_derivation_extension (K := E) (Differential.deriv (R := F))
  let : Differential E := ⟨d⟩
  have : DifferentialAlgebra F E := ⟨hd⟩
  have hlog (x : L) (hx : x ≠ 0) :
      algebraMap F E (logDeriv (Algebra.norm F x)) =
        ∑ σ : L →ₐ[F] E, σ (logDeriv x) := by
    rw [← logDeriv_algebraMap, Algebra.norm_eq_prod_embeddings F E, logDeriv_prod]
    · apply Finset.sum_congr rfl
      intro σ _
      simp only [logDeriv, map_div₀, algHom_deriv' σ σ.injective]
    · intro σ _
      exact fun hz => hx (σ.injective (hz.trans (map_zero σ).symm))
  have htrace :
      algebraMap F E (Algebra.trace F L v)′ = ∑ σ : L →ₐ[F] E, σ v′ := by
    rw [← deriv_algebraMap, trace_eq_sum_embeddings E, map_sum]
    apply Finset.sum_congr rfl
    intro σ _
    exact (algHom_deriv' σ σ.injective v).symm
  have hlogU (i : I) := hlog (u i) (hu i)
  apply (algebraMap F E).injective
  simp only [map_sum, map_mul, hlogU, htrace, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  have hs := congrArg σ h
  simpa only [map_sum, map_mul, AlgHom.commutes] using hs

/-- A relation between logarithmic derivatives and an exact derivative in an algebraic
extension descends to the base field. Every integer monomial already in the base field is
replaced by a common positive power of that monomial. -/
theorem logDeriv_descent {F K I : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [Fintype I] (D : Derivation ℤ F F) (d : Derivation ℤ K K)
    (h : ∀ a : F, d (algebraMap F K a) = algebraMap F K (D a))
    (u : I → K) (v : K) (c : I → F) (hu : ∀ i, u i ≠ 0)
    (hrel : ∑ i, algebraMap F K (c i) * (d (u i) / u i) = d v) :
    ∃ (r : I → F) (w : F) (n : ℕ), 0 < n ∧ (∀ i, r i ≠ 0) ∧
      (∀ (m : I → ℤ) (a : F), (∏ i, u i ^ m i) = algebraMap F K a →
        (∏ i, r i ^ m i) = a ^ n) ∧
      ∑ i, c i * (D (r i) / r i) = D w := by
  classical
  let : Differential F := ⟨D⟩
  let : Differential K := ⟨d⟩
  have : DifferentialAlgebra F K := ⟨h⟩
  let S := insert v (Set.range u)
  let L := IntermediateField.adjoin F S
  have : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let U (i : I) : L := ⟨u i, IntermediateField.subset_adjoin F S (by
    exact Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  let V : L := ⟨v, IntermediateField.subset_adjoin F S (Set.mem_insert _ _)⟩
  have huL (i : I) : U i ≠ 0 := fun hi => hu i (congrArg L.val hi)
  have hL : ∑ i, algebraMap F L (c i) * logDeriv (U i) = V′ := by
    apply (show Function.Injective L.val from L.val.injective)
    simp only [map_sum, map_mul, logDeriv, map_div₀]
    change (∑ i, L.val (algebraMap F L (c i)) *
      (L.val (U i)′ / L.val (U i))) = L.val V′
    simp only [AlgHom.commutes, algHom_deriv' L.val L.val.injective]
    exact hrel
  refine ⟨fun i => Algebra.norm F (U i), Algebra.trace F L V, Module.finrank F L,
    Module.finrank_pos, fun i => Algebra.norm_ne_zero_iff.mpr (huL i), ?_, ?_⟩
  · intro m a hm
    have hU : (∏ i, U i ^ m i) = algebraMap F L a := by
      apply (show Function.Injective L.val from L.val.injective)
      simp only [map_prod, map_zpow₀]
      change (∏ i, L.val (U i) ^ m i) = L.val (algebraMap F L a)
      rw [AlgHom.commutes]
      exact hm
    calc
      (∏ i, Algebra.norm F (U i) ^ m i) = Algebra.norm F (∏ i, U i ^ m i) := by
        simp only [map_prod, Algebra.norm_zpow]
      _ = a ^ Module.finrank F L := by rw [hU, Algebra.norm_algebraMap]
  · exact logDeriv_norm_trace U V c huL hL

end HearingTetrahedra.AxSchanuel
