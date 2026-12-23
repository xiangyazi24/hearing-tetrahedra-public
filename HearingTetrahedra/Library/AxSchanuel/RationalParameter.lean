import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# A rational parameter and integer exponents

In the logarithmic differential argument for Ax, *On Schanuel's conjectures*
(1971), Theorem 3, a transcendental monomial can serve as the parameter of
a rational function field. A rational linear functional on the coefficient
field determines which monomial to use.
-/

noncomputable section

namespace HearingTetrahedra.AxSchanuel

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {C K I : Type*} [Field C] [Field K] [Algebra C K]

/-- Extend a transcendental element to a transcendence basis, then adjoin
all other basis elements to the base field. -/
theorem exists_parameter_field {x : K} (hx : Transcendental C x) :
    ∃ E : IntermediateField C K, Transcendental E x ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin E {x}) K := by
  have hs : AlgebraicIndepOn C id ({x} : Set K) :=
    (algebraicIndependent_singleton_iff (R := C) (x := fun a : ({x} : Set K) => id a.val)
      ⟨x, rfl⟩).mpr hx
  obtain ⟨t, hxt, ht⟩ := exists_isTranscendenceBasis_superset hs
  let i : t := ⟨x, hxt (Set.mem_singleton x)⟩
  let s : Set K := Subtype.val '' ({i}ᶜ : Set t)
  have hx' : Transcendental (Algebra.adjoin C s) x :=
    ht.1.transcendental_adjoin (i := i) (s := {i}ᶜ) (by simp)
  have hst : s ∪ {x} = t := by
    ext a
    constructor
    · rintro (⟨j, _, rfl⟩ | h)
      · exact j.property
      · exact hxt h
    · intro ha
      by_cases h : a = x
      · exact Or.inr h
      · exact Or.inl ⟨⟨a, ha⟩, fun e => h (congrArg Subtype.val e), rfl⟩
  refine ⟨IntermediateField.adjoin C s, hx'.extendScalars _, ?_⟩
  have h := ht.isAlgebraic_field
  rw [Subtype.range_coe] at h
  change Algebra.IsAlgebraic
    ((IntermediateField.adjoin (IntermediateField.adjoin C s) {x}).restrictScalars C) K
  rw [IntermediateField.adjoin_adjoin_left, hst]
  exact h

/-- Realize a simple transcendental subextension by a rational function field,
retaining algebraicity of the ambient extension. -/
theorem exists_ratFunc_map {x : K} (hx : Transcendental C x)
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin C {x}) K) :
    ∃ f : RatFunc C →ₐ[C] K, f RatFunc.X = x ∧
      let _ : Algebra (RatFunc C) K := f.toAlgebra
      Algebra.IsAlgebraic (RatFunc C) K := by
  let L := IntermediateField.adjoin C {x}
  let e := RatFunc.algEquivOfTranscendental x hx
  let f : RatFunc C →ₐ[C] K := L.val.comp e.toAlgHom
  refine ⟨f, RatFunc.algEquivOfTranscendental_X x hx, ?_⟩
  let _ : Algebra (RatFunc C) K := f.toAlgebra
  let _ : Algebra (RatFunc C) L := e.toAlgHom.toAlgebra
  have : IsScalarTower (RatFunc C) L K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (RatFunc C) L :=
    Algebra.isIntegral_of_surjective e.surjective
  exact Algebra.IsIntegral.trans_isAlgebraic (RatFunc C) L K

/-- A nonzero tuple admits a nonzero integer projection preserving every
integer relation. Apply a rational linear functional and clear denominators. -/
theorem integer_projection [CharZero C] [Fintype I] (c : I → C) {j : I} (hj : c j ≠ 0) :
    ∃ m : I → ℤ, m j ≠ 0 ∧ ∀ b : I → ℤ,
      (∑ i, c i * (b i : C)) = 0 → (∑ i, m i * b i) = 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hj
  obtain ⟨n, hn⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun i => φ (c i))
  have hm (i : I) : ∃ a : ℤ, (a : ℚ) = (n.val : ℚ) * φ (c i) := by
    obtain ⟨a, ha⟩ := hn i
    refine ⟨a, ?_⟩
    rw [← zsmul_eq_mul]
    exact ha
  choose m hm using hm
  refine ⟨m, ?_, ?_⟩
  · intro he
    have h := hm j
    rw [he, Int.cast_zero, hφ, mul_one] at h
    exact nonZeroDivisors.ne_zero n.property (Int.cast_eq_zero.mp h.symm)
  · intro b hb
    have hb' : ∑ i, b i • c i = 0 := by
      simpa only [zsmul_eq_mul, mul_comm] using hb
    have hφb := congrArg φ hb'
    simp only [map_sum, map_zsmul, map_zero] at hφb
    simp only [zsmul_eq_mul] at hφb
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum, Int.cast_zero]
    calc
      (∑ i, ((m i * b i : ℤ) : ℚ)) = (n.val : ℚ) * ∑ i, (b i : ℚ) * φ (c i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Int.cast_mul, hm, mul_assoc, mul_comm (φ (c i))]
      _ = 0 := by rw [hφb, mul_zero]

end HearingTetrahedra.AxSchanuel
