import HearingTetrahedra.Library.AxSchanuel.AlgebraicExtension
import HearingTetrahedra.Library.AxSchanuel.DifferentialCount
import HearingTetrahedra.Library.AxSchanuel.Residue
import HearingTetrahedra.Library.AxSchanuel.RationalParameter

/-!
# Exact differentials and logarithmic derivatives

The logarithmic differential step of Ax, *On Schanuel's conjectures* (1971),
Theorem 3. Compare D. Marker, *Lecture Notes on Ax's Theorem*, Lemma 2.1.
We project a nonzero coefficient tuple to integer exponents, use the resulting
monomial as a rational parameter, and descend to the rational function field
by trace and norm. The residue at infinity would force the positive extension
degree to vanish.
-/

noncomputable section

namespace HearingTetrahedra.AxSchanuel

variable {C K I J : Type*} [Field C] [Field K] [Algebra C K] [Fintype I]

/-- The logarithmic derivative of an integer monomial of exponential
solutions is the same integer combination of the additive derivatives. -/
theorem logDeriv_monomial (d : Derivation C K K) (y z : I → K) (hz : ∀ i, z i ≠ 0)
    (he : ∀ i, d (z i) = z i * d (y i)) (m : I → ℤ) :
    d (∏ i, z i ^ m i) / (∏ i, z i ^ m i) = ∑ i, (m i : K) * d (y i) := by
  let _ : Differential K := ⟨d.restrictScalars ℤ⟩
  have h := Differential.logDeriv_prod I Finset.univ (fun i => z i ^ m i)
    (fun i _ => zpow_ne_zero (m i) (hz i))
  refine h.trans (Finset.sum_congr rfl ?_)
  intro i _
  change d (z i ^ m i) / (z i ^ m i) = (m i : K) * d (y i)
  rw [Derivation.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, he, zpow_sub₀ (hz i),
    zpow_one]
  have hi := hz i
  have hp := zpow_ne_zero (m i) hi
  field_simp

/-- Rational independence of the derivative columns forces every nontrivial
integer monomial of the multiplicative coordinates to be transcendental. -/
theorem transcendental_monomial [CharZero C] [CharZero K] (D : J → Derivation C K K)
    (y z : I → K) (hz : ∀ i, z i ≠ 0) (he : ∀ j i, D j (z i) = z i * D j (y i))
    (hli : LinearIndependent ℚ (fun i => derivativeColumn D (y i)))
    (m : I → ℤ) {k : I} (hm : m k ≠ 0) : Transcendental C (∏ i, z i ^ m i) := by
  intro ha
  have h : ∑ i, (m i : ℚ) • derivativeColumn D (y i) = 0 := by
    funext j
    have hj := logDeriv_monomial (D j) y z hz (he j) m
    rw [derivation_eq_zero_of_isAlgebraic (D j) ha, zero_div] at hj
    simp only [Finset.sum_apply, Pi.zero_apply, Int.cast_smul_eq_zsmul ℚ, zsmul_eq_mul]
    exact hj.symm
  exact hm (Int.cast_eq_zero.mp ((Fintype.linearIndependent_iff.mp hli) _ h k))

/-- An exact logarithmic combination over all base derivations remains exact
after extending the constant field. -/
theorem log_relation_over (z : I → K) (v : K) (c : I → C)
    (h : ∀ d : Derivation C K K,
      ∑ i, algebraMap C K (c i) * (d (z i) / z i) = d v)
    (E : IntermediateField C K) (d : Derivation ℤ K K)
    (hd : ∀ a : E, d (algebraMap E K a) = 0) :
    ∑ i, algebraMap E K (algebraMap C E (c i)) * (d (z i) / z i) = d v := by
  have hdC (a : C) : d (algebraMap C K a) = 0 := hd (algebraMap C E a)
  exact h (overConstants C d hdC)

/-- Bundle a product rule over the canonical integer algebra of a field.
For rational functions, integer scalars can also act through polynomials. -/
private def integerDerivation {F : Type*} [Field F] (d : F →ₗ[ℤ] F)
    (hd : ∀ a b, d (a * b) = a • d b + b • d a) : Derivation ℤ F F :=
  Derivation.mk' d hd

/-- If a monomial is transcendental, the residue of a logarithmic relation
yields an integer relation among the coefficients whose pairing with the
exponents is strictly positive. -/
theorem monomial_residue [CharZero C] (z : I → K) (hz : ∀ i, z i ≠ 0)
    (v : K) (c : I → C)
    (h : ∀ d : Derivation C K K,
      ∑ i, algebraMap C K (c i) * (d (z i) / z i) = d v)
    (m : I → ℤ) (hx : Transcendental C (∏ i, z i ^ m i)) :
    ∃ b : I → ℤ, ∑ i, c i * (b i : C) = 0 ∧ 0 < ∑ i, m i * b i := by
  obtain ⟨E, hxE, ha⟩ := exists_parameter_field hx
  obtain ⟨f, hf, halg⟩ := exists_ratFunc_map hxE ha
  let _ : Algebra (RatFunc E) K := f.toAlgebra
  change Algebra.IsAlgebraic (RatFunc E) K at halg
  have hmap (a : E) :
      algebraMap (RatFunc E) K (algebraMap E (RatFunc E) a) = algebraMap E K a :=
    f.commutes a
  obtain ⟨δ, hδ, hX⟩ := exists_ratFunc_derivation E
  let l : RatFunc E →ₗ[ℤ] RatFunc E := δ.toLinearMap.toAddMonoidHom.toIntLinearMap
  let δ' := integerDerivation (F := RatFunc E) l (fun a b => δ.leibniz a b)
  obtain ⟨d, hd⟩ := exists_derivation_extension (F := RatFunc E) (K := K) δ'
  have hdE (a : E) : d (algebraMap E K a) = 0 := by
    rw [← hmap, hd]
    change algebraMap (RatFunc E) K (δ (algebraMap E (RatFunc E) a)) = 0
    rw [hδ, map_zero]
  let cE : I → E := fun i => algebraMap C E (c i)
  let cR : I → RatFunc E := fun i => algebraMap E (RatFunc E) (cE i)
  have hrel : ∑ i, algebraMap (RatFunc E) K (cR i) * (d (z i) / z i) = d v := by
    simp only [cR, hmap]
    exact log_relation_over z v c h E d hdE
  obtain ⟨r, w, n, hn, hr, hm, hw⟩ := logDeriv_descent δ' d hd z v cR hz hrel
  have hdeg := ratFunc_logDeriv_relation δ hδ hX cE r hr w hw
  refine ⟨fun i => (r i).intDegree, ?_, ?_⟩
  · apply (algebraMap C E).injective
    simpa only [map_sum, map_mul, map_intCast, map_zero] using
      (show ∑ i, algebraMap C E (c i) * ((r i).intDegree : E) = 0 from hdeg)
  · rw [← ratFunc_intDegree_monomial r hr m, hm m RatFunc.X hf.symm,
      ratFunc_intDegree_X_pow]
    exact_mod_cast hn

/-- A nontrivial exact logarithmic combination forces a nontrivial monomial
to be algebraic over the base field. -/
theorem algebraic_monomial_of_exact [CharZero C] (z : I → K) (hz : ∀ i, z i ≠ 0)
    (v : K) (c : I → C)
    (h : ∀ d : Derivation C K K,
      ∑ i, algebraMap C K (c i) * (d (z i) / z i) = d v)
    {k : I} (hk : c k ≠ 0) :
    ∃ m : I → ℤ, m k ≠ 0 ∧ IsAlgebraic C (∏ i, z i ^ m i) := by
  obtain ⟨m, hmk, hm⟩ := integer_projection c hk
  refine ⟨m, hmk, ?_⟩
  by_contra ht
  obtain ⟨b, hb, hp⟩ := monomial_residue z hz v c h m ht
  exact hp.ne' (hm b hb)

/-- Ax's independence lemma. The discrepancies of a family of exponential
solutions with rationally independent derivative columns are linearly
independent in the ambient space of Kähler differentials. -/
theorem linearIndependent_exponentialForm [CharZero C] [CharZero K]
    (D : J → Derivation C K K)
    (hC : ∀ x : K, (∀ j, D j x = 0) → x ∈ Set.range (algebraMap C K))
    (y z : I → K) (hz : ∀ i, z i ≠ 0) (he : ∀ j i, D j (z i) = z i * D j (y i))
    (hli : LinearIndependent ℚ (fun i => derivativeColumn D (y i))) :
    LinearIndependent K (fun i => exponentialForm C (y i) (z i)) := by
  refine linearIndependent_exponentialForm_of_constants D hC y z hz he ?_
  intro c hc k
  by_contra hk
  let v := ∑ i, c i • y i
  have hv (d : Derivation C K K) :
      ∑ i, algebraMap C K (c i) * (d (z i) / z i) = d v := by
    have h := hc d
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h
    rw [h]
    simp only [v, map_sum, Derivation.map_smul]
    simp only [Algebra.smul_def]
  obtain ⟨m, hmk, ha⟩ := algebraic_monomial_of_exact z hz v c hv hk
  exact transcendental_monomial D y z hz he hli m hmk ha

end HearingTetrahedra.AxSchanuel
