import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Derivations and the differentials of exponential equations

For Ax, *On Schanuel's conjectures* (1971), Theorem 3, the forms
`dz / z - dy` are horizontal along every derivation satisfying the exponential
equation. Evaluating on commutators proves this directly, without assuming
that the given derivations commute. Differentiating a normalized dependence
then reduces linear independence to relations with constant coefficients.
-/

noncomputable section

namespace HearingTetrahedra.AxSchanuel

variable {C K I J : Type*} [Field C] [Field K] [Algebra C K]

/-- A derivation extends to the field of fractions. Localization is formally
étale, so the Kähler differentials extend by scalar extension. -/
theorem exists_fraction_derivation (C A L : Type*) [CommRing C] [CommRing A]
    [Algebra C A] [Field L] [Algebra C L] [Algebra A L] [IsScalarTower C A L]
    [IsFractionRing A L] (d : Derivation C A A) :
    ∃ D : Derivation C L L, ∀ x : A, D (algebraMap A L x) = algebraMap A L (d x) := by
  let _ : Algebra.FormallyEtale A L :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors A)
  let d₀ : Derivation C A L := (Algebra.linearMap A L).compDer d
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale C A L
  let f := (d₀.liftKaehlerDifferential.liftBaseChange L).comp e.symm.toLinearMap
  refine ⟨f.compDer (KaehlerDifferential.D C L), fun x => ?_⟩
  change f (KaehlerDifferential.D C L (algebraMap A L x)) = _
  dsimp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, e]
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  rfl

/-- A derivation killing the image of the base field is linear over that field. -/
def overConstants (C : Type*) [Field C] [Algebra C K] (d : Derivation ℤ K K)
    (h : ∀ c : C, d (algebraMap C K c) = 0) : Derivation C K K :=
  Derivation.mk'
    { toFun := d
      map_add' := d.map_add
      map_smul' := by
        intro c x
        change d (c • x) = c • d x
        rw [Algebra.smul_def, d.leibniz, h, smul_zero, add_zero, smul_eq_mul,
          Algebra.smul_def] }
    d.leibniz

/-- In characteristic zero, every relative derivation kills algebraic elements. -/
theorem derivation_eq_zero_of_isAlgebraic [CharZero C] (d : Derivation C K K)
    {x : K} (hx : IsAlgebraic C x) : d x = 0 := by
  have hs := PerfectField.separable_of_irreducible (minpoly.irreducible hx.isIntegral)
  have h := d.map_aeval (minpoly C x) x
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (hs.aeval_derivative_ne_zero (minpoly.aeval C x))

/-- The Kähler form `dz / z - dy` attached to a pair of field elements. -/
def exponentialForm (C : Type*) [Field C] [Algebra C K] (y z : K) :
    KaehlerDifferential C K :=
  z⁻¹ • KaehlerDifferential.D C K z - KaehlerDifferential.D C K y

/-- Contraction of the exponential form is the discrepancy in the exponential equation. -/
theorem contract_exponentialForm (d : Derivation C K K) (y z : K) :
    d.liftKaehlerDifferential (exponentialForm C y z) = d z / z - d y := by
  rw [exponentialForm, map_sub, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, inv_mul_eq_div]

/-- A derivation tangent to the exponential equation differentiates the discrepancy
of a second derivation by replacing it with the commutator. -/
theorem deriv_discrepancy (D d : Derivation C K K) {y z : K}
    (hz : z ≠ 0) (he : D z = z * D y) :
    D (d z / z - d y) = ⁅D, d⁆ z / z - ⁅D, d⁆ y := by
  rw [map_sub, Derivation.leibniz_div, Derivation.commutator_apply,
    Derivation.commutator_apply, he, d.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring

variable [Fintype I]

/-- The tangent derivations preserve the space of coefficient vectors giving
relations between the discrepancies of all derivations. -/
theorem deriv_relation (D : Derivation C K K) (y z a : I → K)
    (hz : ∀ i, z i ≠ 0) (he : ∀ i, D (z i) = z i * D (y i))
    (ha : ∀ d : Derivation C K K, ∑ i, a i * (d (z i) / z i - d (y i)) = 0)
    (d : Derivation C K K) :
    ∑ i, D (a i) * (d (z i) / z i - d (y i)) = 0 := by
  have h := congrArg D (ha d)
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_zero,
    fun i => deriv_discrepancy D d (hz i) (he i), Finset.sum_add_distrib,
    ha ⁅D, d⁆, zero_add] at h
  simpa only [mul_comm] using h

/-- A dependence with coefficients in the field descends to the common constants.
Normalize a nonzero coefficient to one before differentiating, so that the
remaining dependence has strictly smaller support. -/
theorem relation_descent (D : J → Derivation C K K)
    (hC : ∀ x : K, (∀ j, D j x = 0) → x ∈ Set.range (algebraMap C K))
    (P : (I → K) → Prop)
    (hscale : ∀ a : I → K, P a → ∀ t : K, P (fun i => t * a i))
    (hder : ∀ a : I → K, P a → ∀ j, P (fun i => D j (a i)))
    (hc : ∀ c : I → C, P (fun i => algebraMap C K (c i)) → ∀ i, c i = 0)
    (a : I → K) (ha : P a) : ∀ i, a i = 0 := by
  classical
  suffices h : ∀ s : Finset I, ∀ b : I → K, P b → (∀ i, i ∉ s → b i = 0) →
      ∀ i, b i = 0 from h Finset.univ a ha (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun b _ hb i => hb i (Finset.notMem_empty i)
  | @insert k s _ ih =>
    intro b hb hs
    by_cases hk : b k = 0
    · apply ih b hb
      intro i hi
      by_cases hik : i = k
      · exact hik.symm ▸ hk
      · exact hs i (by simp [hik, hi])
    let u (i : I) := (b k)⁻¹ * b i
    have hu : P u := hscale b hb (b k)⁻¹
    have huk : u k = 1 := inv_mul_cancel₀ hk
    have hd (j : J) : ∀ i, D j (u i) = 0 := by
      apply ih _ (hder u hu j)
      intro i hi
      by_cases hik : i = k
      · rw [hik, huk, Derivation.map_one_eq_zero]
      · have hbi := hs i (by simp [hik, hi])
        simp only [u, hbi, mul_zero, map_zero]
    choose c he using fun i => hC (u i) (fun j => hd j i)
    have hcu : (fun i => algebraMap C K (c i)) = u := funext he
    have hzero := hc c (hcu.symm ▸ hu) k
    have heq := he k
    rw [hzero, map_zero, huk] at heq
    exact (zero_ne_one heq).elim

/-- Independence of the exponential forms follows from the absence of
constant-coefficient relations between their contractions. -/
theorem linearIndependent_exponentialForm_of_constants
    (D : J → Derivation C K K)
    (hC : ∀ x : K, (∀ j, D j x = 0) → x ∈ Set.range (algebraMap C K))
    (y z : I → K) (hz : ∀ i, z i ≠ 0) (he : ∀ j i, D j (z i) = z i * D j (y i))
    (hc : ∀ c : I → C, (∀ d : Derivation C K K,
      ∑ i, algebraMap C K (c i) * (d (z i) / z i - d (y i)) = 0) → ∀ i, c i = 0) :
    LinearIndependent K (fun i => exponentialForm C (y i) (z i)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let P (b : I → K) := ∀ d : Derivation C K K,
    ∑ i, b i * (d (z i) / z i - d (y i)) = 0
  have hscale (b : I → K) (hb : P b) (t : K) : P (fun i => t * b i) := by
    intro d
    simp only [mul_assoc, ← Finset.mul_sum, hb d, mul_zero]
  refine relation_descent D hC P hscale
    (fun b hb j => deriv_relation (D j) y z b hz (he j) hb) hc a ?_
  intro d
  have h := congrArg d.liftKaehlerDifferential ha
  simpa only [map_sum, map_smul, contract_exponentialForm, smul_eq_mul, map_zero] using h

end HearingTetrahedra.AxSchanuel
