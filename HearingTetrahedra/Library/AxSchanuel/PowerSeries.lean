import HearingTetrahedra.Library.AxSchanuel.Derivations
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The differential field of formal power series

For the one-variable formal power series corollary of Ax, "On Schanuel's
Conjectures" (1971), the fraction field of the power series ring carries
the formal derivative. Its constants are precisely the coefficient field.
The formal exponential is substitution into the exponential power series,
and rational independence of series with zero constant term implies rational
independence of their derivatives.
-/

namespace HearingTetrahedra.AxSchanuel

open scoped BigOperators

noncomputable section

variable {F L : Type*} [Field F] [CharZero F] [Field L]
variable [Algebra (PowerSeries F) L]

local notation "P" => algebraMap (PowerSeries F) L

/-- A formal power series with zero derivative is its own constant term,
viewed as a constant series. -/
private theorem powerSeries_eq_constant_of_deriv_eq_zero (f : PowerSeries F)
    (hf : PowerSeries.derivative F f = 0) :
    f = PowerSeries.C (PowerSeries.constantCoeff f) := by
  let _ : IsAddTorsionFree F := IsAddTorsionFree.of_module_rat F
  apply PowerSeries.derivative.ext
  · rw [hf, PowerSeries.derivative_C]
  · rw [PowerSeries.constantCoeff_C]

/-- Substituting a series with zero constant term into the exponential power
series produces a nonzero element of its fraction field. -/
theorem powerSeries_fraction_exp_ne_zero [IsFractionRing (PowerSeries F) L]
    (f : PowerSeries F)
    (hf : PowerSeries.constantCoeff f = 0) :
    P ((PowerSeries.exp F).subst f) ≠ 0 := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  have hu : IsUnit ((PowerSeries.exp F).subst f) := by
    simpa only [PowerSeries.coe_substAlgHom] using
      (PowerSeries.isUnit_exp F).map (PowerSeries.substAlgHom (R := F) hs)
  intro hz
  exact hu.ne_zero ((IsFractionRing.injective (PowerSeries F) L)
    (hz.trans (map_zero P).symm))

variable [Algebra F L]

local notation "C" => algebraMap F L

variable (D : Derivation F L L)
variable (hD : ∀ x : PowerSeries F, D (algebraMap (PowerSeries F) L x) =
  algebraMap (PowerSeries F) L (PowerSeries.derivative F x))

include hD in
/-- A derivation extending the formal derivative to a fraction field has
precisely the coefficient field as its field of constants. -/
theorem powerSeries_fraction_constants [IsScalarTower F (PowerSeries F) L]
    [IsFractionRing (PowerSeries F) L] (x : L) :
    D x = 0 ↔ x ∈ Set.range C := by
  have hseries (p : PowerSeries F) (hp : D (P p) = 0) :
      ∃ c : F, C c = P p := by
    have hder : PowerSeries.derivative F p = 0 :=
      (IsFractionRing.injective (PowerSeries F) L)
        ((hD p).symm.trans (hp.trans (map_zero P).symm))
    refine ⟨PowerSeries.constantCoeff p, ?_⟩
    rw [IsScalarTower.algebraMap_apply F (PowerSeries F) L, PowerSeries.algebraMap_eq]
    exact congrArg P (powerSeries_eq_constant_of_deriv_eq_zero p hder).symm
  constructor
  · intro hx
    obtain ⟨p, hp⟩ | ⟨p, hp⟩ := ValuationRing.isInteger_or_isInteger (PowerSeries F) x
    · obtain ⟨c, hc⟩ := hseries p ((congrArg D hp).trans hx)
      exact ⟨c, hc.trans hp⟩
    · have hxin : D x⁻¹ = 0 := by rw [D.leibniz_inv, hx, smul_zero]
      obtain ⟨c, hc⟩ := hseries p ((congrArg D hp).trans hxin)
      refine ⟨c⁻¹, ?_⟩
      rw [map_inv₀, hc, hp, inv_inv]
  · rintro ⟨c, rfl⟩
    exact D.map_algebraMap c

include hD in
/-- In the fraction field the formal exponential of a series satisfies the
exponential differential equation. -/
theorem powerSeries_fraction_deriv_exp (f : PowerSeries F)
    (hf : PowerSeries.constantCoeff f = 0) :
    D (P ((PowerSeries.exp F).subst f)) =
      P ((PowerSeries.exp F).subst f) * D (P f) := by
  rw [hD, hD, PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hf),
    PowerSeries.derivative_exp, map_mul]

variable [CharZero L] [IsFractionRing (PowerSeries F) L]

include hD in
/-- Rationally linearly independent formal series with zero constant term
have rationally linearly independent derivatives in the fraction field. -/
theorem linearIndependent_powerSeries_fraction_derivatives
    {I : Type*} [Fintype I] (y : I → PowerSeries F)
    (hy : ∀ i, PowerSeries.constantCoeff (y i) = 0)
    (hli : LinearIndependent ℚ y) :
    LinearIndependent ℚ (fun i => D (P (y i))) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro q h
  let s := ∑ i, q i • y i
  have hDs : D (P s) = 0 := by
    dsimp only [s]
    rw [map_sum, map_sum]
    simpa only [map_rat_smul] using h
  have hs_deriv : PowerSeries.derivative F s = 0 :=
    (IsFractionRing.injective (PowerSeries F) L)
      ((hD s).symm.trans (hDs.trans (map_zero P).symm))
  have hs_coeff : PowerSeries.constantCoeff s = 0 := by
    simp only [s, map_sum, PowerSeries.constantCoeff_smul, hy, smul_zero,
      Finset.sum_const_zero]
  have hs_zero : s = 0 := by
    rw [powerSeries_eq_constant_of_deriv_eq_zero s hs_deriv, hs_coeff, map_zero]
  exact Fintype.linearIndependent_iff.mp hli q hs_zero

/-- A finite rationally independent family of power series with vanishing
constant terms and its formal exponentials satisfy the hypotheses of
the one-variable differential-field theorem of Ax. -/
theorem powerSeries_ax_data [IsScalarTower F (PowerSeries F) L] {I : Type*} [Fintype I]
    (y : I → PowerSeries F) (hy : ∀ i, PowerSeries.constantCoeff (y i) = 0)
    (hli : LinearIndependent ℚ y) :
    ∃ D : Derivation F L L,
      (∀ x : L, D x = 0 ↔ x ∈ Set.range (algebraMap F L)) ∧
      (∀ i, P ((PowerSeries.exp F).subst (y i)) ≠ 0) ∧
      (∀ i, D (P ((PowerSeries.exp F).subst (y i))) =
        P ((PowerSeries.exp F).subst (y i)) * D (P (y i))) ∧
      LinearIndependent ℚ (fun i => D (P (y i))) := by
  obtain ⟨D, hD⟩ := exists_fraction_derivation F (PowerSeries F) L (PowerSeries.derivative F)
  exact ⟨D, powerSeries_fraction_constants D hD,
    fun i => powerSeries_fraction_exp_ne_zero (y i) (hy i),
    fun i => powerSeries_fraction_deriv_exp D hD (y i) (hy i),
    linearIndependent_powerSeries_fraction_derivatives D hD y hy hli⟩

end

end HearingTetrahedra.AxSchanuel
