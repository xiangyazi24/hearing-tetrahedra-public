import HearingTetrahedra.CrossMoment.OUEigenOrthogonality
import Mathlib.Algebra.Polynomial.Roots

/-! # Nonvanishing of radial eigenvectors -/

noncomputable section
namespace HearingTetrahedra.CrossMoment
open MeasureTheory Polynomial Set OUPolynomial
open scoped Polynomial

/-- A nonzero polynomial gives a nonzero radial L² class. -/
theorem gammaEvalLp_ne_zero {m : ℝ} (hm : -1 < m) {p : ℝ[X]} (hp : p ≠ 0) :
    gammaEvalLp m hm p ≠ 0 := by
  have hmass : (∫ _x : ℝ, (1 : ℝ) ∂(gammaWeight m)) = Real.Gamma (m+1) := by
    have h := gammaMean_pow m hm 0
    change (∫ x, ((X:ℝ[X])^0).eval x ∂(gammaWeight m)) = _ at h
    simpa using h
  have hμ : gammaWeight m ≠ 0 := by
    intro hz
    rw [hz] at hmass
    exact (Real.Gamma_pos_of_pos (by linarith : 0 < m+1)).ne' (by simpa using hmass.symm)
  let : (ae (gammaWeight m)).NeBot := ae_neBot.mpr hμ
  have ha : ∀ᵐ x : ℝ ∂volume, ¬p.IsRoot x :=
    (Polynomial.finite_setOfPred_isRoot hp).countable.ae_notMem volume
  have hb : ∀ᵐ x : ℝ ∂(gammaWeight m), ¬p.IsRoot x := by
    unfold gammaWeight
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae ha)
  intro h0
  have hz := Lp.eq_zero_iff_ae_eq_zero.mp h0
  have he := (gammaEvalLp_ae hm p).symm.trans hz
  obtain ⟨x,hx,hn⟩ := (he.and hb).exists
  exact hn hx

/-- Every degree supplies a nonzero radial eigenfunction. -/
theorem gamma_eigenpoly_ne_zero (m : ℝ) (hm : -1 < m) (j : ℕ) :
    gammaEvalLp m hm (eigenpoly m j) ≠ 0 :=
  gammaEvalLp_ne_zero hm (eigenpoly_monic m j).ne_zero

end HearingTetrahedra.CrossMoment
