import HearingTetrahedra.GermFormula.BlockElapsedGrid
import HearingTetrahedra.BridgeReading.WalkLaw

/-!
# Exponential tilting on physical planar grids

The whole prefix is tilted by its endpoint. The test is allowed to see
every coordinate in every increment, including the untouched suffix;
thus its two label tests are not decoupled.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory Set BridgeLaw
open scoped ENNReal InnerProductSpace BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The log normalizer is the inward drift paired with the common tilt. -/
theorem planar_log_normalizer (D : PlanarBlock) :
    ⟪D.lam • (D.a + D.b),D.h⟫_ℝ = ‖D.lam • (D.a + D.b)‖^2 := by
  have horth := (real_inner_add_sub_eq_zero_iff D.q D.h).2 D.equal_speed
  rw [D.balance,real_inner_smul_left,inner_sub_right] at horth
  have hh : ⟪D.a+D.b,D.q⟫_ℝ = ⟪D.a+D.b,D.h⟫_ℝ := by
    rcases mul_eq_zero.mp horth with hc | hu
    · nlinarith [D.lam_pos]
    · exact sub_eq_zero.mp hu
  have ht := congrArg (fun x : BlockPlane => ⟪D.a+D.b,x⟫_ℝ) D.balance
  change ⟪D.a+D.b,D.q+D.h⟫_ℝ = ⟪D.a+D.b,(2*D.lam) • (D.a+D.b)⟫_ℝ at ht
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hh] at ht
  simp only [real_inner_smul_left,norm_smul,Real.norm_of_nonneg D.lam_pos.le,mul_pow]
  nlinarith only [congrArg (fun x : ℝ => D.lam*x) ht]

end HearingTetrahedra.GermFormula.BlockAmplitude
