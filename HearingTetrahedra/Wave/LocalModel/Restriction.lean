import HearingTetrahedra.Dirichlet.FriedrichsEnergy
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Restriction of square integrable functions to a measurable set

Restriction, followed by extension by zero, is an orthogonal projection of the square integrable
functions on space.
-/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

variable (S : Set Point) (hS : MeasurableSet S)

/-- Restriction of a square integrable function to a measurable set. -/
def cut : Ambient ℂ →L[ℂ] Ambient ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u => ((Lp.memLp u).indicator hS).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add u v] with x hx
        rw [Pi.add_apply]
        by_cases h : x ∈ S
        · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h, hx, Pi.add_apply]
        · rw [indicator_of_notMem h, indicator_of_notMem h, indicator_of_notMem h, add_zero]
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c u] with x hx
        rw [Pi.smul_apply]
        by_cases h : x ∈ S
        · rw [indicator_of_mem h, indicator_of_mem h, hx, Pi.smul_apply]
        · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero] }
    1 fun u => by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [((Lp.memLp u).indicator hS).coeFn_toLp] with x hx
      rw [LinearMap.coe_mk, AddHom.coe_mk, hx, one_mul]
      exact norm_indicator_le_norm_self _ _

/-- The restriction, pointwise. -/
theorem coeFn_cut (u : Ambient ℂ) : cut S hS u =ᵐ[volume] S.indicator u :=
  ((Lp.memLp u).indicator hS).coeFn_toLp

/-- Restriction is symmetric. -/
theorem inner_cut_left (u v : Ambient ℂ) : ⟪cut S hS u, v⟫_ℂ = ⟪u, cut S hS v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_cut S hS u, coeFn_cut S hS v] with x h1 h2
  rw [h1, h2]
  by_cases h : x ∈ S <;> simp [h]

/-- Restriction is idempotent. -/
theorem cut_cut (u : Ambient ℂ) : cut S hS (cut S hS u) = cut S hS u := by
  apply Lp.ext
  filter_upwards [coeFn_cut S hS (cut S hS u), coeFn_cut S hS u] with x h1 h2
  rw [h1]
  by_cases h : x ∈ S
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, h2, indicator_of_notMem h]

end HearingTetrahedra.Wave.LocalModel
