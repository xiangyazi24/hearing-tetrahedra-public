import HearingTetrahedra.CrossMoment.OUGridLaw
import Mathlib.Probability.BrownianMotion.Basic

/-! # Standardized innovations of Brownian time-change grids

The normalized scalar increments have joint product law for arbitrary
strictly ordered deterministic times. 
-/
noncomputable section
namespace HearingTetrahedra.CrossMoment.OUNoiseLaw
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Scalar normalized increment between deterministic consecutive samples. -/
def innovation {Ω : Type*} {n : ℕ} (B : ℝ≥0 → Ω → ℝ)
    (t : Fin (n+1) → ℝ≥0) (i : Fin n) (ω : Ω) : ℝ :=
  (Real.sqrt (↑(t i.succ-t i.castSucc):ℝ))⁻¹ *
    (B (t i.succ) ω-B (t i.castSucc) ω)

theorem delta_pos {n : ℕ} {t : Fin (n+1) → ℝ≥0} (ht : StrictMono t) (i : Fin n) :
    0 < t i.succ-t i.castSucc :=
  tsub_pos_of_lt (ht (Fin.castSucc_lt_succ : i.castSucc < i.succ))

theorem innovation_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {n : ℕ} {t : Fin (n+1) → ℝ≥0} (ht : StrictMono t) (i : Fin n) :
    HasLaw (innovation B t i) (gaussianReal 0 1) μ := by
  let v : ℝ≥0 := t i.succ-t i.castSucc
  have hv : 0 < v := delta_pos ht i
  have hle : t i.castSucc ≤ t i.succ := ht.monotone (Fin.castSucc_lt_succ : i.castSucc < i.succ).le
  have hl : HasLaw (B (t i.succ) - B (t i.castSucc)) (gaussianReal 0 v) μ := by
    convert hB.hasLaw_sub (t i.succ) (t i.castSucc) using 2
    apply NNReal.eq
    change (v:ℝ) = dist (t i.succ : ℝ) (t i.castSucc : ℝ)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
    exact NNReal.coe_sub hle
  let a : ℝ := (Real.sqrt (v:ℝ))⁻¹
  have ha : a^2*(v:ℝ) = 1 := by
    dsimp only [a]
    rw [inv_pow,Real.sq_sqrt v.coe_nonneg]
    exact inv_mul_cancel₀ (by exact_mod_cast hv.ne')
  have ha' : NNReal.mk (a^2) (sq_nonneg a) * v = 1 := NNReal.eq ha
  have hs := gaussianReal_const_mul hl a
  rw [mul_zero,ha'] at hs
  exact hs

/-- The standardized record, not just a covariance matrix, has
the product of the standard Gaussian laws. -/
theorem innovation_record {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {n : ℕ} {t : Fin (n+1) → ℝ≥0} (ht : StrictMono t) :
    HasLaw (fun ω i => innovation B t i ω)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) μ := by
  have hl (i : Fin n) := innovation_law hB ht i
  have hind := hB.hasIndepIncrements n t ht.monotone
  have hind' : iIndepFun (innovation B t) μ :=
    hind.comp
      (fun i (z:ℝ) => (Real.sqrt (↑(t i.succ-t i.castSucc):ℝ))⁻¹*z)
      (fun _ => measurable_const.mul measurable_id)
  have hm : AEMeasurable (fun ω i => innovation B t i ω) μ :=
    aemeasurable_pi_lambda _ fun i => (hl i).aemeasurable
  refine ⟨hm,?_⟩
  rw [hind'.map_fun_eq_pi_map (fun i => (hl i).aemeasurable)]
  congr 1
  funext i
  exact (hl i).map_eq

end HearingTetrahedra.CrossMoment.OUNoiseLaw
