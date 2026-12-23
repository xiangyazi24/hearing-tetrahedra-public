import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Refining retained delays on positive simplices

There are `d + 1` fine gaps and `d` independent coordinates. The residual gap
is written first. The volume element on a fixed-total fibre is Lebesgue
measure on the independent coordinates, not intrinsic surface area in the
ambient hyperplane. This convention gives both the unit shear Jacobian and
the inverse `d`th power in the conditional density.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace HearingTetrahedra.Wave.ForbiddenArc

/-- Complete the free gaps with the residual gap to obtain a given total. -/
def simplexGaps {d : ℕ} (τ : ℝ) (x : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (τ - ∑ i, x i) x

/-- Refinement preserves the entire delay of this block. -/
@[simp] theorem sum_simplexGaps {d : ℕ} (τ : ℝ) (x : Fin d → ℝ) :
    ∑ j, simplexGaps τ x j = τ := by
  rw [Fin.sum_univ_succ]
  simp [simplexGaps]

/-- All the fine gaps, including the residual one, scale together. -/
theorem simplexGaps_smul {d : ℕ} (r τ : ℝ) (x : Fin d → ℝ) (j : Fin (d+1)) :
    simplexGaps (r * τ) (r • x) j = r * simplexGaps τ x j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [simplexGaps, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  · simp [simplexGaps, Pi.smul_apply, smul_eq_mul]

/-- The density in free physical coordinates induced by a density in
proportion coordinates. Its support restrictions are imposed on the latter. -/
def simplexDensity {d : ℕ} (b : (Fin d → ℝ) → ℝ) (τ : ℝ) (x : Fin d → ℝ) : ℝ :=
  (τ ^ d)⁻¹ * b (τ⁻¹ • x)

/-- The exact normalized simplex integral, also for a one-piece split. -/
theorem integral_simplexDensity {d : ℕ} (b : (Fin d → ℝ) → ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    (∫ x, simplexDensity b τ x) = ∫ p, b p := by
  simp only [simplexDensity, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume b hτ.le,
    Module.finrank_fin_fun, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hτ.ne'), one_mul]

/-- Product Lebesgue measure is exactly preserved on passing from independent
fine gaps to the free coordinates and the total gap. -/
theorem measurePreserving_simplexGapShear (d : ℕ) :
    MeasurePreserving (fun z : (Fin d → ℝ) × ℝ => (z.1, z.2 + ∑ i, z.1 i))
      ((volume : Measure (Fin d → ℝ)).prod volume)
      ((volume : Measure (Fin d → ℝ)).prod volume) := by
  refine MeasurePreserving.skew_product (g := fun (x : Fin d → ℝ) (u : ℝ) => u + ∑ i, x i)
    (MeasurePreserving.id (volume : Measure (Fin d → ℝ))) ?_ ?_
  · change Measurable (fun z : (Fin d → ℝ) × ℝ => z.2 + ∑ i, z.1 i)
    fun_prop
  · exact Filter.Eventually.of_forall fun x =>
      (measurePreserving_add_right (volume : Measure ℝ) (∑ i, x i)).map_eq

/-- The proportion belonging to each piece at the barycentre. -/
def equalProportion (d : ℕ) : ℝ := ((d : ℝ) + 1)⁻¹

private theorem equalProportion_pos (d : ℕ) : 0 < equalProportion d := by
  unfold equalProportion
  positivity

private theorem simplexGaps_barycenter (d : ℕ) (j : Fin (d + 1)) :
    simplexGaps 1 (fun _ : Fin d => equalProportion d) j = equalProportion d := by
  refine Fin.cases ?_ (fun _ => rfl) j
  simp only [simplexGaps, Fin.cons_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, equalProportion]
  have h : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h]; ring

/-- The open band of proportions between one half and twice the equal share.
It controls the residual coordinate as well as the free ones. -/
def simplexBand (d : ℕ) : Set (Fin d → ℝ) :=
  ⋂ j : Fin (d + 1), (fun p : Fin d → ℝ => simplexGaps 1 p j) ⁻¹'
    Ioo (equalProportion d / 2) (2 * equalProportion d)

private theorem isOpen_simplexBand (d : ℕ) : IsOpen (simplexBand d) := by
  unfold simplexBand
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_Ioo.preimage
  refine Fin.cases ?_ (fun i => ?_) j
  · change Continuous (fun p : Fin d → ℝ => 1 - ∑ i, p i)
    fun_prop
  · change Continuous (fun p : Fin d → ℝ => p i)
    fun_prop

/-- Smooth, nonnegative, compactly supported unit-mass proportion densities
exist inside the strict band. No endpoint cutoff is required afterwards. -/
theorem exists_simplex_bump (d : ℕ) :
    ∃ b : (Fin d → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧
      (∀ p, 0 ≤ b p) ∧ tsupport b ⊆ simplexBand d ∧ (∫ p, b p) = 1 := by
  let c : Fin d → ℝ := fun _ => equalProportion d
  have hc : c ∈ simplexBand d := by
    apply mem_iInter.mpr
    intro j
    change equalProportion d / 2 < simplexGaps 1 c j ∧
      simplexGaps 1 c j < 2 * equalProportion d
    rw [show simplexGaps 1 c j = equalProportion d from simplexGaps_barycenter d j]
    constructor <;> linarith [equalProportion_pos d]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_simplexBand d) c hc
  let B : ContDiffBump c := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨B.normed volume, B.contDiff_normed, B.hasCompactSupport_normed,
    B.nonneg_normed, ?_, B.integral_normed⟩
  rw [B.tsupport_normed_eq]
  intro p hp
  apply hball
  have hp' : dist p c ≤ ε/2 := Metric.mem_closedBall.mp hp
  exact Metric.mem_ball.mpr (lt_of_le_of_lt hp' (by linarith))

end HearingTetrahedra.Wave.ForbiddenArc
