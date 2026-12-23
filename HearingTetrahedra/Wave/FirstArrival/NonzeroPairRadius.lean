import HearingTetrahedra.Wave.FirstArrival.NonzeroPairTransport
import HearingTetrahedra.CumulativeOrders.BallsArea
import HearingTetrahedra.ContactTypes.PairDefectInvariance
import Mathlib.Tactic

/-! # Physical radius and determinant inputs for partition normalization -/

noncomputable section

open HearingTetrahedra.FourFacePaths HearingTetrahedra.TetraGram
open HearingTetrahedra.CumulativeOrders HearingTetrahedra.ContactTypes
open HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open InnerProductGeometry WithLp Matrix
open scoped BigOperators Pointwise RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival.NonzeroPairTransport

private theorem step_eq_neg_smul (v : Face → Point) (hv : AffineIndependent ℝ v) (i : Face) :
    grad v i = (-(3 * volume v)⁻¹ : ℝ) • steps v i := by
  have e := congrArg (toLp 2) (outwardGradient_eq_outwardArea v hv i)
  change toLp 2 (ofLp (-grad v i)) =
    toLp 2 ((3 * volume v)⁻¹ • AreaNormals.outwardAreaVector v i) at e
  rw [toLp_ofLp, toLp_smul] at e
  change -grad v i = (3 * volume v)⁻¹ • steps v i at e
  simpa only [neg_neg, neg_smul] using congrArg Neg.neg e

/-- The saturated partition provides a labeling by two orthogonal pairs. -/
theorem rightPairs {v : Face → Point} (hv : AffineIndependent ℝ v) (h : Pair v false) :
    ∃ σ : Equiv.Perm Face, ⟪grad v (σ 0), grad v (σ 1)⟫ = 0 ∧
      ⟪grad v (σ 2), grad v (σ 3)⟫ = 0 := by
  obtain ⟨σ, hx, hy, _⟩ := h
  obtain ⟨hab, hcd, _⟩ := saturated_pair_formula (steps v (σ 0)) (steps v (σ 1))
    (steps v (σ 2)) (steps v (σ 3)) (relabel_balance v σ) hx hy
  refine ⟨σ, ?_, ?_⟩
  · rw [step_eq_neg_smul v hv (σ 0), step_eq_neg_smul v hv (σ 1),
      real_inner_smul_left, real_inner_smul_right, hab, mul_zero, mul_zero]
  · rw [step_eq_neg_smul v hv (σ 2), step_eq_neg_smul v hv (σ 3),
      real_inner_smul_left, real_inner_smul_right, hcd, mul_zero, mul_zero]

/-- Every pair resultant is bounded by twice the largest cumulative radius.
The chart containing this diagonal need not be a winning chart. -/
theorem resultant_le_radius (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) :
    ‖grad v (σ 0) + grad v (σ 1)‖ ≤ 2 * cumulativeRadius v := by
  classical
  let P := cumulativeOrdersOfSteps (steps v ∘ σ)
  let g : ∀ k, Row (P k) := fun k => Classical.choice (row_exists (P k))
  obtain ⟨π, hp⟩ := chart_fields v hv σ g
  have he (k : Fin 3) : (g k).radius = (certificate v (π k)).radius := (hp k).choose_spec.1
  let Z := steps v (σ 0) + steps v (σ 1)
  have hZ : P 0 0 = 0 ∧ P 0 2 = Z := by
    simp [P, Z, cumulativeOrdersOfSteps, cumulativeOrders]
  have hh := (norm_sub_le (P 0 2 - mean (P 0) (g 0).weight)
    (P 0 0 - mean (P 0) (g 0).weight)).trans
    (add_le_add ((g 0).encloses 2) ((g 0).encloses 0))
  rw [sub_sub_sub_cancel_right, hZ.1, hZ.2, sub_zero, he] at hh
  let M := max (certificate v 0).radius (max (certificate v 1).radius (certificate v 2).radius)
  have hm (i : Fin 3) : (certificate v i).radius ≤ M := by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hZm : ‖Z‖ ≤ 2*M := by linarith only [hh, hm (π 0)]
  have hV : 0 < 3 * volume v := mul_pos (by norm_num) (volume_pos v hv)
  rw [step_eq_neg_smul v hv (σ 0), step_eq_neg_smul v hv (σ 1), ← smul_add,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hV)]
  change (3 * volume v)⁻¹ * ‖Z‖ ≤ 2 * (M / (3 * volume v))
  rw [show 2 * (M / (3 * volume v)) = (3 * volume v)⁻¹ * (2*M) by ring]
  exact mul_le_mul_of_nonneg_left hZm (inv_nonneg.mpr hV.le)

private theorem grad_nonzero (v : Face → Point) (hv : AffineIndependent ℝ v) (i : Face) :
    grad v i ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  have h := bary_sub v i (v i) (v j)
  rw [bary_vertex v hv, bary_vertex v hv, if_pos rfl, if_neg hj.symm, sub_zero] at h
  intro hz
  rw [hz, inner_zero_left] at h
  exact one_ne_zero h

/-- Positive scale taking the selected orthogonal resultant to length one. -/
theorem normalizedPair (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face)
    (h : ⟪grad v (σ 0), grad v (σ 1)⟫ = 0) :
    let s := ‖grad v (σ 0) + grad v (σ 1)‖
    0 < s ∧ ‖grad (s • v) (σ 0) + grad (s • v) (σ 1)‖ ^ 2 = 1 := by
  dsimp only
  have hs : 0 < ‖grad v (σ 0) + grad v (σ 1)‖ := by
    have hsq : 0 < ‖grad v (σ 0) + grad v (σ 1)‖ ^ 2 := by
      rw [norm_add_sq_real, h]
      have hh := norm_pos_iff.mpr (grad_nonzero v hv (σ 0))
      positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun he => by rw [← he, zero_pow (by decide)] at hsq; exact lt_irrefl 0 hsq)
  refine ⟨hs, ?_⟩
  rw [grad_smul v hv hs, grad_smul v hv hs, ← smul_add, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_cancel₀ hs.ne', one_pow]

/-- Squaring the scalar triple product gives its Gram polynomial when the
first two directions are orthogonal. This proof has no coordinate choices
depending on the physical tetrahedron. -/
theorem detSq_of_right {a b c : Fin 3 → ℝ} (h : a ⬝ᵥ b = 0) :
    (a ⬝ᵥ (b ⨯₃ c))^2 =
      (a ⬝ᵥ a)*(b ⬝ᵥ b)*(c ⬝ᵥ c) -
        (b ⬝ᵥ b)*(a ⬝ᵥ c)^2 - (a ⬝ᵥ a)*(b ⬝ᵥ c)^2 := by
  have he :
      (a ⬝ᵥ (b ⨯₃ c))^2 =
        (a ⬝ᵥ a)*(b ⬝ᵥ b)*(c ⬝ᵥ c) -
          (b ⬝ᵥ b)*(a ⬝ᵥ c)^2 - (a ⬝ᵥ a)*(b ⬝ᵥ c)^2 +
          2*(a ⬝ᵥ b)*(a ⬝ᵥ c)*(b ⬝ᵥ c) - (a ⬝ᵥ b)^2*(c ⬝ᵥ c) := by
    simp only [cross_apply, vec3_dotProduct, Matrix.cons_val]
    ring
  simpa [h] using he

end HearingTetrahedra.Wave.FirstArrival.NonzeroPairTransport
