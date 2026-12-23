import HearingTetrahedra.GermFormula.InsertionPhysicalAxis
import HearingTetrahedra.GermFormula.InsertionPhysicalScale
import HearingTetrahedra.InsertionGerm.PairValue
import HearingTetrahedra.InsertionGerm.RelabelledSteps

/-!
# The constants of an insertion

The opening, the value at the bisector, the offset, the slope and the scale of the explicit
insertion germ in terms of the relabelled steps of the tetrahedron.
-/

noncomputable section

open Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw TetraGram CumulativeOrders ContactTypes HeatPairs
open HearingTetrahedra.GermFormula.InsertionRay (externalFactor external_times_area physical_slope
  physicalFrequency edgeChord edgeChord_norm_pos orientedAxis axis_unit axis_pairings)

variable {v : Fin 4 → Point} {σ : Equiv.Perm (Fin 4)}

/-- The scaling factor of the steps is positive. -/
theorem stepFactor_pos (hv : AffineIndependent ℝ v) : 0 < (3 * TetraGram.volume v)⁻¹ := by
  have := volume_pos v hv
  positivity

/-- The Gram determinant of two relabelled steps. -/
theorem gram_labelledStep (v : Fin 4 → Point) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    gram (labelledStep v σ i) (labelledStep v σ j) = (((3 * TetraGram.volume v)⁻¹) ^ 2) ^ 2 *
      (faceArea v (σ i) ^ 2 * faceArea v (σ j) ^ 2 - ⟪steps v (σ i), steps v (σ j)⟫ ^ 2) := by
  have hn (i : Fin 4) : ‖steps v i‖ = faceArea v i := StrictTie.Outward.outward_norm v i
  rw [labelledStep_eq, labelledStep_eq, gram_smul, gram, hn, hn]

/-- The Gram determinant of the single labels. -/
theorem gram_retained (v : Fin 4 → Point) (σ : Equiv.Perm (Fin 4)) :
    gram (labelledStep v σ 0) (labelledStep v σ 1) =
      (((3 * TetraGram.volume v)⁻¹) ^ 2) ^ 2 * retainedMinor v σ := gram_labelledStep v σ 0 1

/-- The Gram determinant of the pair. -/
theorem gram_merged (v : Fin 4 → Point) (σ : Equiv.Perm (Fin 4)) :
    gram (labelledStep v σ 2) (labelledStep v σ 3) =
      (((3 * TetraGram.volume v)⁻¹) ^ 2) ^ 2 * mergedMinor v σ := gram_labelledStep v σ 2 3

/-- The Gram determinant of the single labels is positive. -/
theorem gram_retained_pos (hv : AffineIndependent ℝ v) (σ : Equiv.Perm (Fin 4)) :
    0 < gram (labelledStep v σ 0) (labelledStep v σ 1) := by
  rw [gram_retained]
  exact mul_pos (pow_pos (pow_pos (stepFactor_pos hv) 2) 2) (retainedMinor_pos hv σ)

/-- The Gram determinant of the pair is positive. -/
theorem gram_merged_pos (hv : AffineIndependent ℝ v) (σ : Equiv.Perm (Fin 4)) :
    0 < gram (labelledStep v σ 2) (labelledStep v σ 3) := by
  rw [gram_merged]
  exact mul_pos (pow_pos (pow_pos (stepFactor_pos hv) 2) 2) (mergedMinor_pos hv σ)

/-- The square root of a Gram determinant of scaled steps. -/
theorem sqrt_scaled (hv : AffineIndependent ℝ v) (x : ℝ) :
    √((((3 * TetraGram.volume v)⁻¹) ^ 2) ^ 2 * x) = √x / (3 * TetraGram.volume v) ^ 2 := by
  have := stepFactor_pos hv
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), inv_pow, div_eq_mul_inv,
    mul_comm]

/-- The angle of two relabelled steps. -/
theorem pi_sub_angle_labelledStep (hv : AffineIndependent ℝ v) (i j : Fin 4) :
    π - angle (labelledStep v σ i) (labelledStep v σ j) = dihedral v (σ i) (σ j) := by
  rw [labelledStep_eq, labelledStep_eq, angle_smul_left_of_pos _ _ (stepFactor_pos hv),
    angle_smul_right_of_pos _ _ (stepFactor_pos hv), dihedral_eq_steps]

/-- The opening of the insertion. -/
theorem pairOpening_labelledStep (hv : AffineIndependent ℝ v) (w : ℝ) :
    pairOpening (labelledStep v σ 2) (labelledStep v σ 3) = (insertionTerm v w σ).opening := by
  rw [pairOpening, pi_sub_angle_labelledStep hv]
  rfl

/-- The value of the insertion. -/
theorem bisectorValue_labelledStep (hv : AffineIndependent ℝ v) (w : ℝ) :
    bisectorValue (labelledStep v σ 2) (labelledStep v σ 3) = (insertionTerm v w σ).value := by
  have h1 : angle (labelledStep v σ 2) (labelledStep v σ 2 + labelledStep v σ 3) =
      angle (steps v (σ 2)) (steps v (σ 2) + steps v (σ 3)) := by
    rw [labelledStep_eq, labelledStep_eq, ← smul_add,
      angle_smul_left_of_pos _ _ (stepFactor_pos hv),
      angle_smul_right_of_pos _ _ (stepFactor_pos hv)]
  rw [bisectorValue, h1, pairOpening_labelledStep hv w]
  rfl

/-- The offset of the insertion. -/
theorem offset_labelledStep (hv : AffineIndependent ℝ v) (w : ℝ) :
    ⟪labelledStep v σ 2, labelledStep v σ 3⟫ / √(gram (labelledStep v σ 2) (labelledStep v σ 3)) =
      (insertionTerm v w σ).offset := by
  rw [inner_div_sqrt_gram (gram_merged_pos hv σ), pi_sub_angle_labelledStep hv]
  rfl

/-- The slope of the insertion from the height of the exceptional direction. -/
theorem slope_labelledStep (hv : AffineIndependent ℝ v) (hg : InsertionGeometry v σ) {w : ℝ}
    (hw : 0 < w) : 2 * ‖edgeChord v σ‖⁻¹ / √(gram (labelledStep v σ 2) (labelledStep v σ 3)) =
      (insertionTerm v w σ).slope / Rigidity.cumulativeRadius v := by
  have h1 := edgeChord_norm_pos hv σ
  have h2 := hg.radius_pos hv
  have h3 := volume_pos v hv
  have h4 := Real.sqrt_pos.mpr (mergedMinor_pos hv σ)
  rw [physical_slope hv hg hw, gram_merged, sqrt_scaled hv, physicalFrequency]
  field_simp

/-- The scale of the insertion from the Gaussian mass, the single labels and the area of the
pair. -/
theorem scale_labelledStep (hv : AffineIndependent ℝ v) (hg : InsertionGeometry v σ) :
    2 * (π / √(gram (labelledStep v σ 0) (labelledStep v σ 1)) *
      (‖labelledStep v σ 0‖ ^ 2 * ‖labelledStep v σ 1‖ ^ 2 *
        (2 * √(gram (labelledStep v σ 2) (labelledStep v σ 3))))) =
      (insertionTerm v 1 σ).scale := by
  have h3 := volume_pos v hv
  have h4 := Real.sqrt_pos.mpr (retainedMinor_pos hv σ)
  have hn (i : Fin 4) : ‖labelledStep v σ i‖ = (3 * TetraGram.volume v)⁻¹ * faceArea v (σ i) := by
    rw [labelledStep_eq, norm_smul, Real.norm_of_nonneg (stepFactor_pos hv).le]
    exact congrArg _ (StrictTie.Outward.outward_norm v (σ i))
  rw [← external_times_area hv hg one_pos, externalFactor, gram_merged, gram_retained,
    sqrt_scaled hv, sqrt_scaled hv, hn, hn]
  field_simp

/-- **The height of the exceptional direction** is the inverse of the length of the edge common to
the retained faces.  The labels may be permuted. -/
theorem height_labelledStep (hv : AffineIndependent ℝ v) {a : Fin (3 + 1) → Point}
    (ha : ∑ i, a i = 0) (hb : LinearIndependent ℝ fun j : Fin 3 => a j.succ)
    {ρ : Equiv.Perm (Fin 4)} (hρ : ∀ j, a (ρ j) = labelledStep v σ j) {τ : Equiv.Perm (Fin 3)}
    {k l₀ : Fin (3 + 1)} {d : ℕ} (F : NormalFrame a τ k l₀ d)
    (h : IsNeighbour τ l₀ (ρ 2) (ρ 3) ∨ IsNeighbour τ l₀ (ρ 3) (ρ 2)) :
    F.height = ‖edgeChord v σ‖⁻¹ := by
  have h1 (j : Fin 4) : ⟪labelledStep v σ j, orientedAxis v σ⟫ =
      ‖edgeChord v σ‖⁻¹ * ((if j = 3 then 1 else 0) - (if j = 2 then 1 else 0)) := by
    rw [real_inner_comm, ← axis_pairings hv σ j, labelledStep_eq]
    rfl
  have hL : 0 < ‖edgeChord v σ‖⁻¹ := inv_pos.mpr (edgeChord_norm_pos hv σ)
  have h2 : ⟪a (ρ 2), orientedAxis v σ⟫ = -‖edgeChord v σ‖⁻¹ := by
    rw [hρ, h1, if_neg (by decide), if_pos rfl]
    ring
  have h3 : ⟪a (ρ 3), orientedAxis v σ⟫ = ‖edgeChord v σ‖⁻¹ := by
    rw [hρ, h1, if_pos rfl, if_neg (by decide)]
    ring
  have h4 (j : Fin 4) (h5 : j ≠ ρ 2) (h6 : j ≠ ρ 3) : ⟪a j, orientedAxis v σ⟫ = 0 := by
    obtain ⟨j, rfl⟩ := ρ.surjective j
    rw [hρ, h1, if_neg fun h => h6 (congrArg ρ h), if_neg fun h => h5 (congrArg ρ h), sub_zero,
      mul_zero]
  rcases h with h | h
  · exact (F.eq_normal (u := -orientedAxis v σ) ha hb (by simp) h
      (by rw [norm_neg, axis_unit hv]) hL (by rw [inner_neg_right, h2, neg_neg])
      (by rw [inner_neg_right, h3]) fun i h5 h6 => by
        rw [inner_neg_right, h4 i h5 h6, neg_zero]).2.symm
  · exact (F.eq_normal ha hb (by simp) h (axis_unit hv σ) hL h3 h2 fun i h5 h6 => h4 i h6 h5).2.symm

end HearingTetrahedra.InsertionGerm
