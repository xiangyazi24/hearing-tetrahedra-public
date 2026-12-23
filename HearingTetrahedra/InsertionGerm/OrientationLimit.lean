import HearingTetrahedra.InsertionGerm.DriftGerm
import HearingTetrahedra.InsertionGerm.InsertionConstants
import HearingTetrahedra.InsertionGerm.ProfileSplit

/-!
# The limit of a pair of exchanged orders of a tetrahedron

Two orders of maximal radius which differ by the exchange of the two merged labels contribute the
wedge kernel at an affine function of the drift.  The labels may be permuted, so the statement
applies to every pair of merged labels.
-/

noncomputable section

open Filter Finset InnerProductGeometry MeasureTheory
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw TetraGram CumulativeOrders ContactTypes HeatPairs
open HearingTetrahedra.GermFormula.InsertionRay (edgeChord edgeChord_norm_pos)

variable {v : Fin 4 → Point} {π : Equiv.Perm (Fin 4)}

/-- The limit of the drift sums of a pair of exchanged orders. -/
def orientationLimit (v : Fin 4 → Point) (π : Equiv.Perm (Fin 4)) (l : ℝ) : ℝ :=
  Real.pi / √(gram (labelledStep v π 0) (labelledStep v π 1)) *
    (‖labelledStep v π 0‖ ^ 2 * ‖labelledStep v π 1‖ ^ 2 *
      (2 * √(gram (labelledStep v π 2) (labelledStep v π 3)) *
        ((insertionTerm v 1 π).value - wedgeKernel (insertionTerm v 1 π).opening
          ((insertionTerm v 1 π).offset -
            (insertionTerm v 1 π).slope * (l / Rigidity.cumulativeRadius v)))))

/-- **The limit of the drift sums of a pair of exchanged orders of a tetrahedron.** -/
theorem exists_orientation_limit (hv : AffineIndependent ℝ v) (hg : InsertionGeometry v π)
    {a : Fin (3 + 1) → Point} (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin 3 => a j.succ) {ρ : Equiv.Perm (Fin 4)}
    (hρ : ∀ j, a (ρ j) = labelledStep v π j) (hsingle : ∀ i, SingleRate (a i))
    (hrate : ∀ x y : Point, 0 < gram x y → PairSumRate x y)
    (hvalue : ∀ x y : Point, 0 < gram x y → PairMomentValue x y) {σ τ : Equiv.Perm (Fin 3)}
    {B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k} (S : SingleGap B)
    {B' : EnclosingBall fun k : Fin (3 + 1) => orderPoint a τ k} (S' : SingleGap B')
    {l₀ p q : Fin (3 + 1)} (hpq : (p = ρ 2 ∧ q = ρ 3) ∨ (p = ρ 3 ∧ q = ρ 2))
    (h : IsExchange σ τ l₀ p q) (hS : S.gap₀ = l₀) (hS' : S'.gap₀ = l₀)
    (hm : planeMass S.frame.dir =
      Real.pi / √(gram (labelledStep v π 0) (labelledStep v π 1)))
    (hm' : planeMass S'.frame.dir =
      Real.pi / √(gram (labelledStep v π 0) (labelledStep v π 1)))
    (hr : B'.radius = B.radius) (hslack : B.slack l₀ = 0) (hslack' : B'.slack l₀ ≠ 0) :
    ∃ C κ ε : ℝ, 0 ≤ C ∧ 0 < κ ∧ 0 < ε ∧ ∀ (m : ℕ) (l : ℝ), 0 < l → l ≤ ε →
      l ^ 2 * |S.drift m l + S'.drift m (-l) - orientationLimit v π l| ≤
        C * Real.exp (-(κ * (m : ℝ) ^ 2)) := by
  have hheight : S.frame.height = ‖edgeChord v π‖⁻¹ := by
    refine height_labelledStep hv ha hb hρ S.frame ?_
    rw [hS]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.first
    · exact Or.inr h.first
  have hG := gram_merged_pos hv π
  have hG' : 0 < gram (a p) (a q) := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [hρ, hρ]
    · rwa [gram_comm, hρ, hρ]
  obtain ⟨C, κ, ε, hC, hκ, hε, h1⟩ :=
    exists_exchange_limit ha hb (by simp) hsingle S S' h hS hS' hr hslack hslack'
      (hrate _ _ hG') (hvalue _ _ hG')
  set M := Real.pi / √(gram (labelledStep v π 0) (labelledStep v π 1)) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M * C, κ, ε, by positivity, hκ, hε, fun m l hl hle => ?_⟩
  have h2 := h1 m l hl hle
  have hprod : ∏ i ∈ (univ.erase p).erase q, ‖a i‖ ^ 2 =
      ‖labelledStep v π 0‖ ^ 2 * ‖labelledStep v π 1‖ ^ 2 := by
    have h3 : (univ.erase p).erase q = ({ρ 0, ρ 1} : Finset (Fin 4)) := by
      have h4 : ∀ ρ : Equiv.Perm (Fin 4),
          (univ.erase (ρ 2)).erase (ρ 3) = ({ρ 0, ρ 1} : Finset (Fin 4)) ∧
            (univ.erase (ρ 3)).erase (ρ 2) = ({ρ 0, ρ 1} : Finset (Fin 4)) := by
        decide
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (h4 ρ).1
      · exact (h4 ρ).2
    rw [h3, prod_pair (ρ.injective.ne (by decide)), hρ, hρ]
  have harg : (⟪labelledStep v π 2, labelledStep v π 3⟫ - 2 * l * S.frame.height) /
      √(gram (labelledStep v π 2) (labelledStep v π 3)) = (insertionTerm v 1 π).offset -
        (insertionTerm v 1 π).slope * (l / Rigidity.cumulativeRadius v) := by
    rw [sub_div, offset_labelledStep hv 1, hheight]
    have h3 := slope_labelledStep hv hg one_pos
    linear_combination (-l) * h3
  have hval : 2 * √(gram (a p) (a q)) *
      (bisectorValue (a p) (a q) -
        wedgeKernel (pairOpening (a p) (a q))
          ((⟪a p, a q⟫ - 2 * l * S.frame.height) /
            √(gram (a p) (a q)))) =
      2 * √(gram (labelledStep v π 2) (labelledStep v π 3)) *
        ((insertionTerm v 1 π).value - wedgeKernel (insertionTerm v 1 π).opening
          ((insertionTerm v 1 π).offset -
            (insertionTerm v 1 π).slope * (l / Rigidity.cumulativeRadius v))) := by
    rw [← harg, ← bisectorValue_labelledStep hv 1, ← pairOpening_labelledStep hv 1]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hρ, hρ]
    · have h3 : angle (labelledStep v π 3) (labelledStep v π 2) < Real.pi := by
        have h4 := dihedral_mem_Ioo v hv (π 3) (π 2) (π.injective.ne (by decide))
        rw [← pi_sub_angle_labelledStep hv] at h4
        linarith [h4.1]
      rw [hρ, hρ, gram_comm, real_inner_comm, pairOpening_comm,
        bisectorValue_comm (labelledStep_ne_zero hv π 2) h3]
  rw [hprod, hval] at h2
  have h5 : S.drift m l + S'.drift m (-l) - orientationLimit v π l =
      M * (S.frame.driftSum B m l + S'.frame.driftSum B' m (-l) -
        ‖labelledStep v π 0‖ ^ 2 * ‖labelledStep v π 1‖ ^ 2 *
          (2 * √(gram (labelledStep v π 2) (labelledStep v π 3)) *
            ((insertionTerm v 1 π).value - wedgeKernel (insertionTerm v 1 π).opening
              ((insertionTerm v 1 π).offset -
                (insertionTerm v 1 π).slope * (l / Rigidity.cumulativeRadius v))))) := by
    rw [SingleGap.drift, SingleGap.drift, hm, hm', orientationLimit]
    ring
  rw [h5, abs_mul, abs_of_nonneg hM0]
  calc _ = M * (l ^ 2 * _) := mul_left_comm _ _ _
    _ ≤ M * (C * Real.exp (-(κ * (m : ℝ) ^ 2))) := mul_le_mul_of_nonneg_left h2 hM0
    _ = _ := (mul_assoc _ _ _).symm

end HearingTetrahedra.InsertionGerm
