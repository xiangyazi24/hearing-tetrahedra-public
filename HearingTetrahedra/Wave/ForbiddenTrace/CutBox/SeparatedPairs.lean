import HearingTetrahedra.Wave.ForbiddenTrace.CutBox.ContactCells
import HearingTetrahedra.Wave.ForbiddenTrace.SeparatedPositions

/-! # The separated pair estimate

Finite speed makes the complementary word small when two adjacent marks are
farther apart than the delay between them. -/

noncomputable section
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology InnerProductSpace BigOperators SchwartzMap ContDiff
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.CutBox
open PeriodicTrace ForbiddenArc CutWord

/-- Two adjacent positions farther apart than the delay give the estimate. -/
private theorem separated_bound {U : Opens Point} (B : DirichletEigenbasis U)
    (hU : Bornology.IsBounded (U : Set Point)) {n : ℕ} (z : MarkedPoint n) (j : Fin (n+1))
    (hpos : 0 ≤ z.2 j) (hj : z.2 j < dist (z.1 (j+1)) (z.1 j)) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (o : BoxCoord n → ℝ) (β : Buffers o), SmallBuffers β z δ →
      ∃ (t : Fin (n+1)) (p : ℕ) (C : ℝ), 0 ≤ C ∧ ComplementBound B o β t (N+3) p C := by
  set D : ℝ := dist (z.1 (j+1)) (z.1 j) with hD
  let δ : ℝ := (D - z.2 j) / 8
  have hδ : 0 < δ := div_pos (sub_pos.mpr hj) (by norm_num)
  have hjj : j+1 ≠ j := by
    intro h
    rw [hD, h, dist_self] at hj
    exact absurd hj (not_lt.mpr hpos)
  refine ⟨δ, hδ, fun o β hβ => ?_⟩
  have hnear (i : Fin (n+1)) (x : Point) (hx : ∀ d, β.val (Sum.inl (i,d)) (x d) ≠ 0) :
      dist x (z.1 i) ≤ 3 * δ := by
    have hd (d : Fin 3) : |x d - z.1 i d| ≤ δ := by
      have h1 := hβ (Sum.inl (i,d)) (subset_tsupport _ (hx d))
      change x d ∈ Ioo (z.1 i d - δ) (z.1 i d + δ) at h1
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2]
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
    have h3 (d : Fin 3) : ‖(x - z.1 i) d‖^2 ≤ δ^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by
        rw [Real.norm_eq_abs]
        exact hd d) 2
    refine (Finset.sum_le_sum fun d _ => h3 d).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [sq_nonneg δ]
  have hs : SeparatedPair (m := n) 0 jointTest_zero o β j (z.2 j + δ) (D - 6*δ) :=
    { nonneg := by linarith
      lt := by
        simp only [δ]
        linarith
      delay := fun s hs => by
        have h := hβ (Sum.inr j) hs
        change s ∈ Ioo (z.2 j - δ) (z.2 j + δ) at h
        constructor <;> linarith [h.1, h.2]
      far := fun x y hx hy => by
        have h1 := hnear j x hx
        have h2 := hnear (j+1) y hy
        have h3 := dist_triangle4 (z.1 (j+1)) y x (z.1 j)
        rw [← hD, dist_comm (z.1 (j+1)) y, dist_comm y x] at h3
        linarith }
  obtain ⟨C, hC, h⟩ := exists_complement_bound_of_separated B 0 jointTest_zero o β hU
    (t := j+1) (j := j) hjj.symm hs (N+3)
  have hπ := Real.pi_pos
  refine ⟨j+1, N+3, C * (2 * Real.pi)^(N+3), mul_nonneg hC (by positivity), fun k hk a => ?_⟩
  have hk0 : 0 < k^(N+3) := pow_pos (lt_of_lt_of_le one_pos hk) _
  refine (mul_le_mul_of_nonneg_right (h k hk a) hk0.le).trans ?_
  rw [div_mul_cancel₀ _ hk0.ne', mul_assoc C, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC
  have h2 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [norm_nonneg (integerFrequency a)]

theorem separatedBound : SeparatedBound := fun v _ B _ N z j hpos hj =>
  separated_bound B (isBounded_tetrahedronInterior v) z j hpos hj N

/-- The forbidden trace statement from the contact cell bound and the local
readings alone. -/
theorem forbiddenTrace_of_contact {R : Reading} (hc : ContactCellBound R)
    (hd : LocalStrictReadings R) : ForbiddenTrace :=
  forbiddenTrace_of_reading separatedBound hc hd

end HearingTetrahedra.Wave.ForbiddenTrace.CutBox
