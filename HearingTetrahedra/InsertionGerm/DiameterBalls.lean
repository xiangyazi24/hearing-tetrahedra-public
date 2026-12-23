import HearingTetrahedra.InsertionGerm.DoubleGap
import HearingTetrahedra.InsertionGerm.ExchangedOrders
import HearingTetrahedra.InsertionGerm.SingleGapExists
import HearingTetrahedra.InsertionGerm.TriangleMass

/-!
# The balls of the orders with a common diameter

If the first label spans a diameter and all cumulative points lie in the ball over it, then every
order has the same ball.  Its center is the midpoint of the diameter, and the two inner gaps have
weight zero.
-/

noncomputable section

open Finset MeasureTheory Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a : Fin (3 + 1) → V}

/-- The position of a label relative to the sphere over the first label. -/
def excessOf (a : Fin (3 + 1) → V) (i : Fin (3 + 1)) : ℝ := ‖a i‖ ^ 2 + ⟪a 0, a i⟫

omit [InnerProductSpace ℝ V] in
/-- The cumulative points of an order of four labels with sum zero. -/
theorem orderPoint_values (ha : ∑ i, a i = 0) (τ : Equiv.Perm (Fin 3)) :
    orderPoint a τ 0 = a 0 ∧ orderPoint a τ 1 = a 0 + a (τ 0).succ ∧
      orderPoint a τ 2 = -a (τ 2).succ ∧ orderPoint a τ 3 = 0 := by
  have hsum (m : ℕ) : orderPoint a τ m = a 0 + ((if 0 < m then a (τ 0).succ else 0) +
      (if 1 < m then a (τ 1).succ else 0) + if 2 < m then a (τ 2).succ else 0) := by
    rw [orderPoint, Finset.sum_filter, Fin.sum_univ_three]
    rfl
  have h : a 0 + (a (τ 0).succ + a (τ 1).succ + a (τ 2).succ) = 0 := by
    rw [← ha, Fin.sum_univ_succ, ← Equiv.sum_comp τ, Fin.sum_univ_three]
  refine ⟨by simp [hsum], by simp [hsum], ?_, by simpa [hsum] using h⟩
  rw [eq_neg_iff_add_eq_zero, ← h, hsum]
  simp only [Nat.zero_lt_two, Nat.one_lt_two, lt_irrefl, if_true, if_false, add_zero]
  abel

/-- The distance of a point from the midpoint of the diameter. -/
theorem norm_sq_add_sub_half (x y : V) :
    ‖x + y - (1 / 2 : ℝ) • x‖ ^ 2 = (‖x‖ / 2) ^ 2 + (‖y‖ ^ 2 + ⟪x, y⟫) := by
  rw [show x + y - (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • x + y by module, norm_add_sq_real, norm_smul,
    real_inner_smul_left, Real.norm_of_nonneg (by norm_num)]
  ring

/-- The distance of the opposite point from the midpoint of the diameter. -/
theorem norm_sq_neg_sub_half (x y : V) :
    ‖-y - (1 / 2 : ℝ) • x‖ ^ 2 = (‖x‖ / 2) ^ 2 + (‖y‖ ^ 2 + ⟪x, y⟫) := by
  rw [← norm_sq_add_sub_half, ← norm_neg]
  congr 2
  module

/-- **The ball over the first label.** -/
def diameterBall (ha : ∑ i, a i = 0) (h : ∀ i : Fin 3, excessOf a i.succ ≤ 0)
    (τ : Equiv.Perm (Fin 3)) : EnclosingBall fun k : Fin (3 + 1) => orderPoint a τ k :=
  have hP := orderPoint_values ha τ
  have hc : ∑ l : Fin (3 + 1), (![1 / 2, 0, 0, 1 / 2] : Fin (3 + 1) → ℝ) l • orderPoint a τ l =
      (1 / 2 : ℝ) • a 0 := by
    rw [Fin.sum_univ_four]
    change (1 / 2 : ℝ) • orderPoint a τ 0 + (0 : ℝ) • orderPoint a τ 1 +
      (0 : ℝ) • orderPoint a τ 2 + (1 / 2 : ℝ) • orderPoint a τ 3 = _
    rw [hP.1, hP.2.2.2]
    simp
  have h0 : ‖a 0 - (1 / 2 : ℝ) • a 0‖ = ‖a 0‖ / 2 := by
    rw [show a 0 - (1 / 2 : ℝ) • a 0 = (1 / 2 : ℝ) • a 0 by module, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    ring
  have h3 : ‖(0 : V) - (1 / 2 : ℝ) • a 0‖ = ‖a 0‖ / 2 := by
    rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  { weight := ![1 / 2, 0, 0, 1 / 2]
    weight_nonneg := by
      intro k
      fin_cases k <;> norm_num
    weight_sum := by
      rw [Fin.sum_univ_four]
      change (1 / 2 : ℝ) + 0 + 0 + 1 / 2 = 1
      norm_num
    radius := ‖a 0‖ / 2
    radius_nonneg := by positivity
    encloses := by
      intro k
      rw [hc]
      fin_cases k
      · change ‖orderPoint a τ 0 - _‖ ≤ _
        rw [hP.1, h0]
      · change ‖orderPoint a τ 1 - _‖ ≤ _
        rw [hP.2.1]
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
        rw [norm_sq_add_sub_half]
        exact add_le_of_nonpos_right (h (τ 0))
      · change ‖orderPoint a τ 2 - _‖ ≤ _
        rw [hP.2.2.1]
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
        rw [norm_sq_neg_sub_half]
        exact add_le_of_nonpos_right (h (τ 2))
      · change ‖orderPoint a τ 3 - _‖ ≤ _
        rw [hP.2.2.2, h3]
    touches := by
      intro k hk
      rw [hc]
      fin_cases k
      · change ‖orderPoint a τ 0 - _‖ = _
        rw [hP.1, h0]
      · exact absurd hk (lt_irrefl _)
      · exact absurd hk (lt_irrefl _)
      · change ‖orderPoint a τ 3 - _‖ = _
        rw [hP.2.2.2, h3] }

section Ball

variable (ha : ∑ i, a i = 0) (h : ∀ i : Fin 3, excessOf a i.succ ≤ 0) (τ : Equiv.Perm (Fin 3))

/-- The center of the ball. -/
theorem center_diameterBall : (diameterBall ha h τ).center = (1 / 2 : ℝ) • a 0 := by
  have hP := orderPoint_values ha τ
  rw [EnclosingBall.center, Fin.sum_univ_four]
  change (1 / 2 : ℝ) • orderPoint a τ 0 + (0 : ℝ) • orderPoint a τ 1 +
    (0 : ℝ) • orderPoint a τ 2 + (1 / 2 : ℝ) • orderPoint a τ 3 = _
  rw [hP.1, hP.2.2.2]
  simp

/-- The slack at the first inner gap. -/
theorem slack_diameterBall_one : (diameterBall ha h τ).slack 1 = -excessOf a (τ 0).succ := by
  rw [EnclosingBall.slack, center_diameterBall]
  change (‖a 0‖ / 2) ^ 2 - ‖orderPoint a τ 1 - _‖ ^ 2 = _
  rw [(orderPoint_values ha τ).2.1, norm_sq_add_sub_half, excessOf]
  ring

/-- The slack at the second inner gap. -/
theorem slack_diameterBall_two : (diameterBall ha h τ).slack 2 = -excessOf a (τ 2).succ := by
  rw [EnclosingBall.slack, center_diameterBall]
  change (‖a 0‖ / 2) ^ 2 - ‖orderPoint a τ 2 - _‖ ^ 2 = _
  rw [(orderPoint_values ha τ).2.2.1, norm_sq_neg_sub_half, excessOf]
  ring

/-- The inner gap which is singled out, and the other one. -/
def innerGap (b : Bool) : Fin (3 + 1) := if b then 2 else 1

/-- The label next to the inner gap which is not singled out, on the outer side. -/
def farLabel (τ : Equiv.Perm (Fin 3)) (b : Bool) : Fin 3 := if b then τ 0 else τ 2

/-- The slack at the inner gap which is not singled out. -/
theorem slack_innerGap (b : Bool) :
    (diameterBall ha h τ).slack (innerGap !b) = -excessOf a (farLabel τ b).succ := by
  cases b
  · exact slack_diameterBall_two ha h τ
  · exact slack_diameterBall_one ha h τ

/-- The orders have two gaps of weight zero. -/
theorem doubleGap_diameterBall (b : Bool) :
    DoubleGap (diameterBall ha h τ) 0 3 (innerGap b) (innerGap !b) where
  cover := by revert b; decide
  nodup := by revert b; decide
  weight_cut := by
    change (0 : ℝ) < 1 / 2
    norm_num
  weight_full := by
    change (0 : ℝ) < 1 / 2
    norm_num
  weight_left := by cases b <;> rfl
  weight_right := by cases b <;> rfl

end Ball

variable [FiniteDimensional ℝ V]

/-- **A frame with prescribed full gaps.** -/
theorem DoubleGap.exists_frame {σ : Equiv.Perm (Fin 3)}
    {B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k} {k f p q : Fin (3 + 1)}
    (D : DoubleGap B k f p q) (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin 3 => a j.succ) (hV : finrank ℝ V = 3) :
    ∃ F : NormalFrame a σ k p 2, ∀ i, (F.gap i : Fin (3 + 1)) = ![q, f] i := by
  classical
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := D.ne
  obtain ⟨F⟩ := nonempty_normalFrame (σ := σ) ha hb hV k2
  have hmem (i : Fin 2) : ![q, f] i ∈ fullGaps k p := by
    fin_cases i
    · simp [fullGaps, k3.symm, k6.symm]
    · simp [fullGaps, k1.symm, k4]
  let e : Fin 2 → fullGaps k p := fun i => ⟨![q, f] i, hmem i⟩
  have he : Function.Bijective e := by
    constructor
    · intro i j hij
      have h1 : ![q, f] i = ![q, f] j := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp_all
    · rintro ⟨l, hl⟩
      have hl' : l ≠ k ∧ l ≠ p := (mem_filter.mp hl).2
      rcases D.cover l with h | h | h | h
      · exact absurd h hl'.1
      · exact ⟨1, Subtype.ext h.symm⟩
      · exact absurd h hl'.2
      · exact ⟨0, Subtype.ext h.symm⟩
  refine ⟨⟨Equiv.ofBijective e he, rfl, F.normal, F.norm_normal, fun i => ?_, F.height_pos⟩,
    fun i => rfl⟩
  have h1 := F.inner_normal (F.gap.symm (e i))
  rw [Equiv.apply_symm_apply] at h1
  exact h1

omit [FiniteDimensional ℝ V] in
/-- **The Gaussian mass of the full gaps** if one inner gap is singled out. -/
theorem planeMass_innerGap (ha : ∑ i, a i = 0) {τ : Equiv.Perm (Fin 3)} {b : Bool}
    {k : Fin (3 + 1)} {d : ℕ} (F : NormalFrame a τ k (innerGap b) d) (hk : k ≠ innerGap b)
    (hG : 0 < gram (a 0) (a (farLabel τ b).succ)) :
    planeMass F.dir = Real.pi / √(gram (a 0) (a (farLabel τ b).succ)) := by
  obtain ⟨h0, h1, h2, h3⟩ := orderPoint_values ha τ
  cases b
  · refine planeMass_frame F hk (i := 0) (j := 2) (r := 3) (by decide) hG ?_
    change gram (orderPoint a τ 0 - orderPoint a τ 3) (orderPoint a τ 2 - orderPoint a τ 3) = _
    rw [h0, h2, h3, sub_zero, sub_zero, gram, gram, norm_neg, inner_neg_right, neg_sq]
    rfl
  · refine planeMass_frame F hk (i := 0) (j := 1) (r := 3) (by decide) hG ?_
    change gram (orderPoint a τ 0 - orderPoint a τ 3) (orderPoint a τ 1 - orderPoint a τ 3) = _
    rw [h0, h1, h3, sub_zero, sub_zero, gram, gram, norm_add_sq_real, inner_add_right,
      real_inner_self_eq_norm_sq]
    change _ = ‖a 0‖ ^ 2 * ‖a (τ 0).succ‖ ^ 2 - ⟪a 0, a (τ 0).succ⟫ ^ 2
    ring

end HearingTetrahedra.InsertionGerm
