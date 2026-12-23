import HearingTetrahedra.BridgeGerm.ConeMass
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Reversal of an order

Enclosing balls are carried along by signed similarities and relabelings.  Reversing the cyclic
order of the directions replaces the cumulative points by their reflections, so that both orders
contribute the same integral to the leading coefficient.
-/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace EnclosingBall

variable {K L : Type*} [Fintype K] [Fintype L] {p : K → V} {q : L → V}

/-- The weighted mean of the images of the points under a signed similarity. -/
theorem sum_weight_transport (B : EnclosingBall p) (τ : L ≃ K) (r : ℝ)
    (t : V) (h : ∀ l, q l = r • p (τ l) + t) :
    ∑ l, B.weight (τ l) • q l = r • (∑ k, B.weight k • p k) + t := by
  calc
    _ = ∑ l, B.weight (τ l) • (r • p (τ l) + t) := by simp only [h]
    _ = ∑ k, B.weight k • (r • p k + t) := Equiv.sum_comp τ fun k => B.weight k • (r • p k + t)
    _ = _ := by
      simp only [smul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_smul, B.weight_sum, one_smul, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

/-- The image of an enclosing ball under a signed similarity and a relabeling. -/
def transport (B : EnclosingBall p) (τ : L ≃ K) (r : ℝ) (t : V)
    (h : ∀ l, q l = r • p (τ l) + t) : EnclosingBall q where
  weight l := B.weight (τ l)
  weight_nonneg l := B.weight_nonneg _
  weight_sum := (Equiv.sum_comp τ B.weight).trans B.weight_sum
  radius := |r| * B.radius
  radius_nonneg := mul_nonneg (abs_nonneg _) B.radius_nonneg
  encloses l := by
    rw [B.sum_weight_transport τ r t h, h, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (B.encloses _) (abs_nonneg _)
  touches l hl := by
    rw [B.sum_weight_transport τ r t h, h, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, B.touches _ hl]

/-- Slacks are multiplied by the square of the ratio. -/
theorem slack_transport (B : EnclosingBall p) (τ : L ≃ K) (r : ℝ) (t : V)
    (h : ∀ l, q l = r • p (τ l) + t) (l : L) :
    (B.transport τ r t h).slack l = r ^ 2 * B.slack (τ l) := by
  have hc : (B.transport τ r t h).center = r • B.center + t := B.sum_weight_transport τ r t h
  rw [slack, slack, hc, h, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
  change (|r| * B.radius) ^ 2 - _ = _
  rw [mul_pow, mul_pow, sq_abs]
  ring

end EnclosingBall

variable {a : Fin (n + 1) → V}

/-- The order traversed backwards. -/
def reversed (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := Fin.revPerm.trans σ

/-- The cumulative points of the reversed order are the reflected cumulative points. -/
theorem orderPoint_reversed (ha : ∑ i, a i = 0) (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    orderPoint a (reversed σ) k = (-1 : ℝ) • orderPoint a σ (Fin.revPerm k : Fin (n + 1)) + a 0 := by
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < k), a (reversed σ j).succ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬(j : ℕ) < (Fin.rev k : Fin (n + 1))),
        a (σ j).succ := by
    refine Finset.sum_equiv Fin.revPerm (fun j => ?_) fun j _ => rfl
    have := j.2
    have := k.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev]
    omega
  have h2 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun j => (j : ℕ) < (Fin.rev k : Fin (n + 1))) fun j => a (σ j).succ
  have h3 : a 0 + ∑ j : Fin n, a (σ j).succ = 0 := by
    rw [Equiv.sum_comp σ fun j => a j.succ, ← Fin.sum_univ_succ, ha]
  rw [orderPoint, orderPoint, h1, Fin.revPerm_apply, neg_one_smul]
  rw [← h2] at h3
  refine sub_eq_zero.mp (Eq.trans ?_ h3)
  abel

/-- The gaps of the reversed order at the reflected displacement. -/
theorem orderGap_reversed (z : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    orderGap 0 (-z) (reversed σ) k = orderGap 0 z σ (Fin.revPerm k) := by
  have h (m : ℕ) (hm : m ≤ n + 1) :
      orderTime 0 (-z) (reversed σ) m = -orderTime 0 z σ (n + 1 - m) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [orderTime]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
    by_cases hj : j < n
    · have h1 : n + 1 - (j + 1) = (n - 1 - j) + 1 := by omega
      have h2 : n - 1 - j < n := by omega
      rw [Nat.succ_eq_add_one, h1]
      simp only [orderTime, hj, h2, dif_pos, Pi.neg_apply, reversed, Equiv.trans_apply,
        Fin.revPerm_apply]
      congr 3
      ext
      simp only [Fin.val_rev]
      omega
    · have h1 : n + 1 - (j + 1) = 0 := by omega
      rw [Nat.succ_eq_add_one, h1]
      simp [orderTime, hj]
  have hk := k.2
  have h1 : ((Fin.revPerm k : Fin (n + 1)) : ℕ) = n - k := by
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [orderGap, orderGap, h _ (by omega), h _ (by omega), h1]
  have h2 : n + 1 - ((k : ℕ) + 1) = n - k := by omega
  have h3 : n + 1 - (k : ℕ) = n - k + 1 := by omega
  rw [h2, h3]
  ring

/-- The ball of the reversed order. -/
def reversedBall (ha : ∑ i, a i = 0) {σ : Equiv.Perm (Fin n)}
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) :
    EnclosingBall fun k : Fin (n + 1) => orderPoint a (reversed σ) k :=
  B.transport Fin.revPerm (-1) (a 0) (orderPoint_reversed ha σ)

/-- The ball of the reversed order has the same radius. -/
theorem radius_reversedBall (ha : ∑ i, a i = 0) {σ : Equiv.Perm (Fin n)}
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) :
    (reversedBall ha B).radius = B.radius := by
  change |(-1 : ℝ)| * B.radius = B.radius
  norm_num

/-- Full contact is preserved by reversal. -/
theorem hasFullContact_reversedBall (ha : ∑ i, a i = 0) {σ : Equiv.Perm (Fin n)}
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (R : ℝ) :
    HasFullContact (reversedBall ha B) R ↔ HasFullContact B R := by
  have h1 (k : Fin (n + 1)) : (reversedBall ha B).slack k = B.slack (Fin.revPerm k) := by
    refine (B.slack_transport Fin.revPerm (-1) (a 0) (orderPoint_reversed ha σ) k).trans ?_
    ring
  rw [HasFullContact, HasFullContact, radius_reversedBall]
  refine and_congr_right fun _ => ?_
  simp only [h1]
  exact Equiv.forall_congr_left (p := fun k => B.weight (Fin.revPerm k) = 0 →
    B.slack (Fin.revPerm k) = 0) Fin.revPerm |>.trans (by simp)

/-- An order and its reversal contribute the same integral. -/
theorem lintegral_orderDensity_reversedBall (ha : ∑ i, a i = 0) {σ : Equiv.Perm (Fin n)}
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (R : ℝ) :
    ∫⁻ z, orderDensity (reversedBall ha B) R z = ∫⁻ z, orderDensity B R z := by
  rw [← lintegral_neg_eq_self (μ := (volume : Measure (Fin n → ℝ)))
    (orderDensity (reversedBall ha B) R)]
  refine lintegral_congr fun z => ?_
  have h1 : -z ∈ gapCone (reversedBall ha B) ↔ z ∈ gapCone B := by
    simp only [gapCone, Set.mem_ofPred_eq, orderGap_reversed]
    exact Equiv.forall_congr_left (p := fun k => B.weight (Fin.revPerm k) = 0 →
      0 ≤ orderGap 0 z σ (Fin.revPerm k)) Fin.revPerm |>.trans (by simp)
  have h2 : directionForm a (-z) = directionForm a z := by
    simp [directionForm, neg_smul, Finset.sum_neg_distrib]
  rw [orderDensity, orderDensity, h2]
  have h3 := and_congr (hasFullContact_reversedBall ha B R) h1
  by_cases h : HasFullContact B R ∧ z ∈ gapCone B
  · rw [if_pos h, if_pos (h3.mpr h)]
  · rw [if_neg h, if_neg fun h' => h (h3.mp h')]

end HearingTetrahedra.BridgeGerm
