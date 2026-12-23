import HearingTetrahedra.InsertionGerm.PairOrder
import HearingTetrahedra.InsertionGerm.SingleOrder

/-!
# Two orders which differ by an exchange of neighbours

If two orders differ only by the exchange of the labels next to the exceptional gap, their
cumulative points agree outside this gap.  Balls of the same radius with positive weights outside
the gap therefore have the same center, and the unit normals are opposite.
-/

noncomputable section

open Finset MeasureTheory Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ τ : Equiv.Perm (Fin n)}

/-- The second order arises from the first by the exchange of the labels next to a gap. -/
structure IsExchange (σ τ : Equiv.Perm (Fin n)) (l₀ p q : Fin (n + 1)) : Prop where
  /-- The labels next to the gap in the first order. -/
  first : IsNeighbour σ l₀ p q
  /-- The labels next to the gap in the second order. -/
  second : IsNeighbour τ l₀ q p
  /-- The other labels have the same positions. -/
  other : ∀ i, i ≠ p → i ≠ q → rank τ i = rank σ i

/-- The exchange is symmetric. -/
theorem IsExchange.symm {l₀ p q : Fin (n + 1)} (h : IsExchange σ τ l₀ p q) :
    IsExchange τ σ l₀ q p :=
  ⟨h.second, h.first, fun i hq hp => (h.other i hp hq).symm⟩

omit [InnerProductSpace ℝ V] in
/-- **The cumulative points agree outside the gap.** -/
theorem IsExchange.orderPoint_eq {l₀ p q : Fin (n + 1)} (h : IsExchange σ τ l₀ p q) {l : ℕ}
    (hl : l ≠ l₀) : orderPoint a τ l = orderPoint a σ l := by
  rw [orderPoint_eq_sum_rank, orderPoint_eq_sum_rank]
  refine sum_congr rfl fun i _ => ?_
  have hiff : rank τ i ≤ l ↔ rank σ i ≤ l := by
    by_cases hp : i = p
    · rw [hp, h.second.after, h.first.before]
      omega
    · by_cases hq : i = q
      · rw [hq, h.second.before, h.first.after]
        omega
      · rw [h.other i hp hq]
  simp only [hiff]

/-- **Balls with the same radius and the same contact points have the same center.** -/
theorem center_eq_of_contact {K : Type*} [Fintype K] {P P' : K → V} (B : EnclosingBall P)
    (B' : EnclosingBall P') {l₀ : K} (hP : ∀ l ≠ l₀, P' l = P l) (h₀ : B.weight l₀ = 0)
    (h₀' : B'.weight l₀ = 0) (hw : ∀ l ≠ l₀, B.slack l = 0) (hw' : ∀ l ≠ l₀, B'.slack l = 0)
    (hr : B'.radius = B.radius) : B'.center = B.center := by
  have key (l : K) (hl : l ≠ l₀) : ⟪P l, B'.center - B.center⟫ =
      (‖B'.center‖ ^ 2 - ‖B.center‖ ^ 2) / 2 := by
    have h1 : ‖P l - B.center‖ = B.radius :=
      (sq_eq_sq₀ (norm_nonneg _) B.radius_nonneg).mp (sub_eq_zero.mp (hw l hl)).symm
    have h2 : ‖P' l - B'.center‖ = B'.radius :=
      (sq_eq_sq₀ (norm_nonneg _) B'.radius_nonneg).mp (sub_eq_zero.mp (hw' l hl)).symm
    rw [hP l hl, hr, ← h1] at h2
    have h3 := congrArg (· ^ 2) h2
    beta_reduce at h3
    rw [norm_sub_sq_real, norm_sub_sq_real] at h3
    rw [inner_sub_right]
    linarith
  have hc (C : EnclosingBall P) (h : C.weight l₀ = 0) : ⟪C.center, B'.center - B.center⟫ =
      (‖B'.center‖ ^ 2 - ‖B.center‖ ^ 2) / 2 := by
    rw [EnclosingBall.center, sum_inner]
    have h1 (l : K) : ⟪C.weight l • P l, B'.center - B.center⟫ =
        C.weight l * ((‖B'.center‖ ^ 2 - ‖B.center‖ ^ 2) / 2) := by
      rw [real_inner_smul_left]
      by_cases hl : l = l₀
      · rw [hl, h, zero_mul, zero_mul]
      · rw [key l hl]
    simp only [h1, ← sum_mul, C.weight_sum, one_mul]
  have hc' : ⟪B'.center, B'.center - B.center⟫ = (‖B'.center‖ ^ 2 - ‖B.center‖ ^ 2) / 2 := by
    nth_rewrite 1 [EnclosingBall.center]
    rw [sum_inner]
    have h1 (l : K) : ⟪B'.weight l • P' l, B'.center - B.center⟫ =
        B'.weight l * ((‖B'.center‖ ^ 2 - ‖B.center‖ ^ 2) / 2) := by
      rw [real_inner_smul_left]
      by_cases hl : l = l₀
      · rw [hl, h₀', zero_mul, zero_mul]
      · rw [hP l hl, key l hl]
    simp only [h1, ← sum_mul, B'.weight_sum, one_mul]
  have h1 : ⟪B'.center - B.center, B'.center - B.center⟫ = 0 := by
    rw [inner_sub_left, hc', hc B h₀, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h1)

variable [FiniteDimensional ℝ V]

/-- Vectors with the same pairings with all labels are equal. -/
theorem eq_of_inner_label (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (hV : finrank ℝ V = n) {u w : V} (h : ∀ i, ⟪a i, u⟫ = ⟪a i, w⟫) : u = w := by
  have h2 := hb.span_eq_top_of_card_eq_finrank' (by rw [hV, Fintype.card_fin])
  have h3 : u - w ∈ (Submodule.span ℝ (Set.range fun j : Fin n => a j.succ))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [inner_sub_right, h, sub_self]
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  rw [h2, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h3
  exact sub_eq_zero.mp h3

/-- **The normal of an order is determined by its pairings**: a unit vector which is orthogonal to
the single labels and has opposite pairings with the two labels of the pair is the normal, and the
pairing is the height. -/
theorem NormalFrame.eq_normal {k l₀ p q : Fin (n + 1)} {d : ℕ} (F : NormalFrame a σ k l₀ d)
    (ha : ∑ i, a i = 0) (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (hV : finrank ℝ V = n) (h : IsNeighbour σ l₀ p q) {u : V} {c : ℝ} (hu : ‖u‖ = 1) (hc : 0 < c)
    (hp : ⟪a p, u⟫ = c) (hq : ⟪a q, u⟫ = -c) (hi : ∀ i, i ≠ p → i ≠ q → ⟪a i, u⟫ = 0) :
    u = F.normal ∧ c = F.height := by
  obtain ⟨hpF, hqF, hF⟩ := F.inner_label ha h
  have hH : 0 < F.height := F.height_pos
  have h1 : F.height • u = c • F.normal := by
    refine eq_of_inner_label hb hV fun i => ?_
    rw [real_inner_smul_right, real_inner_smul_right]
    by_cases hip : i = p
    · rw [hip, hp, hpF, mul_comm]
    · by_cases hiq : i = q
      · rw [hiq, hq, hqF]
        ring
      · rw [hi i hip hiq, hF i hip hiq, mul_zero, mul_zero]
  have h2 : c = F.height := by
    have h3 := congrArg norm h1
    rw [norm_smul, norm_smul, hu, F.norm_normal, Real.norm_of_nonneg hH.le,
      Real.norm_of_nonneg hc.le, mul_one, mul_one] at h3
    exact h3.symm
  rw [h2] at h1
  exact ⟨smul_right_injective V hH.ne' h1, h2⟩

/-- **Exchanged orders have opposite normals and the same height.** -/
theorem IsExchange.normal_eq {l₀ p q k k' : Fin (n + 1)} {d d' : ℕ} (h : IsExchange σ τ l₀ p q)
    (ha : ∑ i, a i = 0) (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (hV : finrank ℝ V = n) (F : NormalFrame a σ k l₀ d) (F' : NormalFrame a τ k' l₀ d') :
    F'.normal = -F.normal ∧ F'.height = F.height := by
  obtain ⟨h1, h2, h3⟩ := F'.inner_label ha h.second
  obtain ⟨h4, h5⟩ := F.eq_normal (u := -F'.normal) (c := F'.height) ha hb hV h.first
    (by rw [norm_neg, F'.norm_normal]) F'.height_pos (by rw [inner_neg_right, h2, neg_neg])
    (by rw [inner_neg_right, h1]) fun i hp hq => by rw [inner_neg_right, h3 i hq hp, neg_zero]
  exact ⟨by rw [← h4, neg_neg], h5⟩

omit [FiniteDimensional ℝ V] in
/-- **Exchanged orders see the pair at the same drift.** -/
theorem IsExchange.pairDrift_eq {l₀ p q : Fin (n + 1)} (h : IsExchange σ τ l₀ p q)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (B' : EnclosingBall fun k : Fin (n + 1) => orderPoint a τ k) (h₀ : B.weight l₀ = 0)
    (h₀' : B'.weight l₀ = 0) (hw : ∀ l ≠ l₀, B.slack l = 0) (hw' : ∀ l ≠ l₀, B'.slack l = 0)
    (hr : B'.radius = B.radius) : pairDrift B' l₀ = pairDrift B l₀ := by
  rw [pairDrift, pairDrift, h.orderPoint_eq (Nat.succ_ne_self _), center_eq_of_contact B B'
    (fun l hl => h.orderPoint_eq fun h1 => hl (Fin.ext h1)) h₀ h₀' hw hw' hr]

end HearingTetrahedra.InsertionGerm
