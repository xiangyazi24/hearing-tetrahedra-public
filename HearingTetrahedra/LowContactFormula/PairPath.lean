import HearingTetrahedra.LowContactFormula.PairOrder

/-!
# Cumulative points of the orders which keep two pairs together

In each of the four orders the two gaps between the pairs differ by the common resultant,
and the slacks of the two gaps inside the pairs are the inner products of the pairs.
-/

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm TetraGram

/-- The four orders which keep the pairs together. -/
def pairOrders : Finset (Equiv.Perm (Fin 3)) :=
  {1, Equiv.swap 1 2, reversed 1, reversed (Equiv.swap 1 2)}

/-- The gap before the first pair, where the order is cut. -/
def pairCut (σ : Equiv.Perm (Fin 3)) : Fin 4 := if σ = 1 ∨ σ = Equiv.swap 1 2 then 3 else 2

/-- The gap between the pairs. -/
def pairGap (σ : Equiv.Perm (Fin 3)) : Fin 4 := if σ = 1 ∨ σ = Equiv.swap 1 2 then 1 else 0

theorem pairCut_ne (σ : Equiv.Perm (Fin 3)) : pairCut σ ≠ pairGap σ := by
  unfold pairCut pairGap
  split_ifs <;> decide

variable {a : Fin 4 → Point}

/-- The cumulative points of an order of four labels. -/
theorem orderPoint_values (a : Fin 4 → Point) (σ : Equiv.Perm (Fin 3)) :
    orderPoint a σ ((0 : Fin 4) : ℕ) = a 0 ∧ orderPoint a σ ((1 : Fin 4) : ℕ) = a 0 + a (σ 0).succ ∧
      orderPoint a σ ((2 : Fin 4) : ℕ) = a 0 + a (σ 0).succ + a (σ 1).succ ∧
        orderPoint a σ ((3 : Fin 4) : ℕ) = a 0 + a (σ 0).succ + a (σ 1).succ + a (σ 2).succ := by
  have h0 : orderPoint a σ 0 = a 0 := by simp [orderPoint]
  have h1 := orderPoint_succ a σ (k := 0) (by decide)
  have h2 := orderPoint_succ a σ (k := 1) (by decide)
  have h3 := orderPoint_succ a σ (k := 2) (by decide)
  rw [h0] at h1
  rw [h1] at h2
  rw [h2] at h3
  exact ⟨h0, h1, h2, h3⟩

/-- The geometry of an order which keeps the pairs together. -/
structure PairPath (a : Fin 4 → Point) (σ : Equiv.Perm (Fin 3)) (l₁ l₂ : Fin 4)
    (s₁ s₂ : Bool) : Prop where
  order : PairOrder σ (pairCut σ) (pairGap σ) l₁ l₂ s₁ s₂
  direction : cutDirection a σ (pairCut σ) (pairGap σ) = a 0 + a 1
  first : ⟪orderPoint a σ l₁ - orderPoint a σ (pairCut σ),
    orderPoint a σ (pairGap σ) - orderPoint a σ l₁⟫ = ⟪a 0, a 1⟫
  second : ⟪orderPoint a σ l₂ - orderPoint a σ (pairCut σ),
    orderPoint a σ (pairGap σ) - orderPoint a σ l₂⟫ = ⟪a 2, a 3⟫

theorem path_one (ha : a 0 + a 1 + a 2 + a 3 = 0) : PairPath a 1 0 2 true true := by
  have h1 : pairCut 1 = 3 := by decide
  have h2 : pairGap 1 = 1 := by decide
  obtain ⟨p0, p1, p2, p3⟩ := orderPoint_values a 1
  have e0 : ((1 : Equiv.Perm (Fin 3)) 0).succ = (1 : Fin 4) := by decide
  have e1 : ((1 : Equiv.Perm (Fin 3)) 1).succ = (2 : Fin 4) := by decide
  have e2 : ((1 : Equiv.Perm (Fin 3)) 2).succ = (3 : Fin 4) := by decide
  rw [e0] at p1
  rw [e0, e1] at p2
  rw [e0, e1, e2, ha] at p3
  refine ⟨by rw [h1, h2]; exact pairOrder_one, ?_, ?_, ?_⟩
  · rw [h1, h2, cutDirection, p1, p3, sub_zero]
  · rw [h1, h2, p0, p1, p3, sub_zero, add_sub_cancel_left]
  · rw [h1, h2, p1, p2, p3, sub_zero, sub_add_cancel_left, eq_neg_of_add_eq_zero_left ha,
      inner_neg_neg, real_inner_comm]

theorem path_swap (ha : a 0 + a 1 + a 2 + a 3 = 0) :
    PairPath a (Equiv.swap 1 2) 0 2 true false := by
  have h1 : pairCut (Equiv.swap 1 2) = 3 := by decide
  have h2 : pairGap (Equiv.swap 1 2) = 1 := by decide
  obtain ⟨p0, p1, p2, p3⟩ := orderPoint_values a (Equiv.swap 1 2)
  have e0 : ((Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0).succ = (1 : Fin 4) := by decide
  have e1 : ((Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1).succ = (3 : Fin 4) := by decide
  have e2 : ((Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2).succ = (2 : Fin 4) := by decide
  have ha' : a 0 + a 1 + a 3 + a 2 = 0 := by rw [← ha]; abel
  rw [e0] at p1
  rw [e0, e1] at p2
  rw [e0, e1, e2, ha'] at p3
  refine ⟨by rw [h1, h2]; exact pairOrder_swap, ?_, ?_, ?_⟩
  · rw [h1, h2, cutDirection, p1, p3, sub_zero]
  · rw [h1, h2, p0, p1, p3, sub_zero, add_sub_cancel_left]
  · rw [h1, h2, p1, p2, p3, sub_zero, sub_add_cancel_left, eq_neg_of_add_eq_zero_left ha',
      inner_neg_neg]

theorem path_reversed_one (ha : a 0 + a 1 + a 2 + a 3 = 0) :
    PairPath a (reversed 1) 3 1 false false := by
  have h1 : pairCut (reversed 1) = 2 := by decide
  have h2 : pairGap (reversed 1) = 0 := by decide
  obtain ⟨p0, p1, p2, p3⟩ := orderPoint_values a (reversed 1)
  have e0 : ((reversed 1 : Equiv.Perm (Fin 3)) 0).succ = (3 : Fin 4) := by decide
  have e1 : ((reversed 1 : Equiv.Perm (Fin 3)) 1).succ = (2 : Fin 4) := by decide
  have e2 : ((reversed 1 : Equiv.Perm (Fin 3)) 2).succ = (1 : Fin 4) := by decide
  have ha' : a 0 + a 3 + a 2 + a 1 = 0 := by rw [← ha]; abel
  rw [e0] at p1
  rw [e0, e1] at p2
  rw [e0, e1, e2, ha'] at p3
  have p2' : a 0 + a 3 + a 2 = -a 1 := eq_neg_of_add_eq_zero_left ha'
  refine ⟨by rw [h1, h2]; exact pairOrder_reversed_one, ?_, ?_, ?_⟩
  · rw [h1, h2, cutDirection, p0, p2, p2', sub_neg_eq_add]
  · rw [h1, h2, p0, p2, p3, p2', sub_zero, zero_sub, neg_neg, real_inner_comm]
  · rw [h1, h2, p0, p1, p2, sub_add_cancel_left, sub_add_cancel_left, inner_neg_neg]

theorem path_reversed_swap (ha : a 0 + a 1 + a 2 + a 3 = 0) :
    PairPath a (reversed (Equiv.swap 1 2)) 3 1 false true := by
  have h1 : pairCut (reversed (Equiv.swap 1 2)) = 2 := by decide
  have h2 : pairGap (reversed (Equiv.swap 1 2)) = 0 := by decide
  obtain ⟨p0, p1, p2, p3⟩ := orderPoint_values a (reversed (Equiv.swap 1 2))
  have e0 : ((reversed (Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 0).succ = (2 : Fin 4) := by decide
  have e1 : ((reversed (Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 1).succ = (3 : Fin 4) := by decide
  have e2 : ((reversed (Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 2).succ = (1 : Fin 4) := by decide
  have ha' : a 0 + a 2 + a 3 + a 1 = 0 := by rw [← ha]; abel
  rw [e0] at p1
  rw [e0, e1] at p2
  rw [e0, e1, e2, ha'] at p3
  have p2' : a 0 + a 2 + a 3 = -a 1 := eq_neg_of_add_eq_zero_left ha'
  refine ⟨by rw [h1, h2]; exact pairOrder_reversed_swap, ?_, ?_, ?_⟩
  · rw [h1, h2, cutDirection, p0, p2, p2', sub_neg_eq_add]
  · rw [h1, h2, p0, p2, p3, p2', sub_zero, zero_sub, neg_neg, real_inner_comm]
  · rw [h1, h2, p0, p1, p2, sub_add_cancel_left, sub_add_cancel_left, inner_neg_neg,
      real_inner_comm]

theorem exists_path (ha : a 0 + a 1 + a 2 + a 3 = 0) {σ : Equiv.Perm (Fin 3)}
    (hσ : σ ∈ pairOrders) : ∃ l₁ l₂ s₁ s₂, PairPath a σ l₁ l₂ s₁ s₂ := by
  simp only [pairOrders, mem_insert, mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, path_one ha⟩
  · exact ⟨_, _, _, _, path_swap ha⟩
  · exact ⟨_, _, _, _, path_reversed_one ha⟩
  · exact ⟨_, _, _, _, path_reversed_swap ha⟩

/-- The slacks of the gaps of an order are zero or one of the two inner products. -/
theorem PairPath.slack {σ : Equiv.Perm (Fin 3)} {l₁ l₂ : Fin 4} {s₁ s₂ : Bool}
    (P : PairPath a σ l₁ l₂ s₁ s₂) (h₁ : 0 < ⟪a 0, a 1⟫) (h₂ : 0 < ⟪a 2, a 3⟫) (l : Fin 4) :
    (l = pairCut σ ∨ l = pairGap σ) ∨ 0 < ⟪orderPoint a σ l - orderPoint a σ (pairCut σ),
      orderPoint a σ (pairGap σ) - orderPoint a σ l⟫ := by
  rcases P.order.cases l with h | h | rfl | rfl
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (P.first ▸ h₁)
  · exact Or.inr (P.second ▸ h₂)

end HearingTetrahedra.LowContactFormula
