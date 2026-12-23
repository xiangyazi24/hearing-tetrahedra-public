import HearingTetrahedra.LowContactFormula.PairBlocks
import HearingTetrahedra.LowContactFormula.TripleBall

/-!
# The companions of the orders with one merged pair

The companion of each of the four orders is a product of two blocks with one label and of a sum over
the distances inside the pair with a fixed sign.  The two orders with the same triangle add up to
the full sum over the pair.
-/

noncomputable section

open Finset Module Filter
open scoped RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm TetraGram GermFormula.BlockAmplitude LowContact LowContactGerm

variable {a : Fin 4 → Point}

/-- The gap inside the pair. -/
def insideGap (σ : Equiv.Perm (Fin 3)) : Fin 4 := if σ = 1 ∨ σ = Equiv.swap 1 2 then 0 else 3

/-- The gap at the third contact. -/
def outsideGap (σ : Equiv.Perm (Fin 3)) : Fin 4 := if σ = 1 ∨ σ = Equiv.swap 1 2 then 2 else 1

/-- The sign of the distance inside the pair. -/
def insideSign (σ : Equiv.Perm (Fin 3)) : Bool := decide (σ = 1 ∨ σ = Equiv.swap 1 2)

/-- The sequence of the two single steps. -/
def outsideSign (σ : Equiv.Perm (Fin 3)) : Bool := decide (σ = 1 ∨ σ = reversed (Equiv.swap 1 2))

/-- The geometry of each of the four orders, with its gaps and signs as functions of the order. -/
theorem triplePath_of_mem (ha : a 0 + a 1 + a 2 + a 3 = 0) {σ : Equiv.Perm (Fin 3)}
    (hσ : σ ∈ pairOrders) :
    TriplePath a σ (insideGap σ) (outsideGap σ) (insideSign σ) (outsideSign σ) := by
  simp only [pairOrders, mem_insert, mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl
  · rw [show insideGap 1 = 0 by decide, show outsideGap 1 = 2 by decide,
      show insideSign 1 = true by decide, show outsideSign 1 = true by decide]
    exact triplePath_one ha
  · rw [show insideGap (Equiv.swap 1 2) = 0 by decide, show outsideGap (Equiv.swap 1 2) = 2 by
      decide,
      show insideSign (Equiv.swap 1 2) = true by decide,
      show outsideSign (Equiv.swap 1 2) = false by decide]
    exact triplePath_swap ha
  · rw [show insideGap (reversed 1) = 3 by decide, show outsideGap (reversed 1) = 1 by decide,
      show insideSign (reversed 1) = false by decide,
      show outsideSign (reversed 1) = false by decide]
    exact triplePath_reversed_one ha
  · rw [show insideGap (reversed (Equiv.swap 1 2)) = 3 by decide,
      show outsideGap (reversed (Equiv.swap 1 2)) = 1 by decide,
      show insideSign (reversed (Equiv.swap 1 2)) = false by decide,
      show outsideSign (reversed (Equiv.swap 1 2)) = true by decide]
    exact triplePath_reversed_swap ha

/-- The drift of the single steps. -/
def outerDrift (a : Fin 4 → Point) (s : Bool) (ξ : Point) : Point :=
  centerOffset (a 0 + a 1) (-lastStep a s) + ξ

/-- The shift of the pair. -/
def innerShift (a : Fin 4 → Point) (s : Bool) : Point :=
  centerShift (a 0 + a 1) (-lastStep a s)

/-- The sum over the distances inside the pair. -/
def pairSum (a : Fin 4 → Point) (K : ℕ) (ξ : Point) (I : Finset ℤ) : ℝ :=
  ∑ x ∈ I, blockTerm K ![a 0, a 1] (pairDrift (a 0) (a 1) ξ) ![0, x]

namespace TripleSteps

variable (P : TripleSteps a)

include P

/-- The single steps are critical. -/
theorem outer_critical (s : Bool) {ξ : Point} (h₂ : ⟪ξ, a 2⟫ = 0) (h₃ : ⟪ξ, a 3⟫ = 0) :
    2 * ⟪outerDrift a s ξ + lastStep a s, otherStep a s⟫ + ‖otherStep a s‖ ^ 2 = 0 ∧
      2 * ⟪outerDrift a s ξ, lastStep a s⟫ + ‖lastStep a s‖ ^ 2 = 0 := by
  have hl : ⟪ξ, lastStep a s⟫ = 0 := by cases s <;> assumption
  have ho : ⟪ξ, otherStep a s⟫ = 0 := by cases s <;> assumption
  have h4 := centerOffset_right (P.side_minor_pos s)
  have h5 := centerOffset_left (P.side_minor_pos s)
  rw [inner_neg_right, norm_neg] at h4
  have h6 : a 0 + a 1 = -(otherStep a s + lastStep a s) := by
    rw [eq_neg_iff_add_eq_zero, ← P.sum_steps s]
    abel
  rw [outerDrift]
  generalize centerOffset (a 0 + a 1) (-lastStep a s) = q at *
  constructor
  · rw [h6, inner_neg_right, norm_neg, inner_add_right, norm_add_sq_real] at h5
    rw [inner_add_left, inner_add_left, ho, real_inner_comm (otherStep a s) (lastStep a s)]
    linarith
  · rw [inner_add_left, hl]
    linarith

/-- The shift of the pair is orthogonal to the merged side. -/
theorem shift_perp (s : Bool) : ⟪innerShift a s, a 0 + a 1⟫ = 0 :=
  centerShift_perp (P.side_minor_pos s)

variable {σ : Equiv.Perm (Fin 3)} {l₁ l₂ : Fin 4} {s₁ s₂ : Bool}

/-- **The companion of one order.** -/
theorem companion_eq (T : TriplePath a σ l₁ l₂ s₁ s₂) {κ φ γ : Fin 4} {late : Bool}
    (C : TripleContacts (P.ball T) κ φ γ l₁) (c₁ : late = false → κ = pairCut σ)
    (c₂ : late = true → κ = pairGap σ) (m : ℕ) {ξ : Point} (h₂ : ⟪ξ, a 2⟫ = 0)
    (h₃ : ⟪ξ, a 3⟫ = 0) : orderCompanion (P.ball T) κ (longConfigs (P.ball T) γ) m ξ =
      outerTerm (m ^ 2) (a 2) (a 3) (outerDrift a s₂ ξ) s₂ *
        pairSum a (m ^ 2) (innerShift a s₂ + ξ) (side s₁ (m ^ 2)) := by
  have h1 : orderPoint a σ (pairGap σ) - orderPoint a σ (pairCut σ) = a 0 + a 1 := T.direction
  have h2 : orderPoint a σ l₂ - orderPoint a σ (pairCut σ) = -lastStep a s₂ := T.outside
  have h01 : a 0 + a 1 = -(a 2 + a 3) := by
    rw [eq_neg_iff_add_eq_zero, ← P.sum]
    abel
  have hA : ⟪ξ, a 0 + a 1⟫ = 0 := by
    rw [h01, inner_neg_right, inner_add_right, h₂, h₃, add_zero, neg_zero]
  have hl : ⟪ξ, lastStep a s₂⟫ = 0 := by cases s₂ <;> assumption
  have hpoint (l : Fin 4) (hl' : l ≠ l₁) :
      ⟪ξ, orderPoint a σ l - orderPoint a σ (pairCut σ)⟫ = 0 := by
    rcases T.order.order.cases l with rfl | rfl | rfl | rfl
    · rw [sub_self, inner_zero_right]
    · rw [h1, hA]
    · exact absurd rfl hl'
    · rw [h2, inner_neg_right, hl, neg_zero]
  have hdrift : cutDrift (P.ball T) κ = (P.ball T).center - orderPoint a σ κ := by
    rw [cutDrift, EnclosingBall.center]
    simp only [cutDirection, smul_sub]
    rw [sum_sub_distrib, ← sum_smul, (P.ball T).weight_sum, one_smul]
  have hcenter : cutDrift (P.ball T) κ = centerOffset (a 0 + a 1) (-lastStep a s₂) -
      (orderPoint a σ κ - orderPoint a σ (pairCut σ)) := by
    rw [hdrift]
    refine ((P.triangle T).center_sub κ).trans ?_
    rw [h1, h2]
  have hw₁ : pairDrift (a 0) (a 1) (innerShift a s₂ + ξ) = outerDrift a s₂ ξ + (a 2 + a 3) := by
    have h5 : a 2 + a 3 = -(a 0 + a 1) := by rw [h01, neg_neg]
    rw [h5, pairDrift, innerShift, centerShift, outerDrift]
    module
  have hcrit : subsetExponent ![a 0, a 1] (pairDrift (a 0) (a 1) (innerShift a s₂ + ξ)) univ = 0 :=
    pairDrift_critical _ _ (by rw [inner_add_left, P.shift_perp, hA, add_zero])
  have hc := P.outer_critical s₂ h₂ h₃
  rw [orderCompanion_eq (by rw [Fin.sum_univ_four]; exact P.sum) (P.ball T) C.weight_k
    (longConfigs (P.ball T) γ) m fun l hl => ?_]
  · rw [pairSum, mul_sum]
    refine T.order.order.sum_longConfigs (P.ball T) (fun l => ?_) m _
      (fun x => outerTerm (m ^ 2) (a 2) (a 3) (outerDrift a s₂ ξ) s₂ *
        blockTerm (m ^ 2) ![a 0, a 1] (pairDrift (a 0) (a 1) (innerShift a s₂ + ξ)) ![0, x])
      fun c hk hf hl => ?_
    · constructor
      · rintro (h | h) rfl
        · exact h.ne' C.weight_l
        · exact C.ne_gl h
      · intro h
        rcases C.cases l with rfl | rfl | rfl | rfl
        · exact Or.inl C.weight_k
        · exact Or.inl C.weight_f
        · exact Or.inr rfl
        · exact absurd rfl h
    · have hplaces : TriplePlaces (configPlaces σ κ m c) (m ^ 2) (signed s₁ (c l₁)) late s₂ := by
        cases late
        · rw [c₁ rfl]
          exact T.order.before (m ^ 2) c hk.ge hf.ge hl.ge
        · rw [c₂ rfl]
          exact T.order.between (m ^ 2) c hk.ge hf.ge hl.ge
      refine hplaces.placedMoment_eq (fun i => Nat.le_add_right _ _) (fun h => ?_) (fun h => ?_)
        hcrit (fun hs => ?_) fun hs => ?_
      · have h6 : cutDrift (P.ball T) κ + ξ = outerDrift a s₂ ξ := by
          rw [hcenter, c₁ h, sub_self, sub_zero, outerDrift]
        rw [h6]
        exact ⟨rfl, hw₁⟩
      · have h6 : cutDrift (P.ball T) κ + ξ = outerDrift a s₂ ξ - (a 0 + a 1) := by
          rw [hcenter, c₂ h, h1, outerDrift]
          abel
        rw [h6]
        refine ⟨?_, by abel⟩
        rw [hw₁, h01]
        abel
      · subst hs
        exact hc
      · subst hs
        exact ⟨hc.2, hc.1⟩
  · have hl' : l ≠ l₁ := fun h => by
      rw [h, C.weight_l] at hl
      exact lt_irrefl _ hl
    have h5 : cutDirection a σ κ l = (orderPoint a σ l - orderPoint a σ (pairCut σ)) -
        (orderPoint a σ κ - orderPoint a σ (pairCut σ)) := by
      rw [cutDirection]
      abel
    rw [h5, real_inner_comm, inner_sub_right, hpoint l hl', hpoint κ C.ne_kl.symm, sub_zero]

omit P in
/-- The sum of the four products. -/
theorem sum_products (K : ℕ) (ξ : Point) :
    ∑ σ ∈ pairOrders, outerTerm K (a 2) (a 3) (outerDrift a (outsideSign σ) ξ) (outsideSign σ) *
      pairSum a K (innerShift a (outsideSign σ) + ξ) (side (insideSign σ) K) =
        outerTerm K (a 2) (a 3) (outerDrift a true ξ) true *
          pairSum a K (innerShift a true + ξ) (Icc (-(K : ℤ)) K) +
        outerTerm K (a 2) (a 3) (outerDrift a false ξ) false *
          pairSum a K (innerShift a false + ξ) (Icc (-(K : ℤ)) K) := by
  rw [pairOrders, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton,
    show insideSign 1 = true by decide, show outsideSign 1 = true by decide,
    show insideSign (Equiv.swap 1 2) = true by decide,
    show outsideSign (Equiv.swap 1 2) = false by decide,
    show insideSign (reversed 1) = false by decide,
    show outsideSign (reversed 1) = false by decide,
    show insideSign (reversed (Equiv.swap 1 2)) = false by decide,
    show outsideSign (reversed (Equiv.swap 1 2)) = true by decide]
  simp only [pairSum]
  rw [← sum_side, ← sum_side]
  ring

/-- The product of the two single blocks converges at an exponential rate. -/
theorem exists_outer_error (s : Bool) (W : ℝ) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ ξ : Point, ‖ξ‖ ≤ W →
    ⟪ξ, a 2⟫ = 0 → ⟪ξ, a 3⟫ = 0 → ∀ K : ℕ,
      |outerTerm K (a 2) (a 3) (outerDrift a s ξ) s - ‖a 2‖ ^ 2 * ‖a 3‖ ^ 2| ≤
        C * Real.exp (-(c * K)) := by
  have hm := P.retained_minor
  have h0 : gramMinor (a 2) (a 3) = ‖a 2‖ ^ 2 * ‖a 3‖ ^ 2 - ⟪a 2, a 3⟫ ^ 2 := rfl
  have h2 : a 2 ≠ 0 := by
    intro h
    rw [h0, h, norm_zero, inner_zero_left] at hm
    norm_num at hm
  have h3 : a 3 ≠ 0 := by
    intro h
    rw [h0, h, norm_zero, inner_zero_right] at hm
    norm_num at hm
  have ho : otherStep a s ≠ 0 := by cases s <;> assumption
  have hl : lastStep a s ≠ 0 := by cases s <;> assumption
  set W' := ‖centerOffset (a 0 + a 1) (-lastStep a s)‖ + W + ‖lastStep a s‖ with hW'
  obtain ⟨C₁, c₁, hC₁, hc₁, e₁⟩ := exists_single_error ho W'
  obtain ⟨C₂, c₂, hC₂, hc₂, e₂⟩ := exists_single_error hl W'
  refine ⟨C₁ * C₂ + C₁ * ‖lastStep a s‖ ^ 2 + ‖otherStep a s‖ ^ 2 * C₂, min c₁ c₂, by positivity,
    lt_min hc₁ hc₂, fun ξ hξ p₂ p₃ K => ?_⟩
  obtain ⟨k₁, k₂⟩ := P.outer_critical s p₂ p₃
  have hd : ‖outerDrift a s ξ‖ ≤ ‖centerOffset (a 0 + a 1) (-lastStep a s)‖ + W :=
    (norm_add_le _ _).trans (by gcongr)
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  set X := Real.exp (-(min c₁ c₂ * K)) with hX
  have hX1 : X ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := lt_min hc₁ hc₂
    have : 0 ≤ min c₁ c₂ * K := by positivity
    linarith)
  have x₁ := (e₁ (outerDrift a s ξ + lastStep a s)
    ((norm_add_le _ _).trans (add_le_add hd le_rfl)) k₁ K).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hK))) hC₁)
  have x₂ := (e₂ (outerDrift a s ξ) (hd.trans (le_add_of_nonneg_right (norm_nonneg _))) k₂ K).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hK))) hC₂)
  have h4 := abs_mul_sub_mul_le (Real.exp_pos _).le hX1 x₁ x₂ hC₁ hC₂
    (abs_of_nonneg (sq_nonneg _)).le (abs_of_nonneg (sq_nonneg _)).le
  refine le_of_eq_of_le ?_ h4
  congr 1
  cases s
  · rw [outerTerm, if_neg Bool.false_ne_true]
    change singleTerm K (a 2) _ * singleTerm K (a 3) (_ + a 2) - _ =
      singleTerm K (a 3) (_ + a 2) * singleTerm K (a 2) _ - ‖a 3‖ ^ 2 * ‖a 2‖ ^ 2
    ring
  · rw [outerTerm, if_pos rfl]
    rfl

end TripleSteps

end HearingTetrahedra.LowContactFormula
