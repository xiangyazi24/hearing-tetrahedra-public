import HearingTetrahedra.GermFormula.InsertionGapWitness
import HearingTetrahedra.InsertionGerm.ExchangedOrders
import HearingTetrahedra.InsertionGerm.RelabelledSteps

/-!
# The balls of a single insertion

For a tetrahedron with a single insertion, four of the six orders have the maximal radius, and each
of them has exactly one vanishing weight.  They form two pairs of exchanged orders.  In each pair
exactly one of the two exceptional points lies on the sphere.
-/

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw TetraGram CumulativeOrders ContactTypes HeatPairs

/-- **The certificate of a positive ball with a fourth point.**  The weights are the weights of
the ball and zero at the fourth point. -/
theorem exists_row_of_positiveBall {X Z Y O : Point} {r : ℝ}
    (hB : PositiveBall (![0, X, Z] : Fin 3 → Point) O r) (hY : ‖Y - O‖ ≤ r) :
    ∃ g : Row (![0, X, Z, Y] : Fin 4 → Point), g.radius = r ∧
      mean (![0, X, Z, Y] : Fin 4 → Point) g.weight = O ∧ g.weight 3 = 0 ∧
        ∀ i ≠ 3, 0 < g.weight i := by
  obtain ⟨hs, w, hw, hm, hO⟩ := hB
  let u : Fin 4 → ℝ := ![w 0, w 1, w 2, 0]
  have hc : mean (![0, X, Z, Y] : Fin 4 → Point) u = O := by
    simpa [mean, u, Fin.sum_univ_three, Fin.sum_univ_four] using hO
  let c : Row (![0, X, Z, Y] : Fin 4 → Point) :=
    { weight := u
      simplex := by
        refine ⟨fun j => ?_, ?_⟩
        · fin_cases j
          · exact (hw 0).le
          · exact (hw 1).le
          · exact (hw 2).le
          · exact le_rfl
        · simpa [u, Fin.sum_univ_three, Fin.sum_univ_four] using hm
      radius := r
      encloses := by
        intro j
        rw [hc]
        fin_cases j
        · exact (hs 0).le
        · exact (hs 1).le
        · exact (hs 2).le
        · exact hY
      touches := by
        intro j hj
        rw [hc]
        fin_cases j
        · exact hs 0
        · exact hs 1
        · exact hs 2
        · exact absurd hj (lt_irrefl _) }
  refine ⟨c, rfl, hc, rfl, fun i hi => ?_⟩
  fin_cases i
  · exact hw 0
  · exact hw 1
  · exact hw 2
  · exact absurd rfl hi

/-- The exceptional gap of the adjacent orders. -/
def exceptionalGap (b : Bool) : Fin (3 + 1) := if b then 1 else 2

/-- The four orders in which the merged pair is adjacent. -/
def adjacentOrders : Finset (Equiv.Perm (Fin 3)) :=
  (univ.filter fun p : Fin 3 × Bool => p.1 ≠ 2).image orientedOrder

/-- The first two representatives. -/
def adjacentRow (c : Bool) : Fin 3 := if c then 1 else 0

/-- The enumeration of the adjacent orders by the representative and the orientation. -/
def adjacentOrder (p : Bool × Bool) : adjacentOrders :=
  ⟨orientedOrder (adjacentRow p.1, p.2), by revert p; decide⟩

/-- The enumeration of the adjacent orders is bijective. -/
theorem adjacentOrder_bijective : Function.Bijective adjacentOrder := by decide

/-- **The adjacent orders of an orientation are exchanged.** -/
theorem isExchange_adjacent (b : Bool) :
    IsExchange (orientedOrder (adjacentRow true, b)) (orientedOrder (adjacentRow false, b))
      (exceptionalGap b) (if b then 3 else 2) (if b then 2 else 3) := by
  cases b
  · exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩
  · exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩

/-- The slack of an oriented ball at the exceptional gap is the scaled slack of the fourth point. -/
theorem slack_orientedStepBall {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (π : Equiv.Perm (Fin 4)) (g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ π) k)) (k : Fin 3)
    (b : Bool) : (orientedStepBall hv π g (k, b)).slack (exceptionalGap b) =
      ((3 * TetraGram.volume v)⁻¹) ^ 2 * (ballOfRow (g k)).slack 3 := by
  have h1 (l : Fin (3 + 1)) : (representativeBall hv π g k).slack l =
      ((3 * TetraGram.volume v)⁻¹) ^ 2 * (ballOfRow (g k)).slack (finRotate 4 l) :=
    (ballOfRow (g k)).slack_transport (finRotate 4) _ 0 (orderPoint_labelledStep hv π k) l
  cases b
  · exact h1 2
  · have h2 := (representativeBall hv π g k).slack_transport Fin.revPerm (-1) (labelledStep v π 0)
      (orderPoint_reversed (sum_labelledStep hv π) (rowOrder k)) 1
    refine h2.trans ?_
    rw [neg_one_sq, one_mul]
    exact h1 2

/-- The weight of an oriented ball at the exceptional gap is the weight of the fourth point. -/
theorem weight_orientedStepBall {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (π : Equiv.Perm (Fin 4)) (g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ π) k)) (k : Fin 3)
    (b : Bool) (h₀ : (g k).weight 3 = 0) (h : ∀ i ≠ 3, 0 < (g k).weight i) :
    (orientedStepBall hv π g (k, b)).weight (exceptionalGap b) = 0 ∧
      ∀ l ≠ exceptionalGap b, 0 < (orientedStepBall hv π g (k, b)).weight l := by
  cases b
  · refine ⟨h₀, fun l hl => h (finRotate 4 l) fun h1 => hl ?_⟩
    exact (finRotate 4).injective h1
  · refine ⟨h₀, fun l hl => h (finRotate 4 (Fin.revPerm l)) fun h1 => hl ?_⟩
    exact Fin.revPerm.injective ((finRotate 4).injective h1)

/-- **The balls of the orders of a single insertion.** -/
theorem exists_adjacent_balls {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    {π : Equiv.Perm (Fin 4)} (hπ : SingleInsertionLabelling v π) :
    ∃ B : ∀ τ : Equiv.Perm (Fin 3),
      EnclosingBall fun k : Fin (3 + 1) => orderPoint (labelledStep v π) τ k,
        (∀ τ ∉ adjacentOrders, (B τ).radius < Rigidity.cumulativeRadius v) ∧
        (∀ c b, (B (orientedOrder (adjacentRow c, b))).radius = Rigidity.cumulativeRadius v ∧
          (B (orientedOrder (adjacentRow c, b))).weight (exceptionalGap b) = 0 ∧
          ∀ l ≠ exceptionalGap b, 0 < (B (orientedOrder (adjacentRow c, b))).weight l) ∧
        ∃ c, ∀ b,
          (B (orientedOrder (adjacentRow c, b))).slack (exceptionalGap b) = 0 ∧
          (B (orientedOrder (adjacentRow !c, b))).slack (exceptionalGap b) ≠ 0 := by
  have hvol := volume_pos v hv
  have hlab := hπ
  obtain ⟨O, r, hB, hY, hC, hor, hnot⟩ := hπ
  obtain ⟨g₀, hr₀, hO₀, hz₀, hp₀⟩ := exists_row_of_positiveBall hB hY
  obtain ⟨g₁, hr₁, hO₁, hz₁, hp₁⟩ := exists_row_of_positiveBall hB hC
  let g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ π) k) := fun k =>
    match k with
    | 0 => g₀
    | 1 => g₁
    | 2 => Classical.choice (row_exists _)
  have hg₀ : g 0 = g₀ := rfl
  have hg₁ : g 1 = g₁ := rfl
  obtain ⟨h0, h1, h2⟩ := GermFormula.InsertionRay.triangle_omitted_gap hv hlab g
  let e := orderEquiv
  let B : ∀ τ : Equiv.Perm (Fin 3),
      EnclosingBall fun k : Fin (3 + 1) => orderPoint (labelledStep v π) τ k := fun τ =>
    (e.apply_symm_apply τ) ▸ orientedStepBall hv π g (e.symm τ)
  have hB (p) : B (orientedOrder p) = orientedStepBall hv π g p := by
    have h3 (q : Fin 3 × Bool) (hq : q = p) (h4 : e q = e p) :
        (h4 ▸ orientedStepBall hv π g q : EnclosingBall fun k : Fin (3 + 1) =>
          orderPoint (labelledStep v π) (e p) k) = orientedStepBall hv π g p := by
      subst hq
      rfl
    exact h3 _ (e.symm_apply_apply p) _
  have hR : Rigidity.cumulativeRadius v = rawMaximum v / (3 * TetraGram.volume v) := rfl
  have hslack (k : Fin 3) (b : Bool) {Y : Point} (hr : (g k).radius = r)
      (hY : ‖cumulativeOrdersOfSteps (steps v ∘ π) k 3 -
        mean (cumulativeOrdersOfSteps (steps v ∘ π) k) (g k).weight‖ = ‖Y - O‖) :
      (B (orientedOrder (k, b))).slack (exceptionalGap b) = 0 ↔ ‖Y - O‖ = r := by
    have h3 : (ballOfRow (g k)).slack 3 = r ^ 2 - ‖Y - O‖ ^ 2 := by
      rw [← hY, ← hr]
      rfl
    have h4 : 0 ≤ r := hr ▸ (ballOfRow (g k)).radius_nonneg
    rw [hB, slack_orientedStepBall, h3, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero,
      eq_comm]
    exact pow_left_inj₀ (norm_nonneg _) h4 two_ne_zero
  have hs₀ (b) := hslack 0 b (Y := -steps v (π 2)) (hg₀ ▸ hr₀) (by rw [hg₀, ← hO₀]; rfl)
  have hs₁ (b) := hslack 1 b (Y := steps v (π 0) + steps v (π 1) - -steps v (π 2)) (hg₁ ▸ hr₁)
    (by rw [hg₁, ← hO₁]; rfl)
  refine ⟨B, fun τ hτ => ?_, fun c b => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := e.surjective τ
    have hp : p.1 = 2 := by
      by_contra h
      exact hτ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩)
    change (B (orientedOrder p)).radius < _
    rw [hB, radius_orientedStepBall, hp, hR]
    exact div_lt_div_of_pos_right h2 (by positivity)
  · rw [hB, radius_orientedStepBall, hR]
    cases c
    · exact ⟨congrArg (· / _) h0, weight_orientedStepBall hv π g 0 b hz₀ hp₀⟩
    · exact ⟨congrArg (· / _) h1, weight_orientedStepBall hv π g 1 b hz₁ hp₁⟩
  · rcases hor with h | h
    · exact ⟨false, fun b => ⟨(hs₀ b).mpr h, fun h3 => hnot ⟨h, (hs₁ b).mp h3⟩⟩⟩
    · exact ⟨true, fun b => ⟨(hs₁ b).mpr h, fun h3 => hnot ⟨(hs₀ b).mp h3, h⟩⟩⟩

end HearingTetrahedra.InsertionGerm
