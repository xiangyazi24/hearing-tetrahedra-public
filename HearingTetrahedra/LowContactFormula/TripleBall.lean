import HearingTetrahedra.LowContactFormula.TripleGeometry
import HearingTetrahedra.LowContactFormula.TripleOrder
import HearingTetrahedra.LowContactFormula.TriplePath

/-!
# The balls of the orders with one merged pair

If the triangle of the merged pair and the two single steps is not obtuse and the cumulative point
inside the pair lies strictly in its circle, the circle is the largest section of the ball of the
order.  At most one of the three contacts has weight zero, and the cut is placed at another one.
-/

noncomputable section

open Finset Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm TetraGram

/-- Four steps whose pair `0, 1` is merged into the side of a triangle with the sides `2, 3`. -/
structure TripleSteps (a : Fin 4 → Point) : Prop where
  sum : a 0 + a 1 + a 2 + a 3 = 0
  merged : 0 < ⟪a 0, a 1⟫
  retained : ⟪a 2, a 3⟫ ≤ 0
  before : 0 ≤ ⟪a 2, a 2 + a 3⟫
  after : 0 ≤ ⟪a 3, a 2 + a 3⟫
  merged_minor : 0 < gramMinor (a 0) (a 1)
  retained_minor : 0 < gramMinor (a 2) (a 3)
  strict : |⟪a 2, a 3⟫ * crossMinor (a 0) (a 1) (a 2) (a 3)| <
    ⟪a 0, a 1⟫ * gramMinor (a 2) (a 3)

/-- The step which ends the triangle at the third contact. -/
def lastStep (a : Fin 4 → Point) (s : Bool) : Point := if s then a 3 else a 2

/-- The other single step. -/
def otherStep (a : Fin 4 → Point) (s : Bool) : Point := if s then a 2 else a 3

/-- The triangle of an order has a right angle. -/
def RightAngled (a : Fin 4 → Point) : Prop :=
  ⟪a 2, a 3⟫ = 0 ∨ ⟪a 2, a 2 + a 3⟫ = 0 ∨ ⟪a 3, a 2 + a 3⟫ = 0

namespace TripleSteps

variable {a : Fin 4 → Point} (P : TripleSteps a)

include P

/-- The merged pair and the two single steps sum to zero. -/
theorem sum_steps (s : Bool) : a 0 + a 1 + otherStep a s + lastStep a s = 0 := by
  cases s
  · rw [← P.sum]
    change a 0 + a 1 + a 3 + a 2 = _
    abel
  · exact P.sum

omit P in
/-- The minor of the two single steps does not depend on their order. -/
theorem minor_steps (s : Bool) :
    gramMinor (otherStep a s) (lastStep a s) = gramMinor (a 2) (a 3) := by
  cases s
  · exact gramMinor_comm _ _
  · rfl

omit P in
/-- The inner product of the two single steps does not depend on their order. -/
theorem inner_steps (s : Bool) : ⟪otherStep a s, lastStep a s⟫ = ⟪a 2, a 3⟫ := by
  cases s
  · exact real_inner_comm _ _
  · rfl

/-- The minor of two sides of the triangle is the minor of the two single steps. -/
theorem side_minor (s : Bool) :
    gramMinor (a 0 + a 1) (-lastStep a s) = gramMinor (a 2) (a 3) := by
  rw [gramMinor_side (P.sum_steps s), minor_steps]

/-- The triangle of an order is not degenerate. -/
theorem side_minor_pos (s : Bool) : 0 < gramMinor (a 0 + a 1) (-lastStep a s) := by
  rw [P.side_minor]
  exact P.retained_minor

/-- The inner products at the three vertices of the triangle. -/
theorem inner_cut (s : Bool) :
    ⟪a 0 + a 1, -lastStep a s⟫ = ⟪lastStep a s, a 2 + a 3⟫ := by
  have h : a 0 + a 1 = -(a 2 + a 3) := by
    rw [eq_neg_iff_add_eq_zero, ← P.sum]
    abel
  rw [h, inner_neg_neg, real_inner_comm]

/-- The inner product at the second vertex of the triangle. -/
theorem inner_gap (s : Bool) :
    ‖a 0 + a 1‖ ^ 2 - ⟪a 0 + a 1, -lastStep a s⟫ = ⟪otherStep a s, a 2 + a 3⟫ := by
  have h : a 0 + a 1 = -(a 2 + a 3) := by
    rw [eq_neg_iff_add_eq_zero, ← P.sum]
    abel
  have h2 : a 2 + a 3 - lastStep a s = otherStep a s := by
    cases s
    · exact add_sub_cancel_left _ _
    · exact add_sub_cancel_right _ _
  rw [h, inner_neg_neg, norm_neg, ← real_inner_self_eq_norm_sq, ← inner_sub_right, h2]
  exact real_inner_comm _ _

/-- The inner product at the third vertex of the triangle. -/
theorem inner_last (s : Bool) :
    ‖-lastStep a s‖ ^ 2 - ⟪a 0 + a 1, -lastStep a s⟫ = -⟪a 2, a 3⟫ := by
  rw [side_sub (P.sum_steps s), inner_steps]

/-- The angle at the first vertex is not obtuse. -/
theorem cut_nonneg (s : Bool) : 0 ≤ ⟪a 0 + a 1, -lastStep a s⟫ := by
  rw [P.inner_cut]
  cases s
  · exact P.before
  · exact P.after

/-- The angle at the second vertex is not obtuse. -/
theorem gap_nonneg (s : Bool) : 0 ≤ ‖a 0 + a 1‖ ^ 2 - ⟪a 0 + a 1, -lastStep a s⟫ := by
  rw [P.inner_gap]
  cases s
  · exact P.after
  · exact P.before

/-- The angle at the third vertex is not obtuse. -/
theorem last_nonneg (s : Bool) : 0 ≤ ‖-lastStep a s‖ ^ 2 - ⟪a 0 + a 1, -lastStep a s⟫ := by
  rw [P.inner_last]
  linarith [P.retained]

/-- The triangle has a right angle if and only if one of the three inner products vanishes. -/
theorem rightAngled_iff (s : Bool) : RightAngled a ↔ ⟪a 0 + a 1, -lastStep a s⟫ = 0 ∨
    ‖a 0 + a 1‖ ^ 2 - ⟪a 0 + a 1, -lastStep a s⟫ = 0 ∨
      ‖-lastStep a s‖ ^ 2 - ⟪a 0 + a 1, -lastStep a s⟫ = 0 := by
  rw [P.inner_gap, P.inner_last, P.inner_cut, neg_eq_zero, RightAngled]
  cases s
  · change _ ↔ ⟪a 2, _⟫ = 0 ∨ ⟪a 3, _⟫ = 0 ∨ _
    tauto
  · change _ ↔ ⟪a 3, _⟫ = 0 ∨ ⟪a 2, _⟫ = 0 ∨ _
    tauto

/-- The shifts of the two orientations are opposite. -/
theorem shift_false : centerShift (a 0 + a 1) (-lastStep a false) =
    -centerShift (a 0 + a 1) (-lastStep a true) := by
  rw [← centerShift_neg (P.side_minor_pos true)]
  congr 1
  change -a 2 = a 0 + a 1 - -a 3
  rw [sub_neg_eq_add, eq_comm, eq_neg_iff_add_eq_zero, ← P.sum]
  abel

/-- The strict inequality at the point inside the pair. -/
theorem shift_strict (s : Bool) :
    2 * |⟪centerShift (a 0 + a 1) (-lastStep a s), a 0⟫| < ⟪a 0, a 1⟫ := by
  have h1 : 2 * |⟪centerShift (a 0 + a 1) (-lastStep a true), a 0⟫| < ⟪a 0, a 1⟫ := by
    have h2 := inner_shift_first P.sum P.retained_minor
    have h3 := P.strict
    rw [← h2, abs_mul, abs_of_pos P.retained_minor, abs_mul, abs_two] at h3
    exact lt_of_mul_lt_mul_right h3 P.retained_minor.le
  cases s
  · rw [P.shift_false, inner_neg_left, abs_neg]
    exact h1
  · exact h1

/-- The slack of the point inside the pair. -/
theorem inside_slack (s₁ s₂ : Bool) :
    0 < 2 * ⟪centerOffset (a 0 + a 1) (-lastStep a s₂), if s₁ then a 0 else a 1⟫ -
      ‖if s₁ then a 0 else a 1‖ ^ 2 := by
  have h1 := P.shift_strict s₂
  have h2 := centerShift_perp (P.side_minor_pos s₂)
  have h3 : centerOffset (a 0 + a 1) (-lastStep a s₂) =
      centerShift (a 0 + a 1) (-lastStep a s₂) + (1 / 2 : ℝ) • (a 0 + a 1) := by
    rw [centerShift, sub_add_cancel]
  have h4 := le_abs_self ⟪centerShift (a 0 + a 1) (-lastStep a s₂), a 0⟫
  have h5 := neg_abs_le ⟪centerShift (a 0 + a 1) (-lastStep a s₂), a 0⟫
  rw [inner_add_right] at h2
  rw [h3]
  cases s₁
  · rw [if_neg Bool.false_ne_true, inner_add_left, real_inner_smul_left, inner_add_left,
      real_inner_self_eq_norm_sq]
    linarith
  · rw [if_pos rfl, inner_add_left, real_inner_smul_left, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_comm (a 0) (a 1)]
    linarith

variable {σ : Equiv.Perm (Fin 3)} {l₁ l₂ : Fin 4} {s₁ s₂ : Bool}

/-- The triangle of an order. -/
theorem triangle (T : TriplePath a σ l₁ l₂ s₁ s₂) :
    TriangleData (fun l : Fin (3 + 1) => orderPoint a σ l) (pairCut σ) (pairGap σ) l₂ := by
  have h1 : orderPoint a σ (pairGap σ) - orderPoint a σ (pairCut σ) = a 0 + a 1 := T.direction
  have h2 : orderPoint a σ l₂ - orderPoint a σ (pairCut σ) = -lastStep a s₂ := T.outside
  have h3 : orderPoint a σ l₁ - orderPoint a σ (pairCut σ) = if s₁ then a 0 else a 1 := T.inside
  refine ⟨T.order.order.cut_ne, T.order.order.second_ne.1.symm, T.order.order.second_ne.2.symm,
    ?_, ?_, ?_, ?_, fun l => ?_⟩
  · rw [h1, h2]
    exact P.side_minor_pos s₂
  · rw [h1, h2]
    exact P.cut_nonneg s₂
  · rw [h1, h2]
    exact P.gap_nonneg s₂
  · rw [h1, h2]
    exact P.last_nonneg s₂
  · rw [h1, h2]
    rcases T.order.order.cases l with rfl | rfl | rfl | rfl
    · rw [sub_self, inner_zero_right, norm_zero]
      norm_num
    · rw [h1, centerOffset_left (P.side_minor_pos s₂), sub_self]
    · rw [h3]
      exact (P.inside_slack s₁ s₂).le
    · rw [h2, centerOffset_right (P.side_minor_pos s₂), sub_self]

/-- The ball of an order. -/
def ball (T : TriplePath a σ l₁ l₂ s₁ s₂) :
    EnclosingBall fun l : Fin (3 + 1) => orderPoint a σ l := (P.triangle T).ball

/-- The square of the radius of the ball of an order. -/
theorem ball_radius_sq (T : TriplePath a σ l₁ l₂ s₁ s₂) : (P.ball T).radius ^ 2 =
    ‖a 0 + a 1‖ ^ 2 * (‖a 2‖ ^ 2 * ‖a 3‖ ^ 2) / (4 * gramMinor (a 2) (a 3)) := by
  have h1 : orderPoint a σ (pairGap σ) - orderPoint a σ (pairCut σ) = a 0 + a 1 := T.direction
  have h2 : orderPoint a σ l₂ - orderPoint a σ (pairCut σ) = -lastStep a s₂ := T.outside
  have h3 := norm_sq_centerOffset (P.side_minor_pos s₂)
  have h4 : a 0 + a 1 - -lastStep a s₂ = -otherStep a s₂ := by
    rw [sub_neg_eq_add, eq_neg_iff_add_eq_zero, ← P.sum_steps s₂]
    abel
  rw [P.side_minor, h4, norm_neg, norm_neg] at h3
  change ‖centerOffset _ _‖ ^ 2 = _
  rw [h1, h2, h3]
  cases s₂
  · change ‖a 0 + a 1‖ ^ 2 * ‖a 2‖ ^ 2 * ‖a 3‖ ^ 2 / _ = _
    rw [mul_assoc]
  · change ‖a 0 + a 1‖ ^ 2 * ‖a 3‖ ^ 2 * ‖a 2‖ ^ 2 / _ = _
    rw [mul_assoc, mul_comm (‖a 3‖ ^ 2)]

/-- At most one angle of the triangle is right. -/
private theorem two_pos (s : Bool) : (0 < ⟪a 0 + a 1, -lastStep a s⟫ ∧
      0 < ‖a 0 + a 1‖ ^ 2 - ⟪a 0 + a 1, -lastStep a s⟫) ∨
    (0 < ⟪a 0 + a 1, -lastStep a s⟫ ∧ ‖a 0 + a 1‖ ^ 2 - ⟪a 0 + a 1, -lastStep a s⟫ = 0 ∧
      0 < ‖-lastStep a s‖ ^ 2 - ⟪a 0 + a 1, -lastStep a s⟫) ∨
    (⟪a 0 + a 1, -lastStep a s⟫ = 0 ∧ 0 < ‖a 0 + a 1‖ ^ 2 - ⟪a 0 + a 1, -lastStep a s⟫ ∧
      0 < ‖-lastStep a s‖ ^ 2 - ⟪a 0 + a 1, -lastStep a s⟫) := by
  have h := P.side_minor_pos s
  have h1 := P.cut_nonneg s
  have h2 := P.gap_nonneg s
  have h3 := P.last_nonneg s
  have h4 : gramMinor (a 0 + a 1) (-lastStep a s) = ‖a 0 + a 1‖ ^ 2 * ‖-lastStep a s‖ ^ 2 -
    ⟪a 0 + a 1, -lastStep a s⟫ ^ 2 := rfl
  rw [h4] at h
  have h5 := sq_nonneg ‖a 0 + a 1‖
  have h6 := sq_nonneg ‖-lastStep a s‖
  generalize ‖a 0 + a 1‖ ^ 2 = x at *
  generalize ‖-lastStep a s‖ ^ 2 = y at *
  generalize ⟪a 0 + a 1, -lastStep a s⟫ = z at *
  rcases h1.eq_or_lt with h7 | h7
  · subst h7
    have h8 : 0 < x * y := by linarith
    have h9 : 0 < x := h5.lt_of_ne fun h' => by rw [← h', zero_mul] at h8; exact lt_irrefl _ h8
    have h10 : 0 < y := h6.lt_of_ne fun h' => by rw [← h', mul_zero] at h8; exact lt_irrefl _ h8
    exact Or.inr (Or.inr ⟨rfl, by linarith, by linarith⟩)
  rcases h2.eq_or_lt with h8 | h8
  · have h9 : x = z := by linarith
    subst h9
    refine Or.inr (Or.inl ⟨h7, h8.symm, ?_⟩)
    have h10 : 0 < x * (y - x) := by linarith [sq x, mul_sub x y x]
    exact (mul_pos_iff_of_pos_left h7).mp h10
  · exact Or.inl ⟨h7, h8⟩

omit P in
/-- The contacts from the signs of the three barycentric coordinates. -/
private theorem contacts_of_signs {B : EnclosingBall fun l : Fin (3 + 1) => orderPoint a σ l}
    {k f g l₁ : Fin 4} {x y z m : ℝ} {R : Prop} (hkf : k ≠ f) (hkg : k ≠ g) (hfg : f ≠ g)
    (n1 : l₁ ≠ k) (n2 : l₁ ≠ f) (n3 : l₁ ≠ g) (hc : ∀ l, l = k ∨ l = f ∨ l = l₁ ∨ l = g)
    (wk : 0 < B.weight k ↔ 0 < x) (wf : 0 < B.weight f ↔ 0 < y) (wg : 0 < B.weight g ↔ 0 < z)
    (sv : ∀ l, l = k ∨ l = f ∨ l = g → B.slack l = 0) (hw : B.weight l₁ = 0)
    (hs : 0 < B.slack l₁) (hm : 0 < m)
    (g1 : gramMinor (cutDirection a σ k f) (cutDirection a σ k g) = m)
    (g2 : gramMinor (cutDirection a σ k g) (cutDirection a σ k f) = m)
    (g3 : gramMinor (cutDirection a σ f g) (cutDirection a σ f k) = m)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hR : R ↔ x = 0 ∨ y = 0 ∨ z = 0)
    (h : (0 < x ∧ 0 < y) ∨ (0 < x ∧ y = 0 ∧ 0 < z) ∨ (x = 0 ∧ 0 < y ∧ 0 < z)) :
    ∃ (κ φ γ : Fin 4) (late : Bool), TripleContacts B κ φ γ l₁ ∧
      gramMinor (cutDirection a σ κ φ) (cutDirection a σ κ γ) = m ∧
        (B.weight γ = 0 ↔ R) ∧ (late = false → κ = k) ∧ (late = true → κ = f) := by
  have hzero {l : Fin 4} {x : ℝ} (h : 0 < B.weight l ↔ 0 < x) (hx : 0 ≤ x) :
      B.weight l = 0 ↔ x = 0 := by
    constructor
    · intro h0
      by_contra h'
      exact (h.mpr (hx.lt_of_ne (Ne.symm h'))).ne' h0
    · intro h0
      by_contra h'
      exact (h.mp (B.weight_pos h')).ne' h0
  rcases h with ⟨p1, p2⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
  · refine ⟨k, f, g, false, ⟨hkf, hkg, hfg, n1, n2, n3, fun l => ?_, wk.mpr p1, wf.mpr p2,
      sv _ (Or.inr (Or.inr rfl)), hw, hs, g1.symm ▸ hm⟩, g1, ?_, fun _ => rfl,
      fun h => absurd h (by decide)⟩
    · rcases hc l with h | h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]
    · rw [hzero wg hz, hR]
      exact ⟨fun h => Or.inr (Or.inr h), fun h => (h.resolve_left p1.ne').resolve_left p2.ne'⟩
  · refine ⟨k, g, f, false, ⟨hkg, hkf, hfg.symm, n1, n3, n2, fun l => ?_, wk.mpr p1, wg.mpr p3,
      sv _ (Or.inr (Or.inl rfl)), hw, hs, g2.symm ▸ hm⟩, g2, ?_, fun _ => rfl,
      fun h => absurd h (by decide)⟩
    · rcases hc l with h | h | h | h
      exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inl h)]
    · rw [hzero wf hy, hR]
      exact ⟨fun h => Or.inr (Or.inl h), fun _ => p2⟩
  · refine ⟨f, g, k, true, ⟨hfg, hkf.symm, hkg.symm, n2, n3, n1, fun l => ?_, wf.mpr p2,
      wg.mpr p3, sv _ (Or.inl rfl), hw, hs, g3.symm ▸ hm⟩, g3, ?_,
      fun h => absurd h (by decide), fun _ => rfl⟩
    · rcases hc l with h | h | h | h
      exacts [Or.inr (Or.inr (Or.inl h)), Or.inl h, Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inl h)]
    · rw [hzero wk hx, hR]
      exact ⟨fun h => Or.inl h, fun _ => p1⟩

/-- **The contacts of an order**, with a cut of positive weight before or after the pair. -/
theorem exists_contacts (T : TriplePath a σ l₁ l₂ s₁ s₂) :
    ∃ (κ φ γ : Fin 4) (late : Bool), TripleContacts (P.ball T) κ φ γ l₁ ∧
      gramMinor (cutDirection a σ κ φ) (cutDirection a σ κ γ) = gramMinor (a 2) (a 3) ∧
        ((P.ball T).weight γ = 0 ↔ RightAngled a) ∧
          (late = false → κ = pairCut σ) ∧ (late = true → κ = pairGap σ) := by
  have h1 : orderPoint a σ (pairGap σ) - orderPoint a σ (pairCut σ) = a 0 + a 1 := T.direction
  have h2 : orderPoint a σ l₂ - orderPoint a σ (pairCut σ) = -lastStep a s₂ := T.outside
  have h3 : orderPoint a σ l₁ - orderPoint a σ (pairCut σ) = if s₁ then a 0 else a 1 := T.inside
  have D := P.triangle T
  have wk := D.ball_weight_k
  have wf := D.ball_weight_f
  have wg := D.ball_weight_g
  rw [h1, h2] at wk wf wg
  have sv (l) (hl) : (P.ball T).slack l = 0 := D.ball_slack_vertex (l := l) hl
  have hw : (P.ball T).weight l₁ = 0 := D.ball_weight_other T.order.order.first_ne.1
    T.order.order.first_ne.2.1 T.order.order.first_ne.2.2
  have hs : 0 < (P.ball T).slack l₁ := by
    refine lt_of_lt_of_eq (P.inside_slack s₁ s₂) ?_
    refine Eq.trans ?_ (D.ball_slack l₁).symm
    rw [h1, h2, h3]
  obtain ⟨n1, n2, n3⟩ := T.order.order.first_ne
  obtain ⟨n4, n5⟩ := T.order.order.second_ne
  have hm := P.side_minor s₂
  have g1 : gramMinor (cutDirection a σ (pairCut σ) (pairGap σ))
      (cutDirection a σ (pairCut σ) l₂) = gramMinor (a 2) (a 3) := by
    rw [cutDirection, cutDirection, h1, h2, hm]
  have g2 : gramMinor (cutDirection a σ (pairCut σ) l₂)
      (cutDirection a σ (pairCut σ) (pairGap σ)) = gramMinor (a 2) (a 3) := by
    rw [gramMinor_comm, g1]
  have g3 : gramMinor (cutDirection a σ (pairGap σ) l₂)
      (cutDirection a σ (pairGap σ) (pairCut σ)) = gramMinor (a 2) (a 3) := by
    have e1 : cutDirection a σ (pairGap σ) l₂ = -lastStep a s₂ - (a 0 + a 1) := by
      rw [cutDirection, ← h1, ← h2]
      abel
    have e2 : cutDirection a σ (pairGap σ) (pairCut σ) = -(a 0 + a 1) := by
      rw [cutDirection, ← h1]
      abel
    rw [e1, e2, ← hm]
    simp only [gramMinor, norm_neg, norm_sub_sq_real, inner_neg_right, inner_sub_left,
      inner_neg_left, real_inner_self_eq_norm_sq, real_inner_comm (a 0 + a 1) (lastStep a s₂)]
    ring
  exact contacts_of_signs T.order.order.cut_ne n4.symm n5.symm n1 n2 n3 T.order.order.cases wk wf wg
    (fun l hl => sv l hl) hw hs P.retained_minor g1 g2 g3 (P.cut_nonneg s₂) (P.gap_nonneg s₂)
    (P.last_nonneg s₂) (P.rightAngled_iff s₂) (P.two_pos s₂)

end TripleSteps

end HearingTetrahedra.LowContactFormula
