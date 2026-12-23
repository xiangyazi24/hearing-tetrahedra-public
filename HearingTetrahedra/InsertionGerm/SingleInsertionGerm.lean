import HearingTetrahedra.InsertionGerm.OrientationLimit
import HearingTetrahedra.InsertionGerm.SingleGapExists
import HearingTetrahedra.InsertionGerm.SingleInsertionBalls

/-!
# The germ of a single insertion

The four adjacent orders of a single insertion form two pairs of exchanged orders.  Each pair
contributes the wedge kernel at the same affine function of the drift.  The germ of the bridge
moments is therefore the even insertion profile.  The value of the two-sided record integral of a
pair and the rates of the sums over the relative places are explicit hypotheses.
-/

noncomputable section

open Filter Finset InnerProductGeometry MeasureTheory
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw TetraGram CumulativeOrders ContactTypes HeatPairs
open HearingTetrahedra.GermFormula.InsertionRay (edgeChord edgeChord_norm_pos)

variable {v : Fin 4 → Point} {π : Equiv.Perm (Fin 4)}

/-- The cumulative points of an order of four labels with prescribed positions. -/
theorem orderPoint_four (a : Fin 4 → Point) (τ : Equiv.Perm (Fin 3)) (l : ℕ) (t : Fin 4 → Bool)
    (ht : ∀ i, rank τ i ≤ l ↔ t i = true) :
    orderPoint a τ l = ∑ i, if t i then a i else 0 := by
  rw [orderPoint_eq_sum_rank]
  exact sum_congr rfl fun i _ => by simp only [ht i]

/-- **The Gaussian mass of the full gaps of an adjacent order.** -/
theorem planeMass_adjacent (hv : AffineIndependent ℝ v) (c b : Bool)
    {k : Fin (3 + 1)} {d : ℕ}
    (F : NormalFrame (labelledStep v π) (orientedOrder (adjacentRow c, b)) k (exceptionalGap b) d)
    (hk : k ≠ exceptionalGap b) : planeMass F.dir =
      Real.pi / √(gram (labelledStep v π 0) (labelledStep v π 1)) := by
  have ha := sum_labelledStep hv π
  rw [Fin.sum_univ_four] at ha
  have hpos := gram_retained_pos hv π
  generalize labelledStep v π = a at F ha hpos ⊢
  have h3 (τ : Equiv.Perm (Fin 3)) : orderPoint a τ (3 : Fin (3 + 1)) = 0 := by
    rw [orderPoint_eq_sum_rank, ← ha, Fin.sum_univ_four]
    simp only [show ∀ i, rank τ i ≤ ((3 : Fin (3 + 1)) : ℕ) from rank_le τ, if_true]
  have h0 : orderPoint a (orientedOrder (adjacentRow c, b)) (0 : Fin (3 + 1)) = a 0 := by
    simp [orderPoint]
  cases b
  · have h1 : orderPoint a (orientedOrder (adjacentRow c, false)) (1 : Fin (3 + 1)) =
        a 0 + a 1 := by
      rw [orderPoint_four a _ _ ![true, true, false, false] (by clear h0 F; revert c; decide),
        Fin.sum_univ_four]
      simp
    refine planeMass_frame F hk (i := 0) (j := 1) (r := 3) (by decide) hpos ?_
    rw [h0, h1, h3, sub_zero, sub_zero, gram, gram, norm_add_sq_real, inner_add_right,
      real_inner_self_eq_norm_sq]
    ring
  · have h1 : orderPoint a (orientedOrder (adjacentRow c, true)) (2 : Fin (3 + 1)) = -a 1 := by
      rw [orderPoint_four a _ _ ![true, false, true, true] (by clear h0 F; revert c; decide),
        Fin.sum_univ_four]
      refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ ha)
      simp only [Matrix.cons_val, if_true, Bool.false_eq_true, if_false, add_zero]
      abel
    refine planeMass_frame F hk (i := 0) (j := 2) (r := 3) (by decide) hpos ?_
    rw [h0, h1, h3, sub_zero, sub_zero, gram, gram, norm_neg, inner_neg_right, neg_sq]

/-- The exceptional gap of a single gap is the gap of weight zero. -/
theorem SingleGap.gap_eq {n : ℕ} {a : Fin (n + 1) → Point} {σ : Equiv.Perm (Fin n)}
    {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} (S : SingleGap B)
    {l₀ : Fin (n + 1)} (h : ∀ l ≠ l₀, 0 < B.weight l) : S.gap₀ = l₀ := by
  by_contra h1
  exact (h _ h1).ne' S.weight_gap

/-- **The limit for the adjacent orders of a single insertion.** -/
theorem exists_adjacent_limit (hv : AffineIndependent ℝ v) (hg : InsertionGeometry v π)
    (hsingle : ∀ i, SingleRate (labelledStep v π i))
    (hrate : ∀ x y : Point, 0 < gram x y → PairSumRate x y)
    (hvalue : ∀ x y : Point, 0 < gram x y → PairMomentValue x y) (c b : Bool)
    {B : EnclosingBall fun k : Fin (3 + 1) =>
      orderPoint (labelledStep v π) (orientedOrder (adjacentRow c, b)) k} (S : SingleGap B)
    {B' : EnclosingBall fun k : Fin (3 + 1) =>
      orderPoint (labelledStep v π) (orientedOrder (adjacentRow !c, b)) k} (S' : SingleGap B')
    (hS : S.gap₀ = exceptionalGap b) (hS' : S'.gap₀ = exceptionalGap b)
    (hr : B'.radius = B.radius) (hslack : B.slack (exceptionalGap b) = 0)
    (hslack' : B'.slack (exceptionalGap b) ≠ 0) :
    ∃ C κ ε : ℝ, 0 ≤ C ∧ 0 < κ ∧ 0 < ε ∧ ∀ (m : ℕ) (l : ℝ), 0 < l → l ≤ ε →
      l ^ 2 * |S.drift m l + S'.drift m (-l) - orientationLimit v π l| ≤
        C * Real.exp (-(κ * (m : ℝ) ^ 2)) := by
  obtain ⟨p, q, hpq, h⟩ : ∃ p q : Fin 4, ((p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)) ∧
      IsExchange (orientedOrder (adjacentRow c, b)) (orientedOrder (adjacentRow !c, b))
        (exceptionalGap b) p q := by
    cases c
    · exact ⟨_, _, by cases b <;> simp, (isExchange_adjacent b).symm⟩
    · exact ⟨_, _, by cases b <;> simp, isExchange_adjacent b⟩
  have hm : planeMass S.frame.dir =
      Real.pi / √(gram (labelledStep v π 0) (labelledStep v π 1)) := by
    obtain ⟨cut, g₀, d, F, hc, hw₀, hw⟩ := S
    dsimp only at hS ⊢
    subst hS
    exact planeMass_adjacent hv c b F hc
  have hm' : planeMass S'.frame.dir =
      Real.pi / √(gram (labelledStep v π 0) (labelledStep v π 1)) := by
    obtain ⟨cut, g₀, d, F, hc, hw₀, hw⟩ := S'
    dsimp only at hS' ⊢
    subst hS'
    exact planeMass_adjacent hv (!c) b F hc
  exact exists_orientation_limit (ρ := 1) hv hg (sum_labelledStep hv π)
    (linearIndependent_labelledStep hv π) (fun _ => rfl) hsingle hrate hvalue S S' hpq h hS hS'
      hm hm' hr hslack hslack'

/-- **The germ of a single insertion**, from the value of the two-sided record integral of a pair
and the rates of the sums over the relative places. -/
theorem singleInsertionGermFormula_of_pair (hsingle : ∀ x : Point, x ≠ 0 → SingleRate x)
    (hrate : ∀ x y : Point, 0 < gram x y → PairSumRate x y)
    (hvalue : ∀ x y : Point, 0 < gram x y → PairMomentValue x y) :
    SingleInsertionGermFormula := by
  classical
  intro v c hv hT hc
  obtain ⟨π, hπ⟩ := singleInsertionLabelling_of_triangle hT
  refine ⟨π, hπ, ?_⟩
  have hg := insertionGeometry_of_singleInsertion hv hπ
  have hR := hg.radius_pos hv
  obtain ⟨B, hB', hB, c₀, hc₀⟩ := exists_adjacent_balls hv hπ
  let e : Bool × Bool ≃ adjacentOrders := Equiv.ofBijective _ adjacentOrder_bijective
  have hS (τ : adjacentOrders) : Nonempty (SingleGap (B τ)) := by
    obtain ⟨p, rfl⟩ := e.surjective τ
    exact nonempty_singleGap (sum_labelledStep hv π) (linearIndependent_labelledStep hv π)
      (by simp) _ (hB p.1 p.2).2.1 (hB p.1 p.2).2.2
  let S : ∀ τ : adjacentOrders, SingleGap (B τ) := fun τ => Classical.choice (hS τ)
  have hgap (p : Bool × Bool) : (S (e p)).gap₀ = exceptionalGap p.2 :=
    (S (e p)).gap_eq (hB p.1 p.2).2.2
  let ε : adjacentOrders → ℝ := fun τ => if (B τ).slack (S τ).gap₀ = 0 then 1 else -1
  have hε (τ : adjacentOrders) : NormalFrame.IsSide (B τ) (S τ).gap₀ (ε τ) := by
    by_cases h : (B τ).slack (S τ).gap₀ = 0
    · exact Or.inl (if_pos h)
    · exact Or.inr ⟨if_neg h, h⟩
  have hε₁ (b) : ε (e (c₀, b)) = 1 := by
    refine if_pos ?_
    rw [hgap]
    exact (hc₀ b).1
  have hε₂ (b) : ε (e (!c₀, b)) = -1 := by
    refine if_neg ?_
    rw [hgap]
    exact (hc₀ b).2
  have hsum (m : ℕ) (l : ℝ) : ∑ τ, 1 * (S τ).drift m (ε τ * l) =
      ∑ b, ((S (e (c₀, b))).drift m l + (S (e (!c₀, b))).drift m (-l)) := by
    simp only [one_mul]
    rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have h1 : ∑ c', (S (e (c', b))).drift m (ε (e (c', b)) * l) =
        (S (e (c₀, b))).drift m (ε (e (c₀, b)) * l) +
          (S (e (!c₀, b))).drift m (ε (e (!c₀, b)) * l) := by
      rw [Fintype.sum_bool]
      cases c₀
      · exact add_comm _ _
      · rfl
    rw [h1, hε₁, hε₂, one_mul, neg_one_mul]
  choose C κ δ hC hκ hδ h1 using fun b => exists_adjacent_limit hv hg
    (fun i => hsingle _ (labelledStep_ne_zero hv π i)) hrate hvalue c₀ b (S (e (c₀, b)))
    (S (e (!c₀, b))) (hgap (c₀, b)) (hgap (!c₀, b)) ((hB _ b).1.trans (hB _ b).1.symm) (hc₀ b).1
    (hc₀ b).2
  obtain ⟨E, h, hE, hE', hh, hF, δ₀, hδ₀, h2⟩ :=
    exists_profile_split (hg.values hv one_pos).centered hR
  have hmax (τ : Equiv.Perm (Fin 3)) (hτ : τ ∈ adjacentOrders) :
      (B τ).radius = Rigidity.cumulativeRadius v := by
    obtain ⟨p, hp⟩ := e.surjective ⟨τ, hτ⟩
    have h3 : orientedOrder (adjacentRow p.1, p.2) = τ := congrArg Subtype.val hp
    rw [← h3]
    exact (hB p.1 p.2).1
  have hweight (τ : adjacentOrders) : ∀ l ≠ (S τ).gap₀, 0 < (B τ).weight l := by
    obtain ⟨p, rfl⟩ := e.surjective τ
    rw [hgap]
    exact (hB p.1 p.2).2.2
  refine integerPowerGerm_of_driftLimit hv hc π B hR (fun τ => ?_) S (fun _ => 1) hε
    (exists_oddApprox_orders (sum_labelledStep hv π) (linearIndependent_labelledStep hv π)
      (by simp) B adjacentOrders hmax hB' S hweight) hE hE' hh hF ?_
  · by_cases hτ : τ ∈ adjacentOrders
    · exact (hmax τ hτ).le
    · exact (hB' τ hτ).le
  · refine ⟨2, ∑ b, C b, min (κ true) (κ false), min (min 1 δ₀) (min (δ true) (δ false)),
      lt_min (hκ _) (hκ _), lt_min (lt_min one_pos hδ₀) (lt_min (hδ _) (hδ _)),
      Eventually.of_forall fun m l hl hle => ?_⟩
    have hl1 : l ≤ 1 := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hl0 : l ≤ δ₀ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hlb (b : Bool) : l ≤ δ b := by
      refine hle.trans ((min_le_right _ _).trans ?_)
      cases b
      · exact min_le_right _ _
      · exact min_le_left _ _
    have hκb (b : Bool) : min (κ true) (κ false) ≤ κ b := by
      cases b
      · exact min_le_right _ _
      · exact min_le_left _ _
    have h3 : E l + l * h (l / Rigidity.cumulativeRadius v) =
        ∑ _b : Bool, l * orientationLimit v π l := by
      rw [← h2 l hl hl0, ← scale_labelledStep hv hg, Fintype.sum_bool, orientationLimit]
      ring
    change l ^ 2 * |l * ∑ τ, 1 * (S τ).drift m (ε τ * l) -
      (E l + l * h (l / Rigidity.cumulativeRadius v))| ≤ _
    rw [h3, hsum, mul_sum, ← sum_sub_distrib, sum_mul]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (sq_nonneg l)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [← mul_sub, abs_mul, abs_of_pos hl, mul_left_comm]
    refine (mul_le_of_le_one_left (by positivity) hl1).trans ((h1 b m l hl (hlb b)).trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hC b)
    have h4 := mul_le_mul_of_nonneg_right (hκb b) (sq_nonneg (m : ℝ))
    linarith

end HearingTetrahedra.InsertionGerm
