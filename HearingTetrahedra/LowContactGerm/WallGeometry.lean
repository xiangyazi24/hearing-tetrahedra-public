import HearingTetrahedra.LowContactGerm.Formulas
import HearingTetrahedra.LowContactGerm.TemplateUnique

/-!
# Strict inequalities of the wall profiles

The opening of a pair with a positive dot, its bisector constant, and the
position of the real pole relative to the offset. For a singleton the last
inequality holds at a nearest wall and expresses that the two other
intermediate points stay strictly inside the ball.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open TetraGram CumulativeOrders ContactTypes LowContact InnerProductGeometry HeatPairs
open scoped RealInnerProductSpace Real

/-- The reciprocal opening of a nonparallel pair with a positive dot. -/
theorem opening_mem {a b : Point} (h : 0 < ⟪a, b⟫) (h0 : 0 < angle a b) :
    1 < reciprocalOpening a b ∧ reciprocalOpening a b < 2 := by
  have hπ := Real.pi_pos
  have ha := angle_lt_of_inner_pos h
  have hd : 0 < π - angle a b := by linarith
  unfold reciprocalOpening
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> linarith

/-- The real pole of a pair is the distance of its walls. -/
theorem wedgePole_reciprocalOpening {a b : Point}
    (hm : 0 < minor a b) : wedgePole (reciprocalOpening a b) = pairWall a b := by
  have hπ := Real.pi_pos
  unfold wedgePole reciprocalOpening pairWall
  rw [div_div_cancel₀ hπ.ne', show π - angle a b - π / 2 = π / 2 - angle a b by ring,
    Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
  have hs := sin_angle_mul_norm_mul_norm a b
  have hc := cos_angle_mul_norm_mul_norm a b
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← pow_two] at hs
  change _ = √(minor a b) at hs
  have hr := Real.sqrt_pos.mpr hm
  rw [← hs, ← hc]
  rw [← hs] at hr
  have hn : ‖a‖ * ‖b‖ ≠ 0 := right_ne_zero_of_mul hr.ne'
  rw [mul_div_mul_right _ _ hn]

/-- The bisector constant is positive. -/
theorem bisectorConstant_pos {a b : Point} (h : 0 < ⟪a, b⟫) (h0 : 0 < angle a b) :
    0 < bisectorConstant a b := by
  have hπ := Real.pi_pos
  have hb : b ≠ 0 := fun h' => by simp [h'] at h
  have ha : a ≠ 0 := fun h' => by simp [h'] at h
  have hlt := angle_lt_of_inner_pos h
  obtain ⟨h1, h2⟩ := opening_mem h h0
  have hsin : 0 < Real.sin (angle a b) := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsum : angle a b = angle a (a + b) + angle b (a + b) :=
    angle_eq_angle_add_add_angle_add a hb
  have l1 := sine_law (a := a) hb
  have l2 := sine_law (a := b) ha
  rw [add_comm b a, angle_comm b a] at l2
  have p1 : 0 < angle b (a + b) := by
    refine lt_of_le_of_ne (angle_nonneg _ _) fun e => ?_
    rw [← e, Real.sin_zero, mul_zero] at l1
    exact (mul_pos (norm_pos_iff.mpr ha) hsin).ne l1
  have p2 : 0 < angle a (a + b) := by
    refine lt_of_le_of_ne (angle_nonneg _ _) fun e => ?_
    rw [← e, Real.sin_zero, mul_zero] at l2
    exact (mul_pos (norm_pos_iff.mpr hb) hsin).ne l2
  have hθ0 : 0 < π - angle a b := by linarith
  have hνθ : reciprocalOpening a b * (π - angle a b) = π := div_mul_cancel₀ _ hθ0.ne'
  unfold bisectorConstant
  generalize reciprocalOpening a b = ν at *
  generalize angle a (a + b) = β at *
  have hneg := sine_neg h1 h2
  refine div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) hneg) ?_
  have hx : |ν * (π - 2 * β) - π| < π * ν - π := by
    have := mul_pos (by linarith : 0 < ν) p2
    have := mul_pos (by linarith : 0 < ν) p1
    rw [abs_lt]
    constructor <;> nlinarith
  have hcos := Real.strictAntiOn_cos ⟨abs_nonneg _, by nlinarith [hx]⟩
    ⟨by nlinarith, by nlinarith⟩ hx
  rw [Real.cos_abs, Real.cos_sub_pi, Real.cos_sub_pi] at hcos
  linarith

/-- The three faces next to a singleton have a positive Gram determinant with it. -/
private theorem gram_pos {v : Face → Point} (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face) :
    (‖steps v (σ 0)‖ ^ 2 * ⟪steps v (σ 1), steps v (σ 2)⟫ -
        ⟪steps v (σ 0), steps v (σ 1)⟫ * ⟪steps v (σ 0), steps v (σ 2)⟫) ^ 2 <
      minor (steps v (σ 0)) (steps v (σ 1)) * minor (steps v (σ 0)) (steps v (σ 2)) := by
  have h := skewCosSq_lt_one hv σ
  have g1 := minor_steps_pos hv (σ.injective.ne (by decide : (0 : Face) ≠ 1))
  have g2 := minor_steps_pos hv (σ.injective.ne (by decide : (2 : Face) ≠ 3))
  have hs := norm_pos_iff.mpr (steps_ne_zero hv (σ 0))
  have hbal := relabel_balance v σ
  unfold skewCosSq at h
  unfold minor at g1 g2 ⊢
  rw [div_lt_one (mul_pos g1 g2)] at h
  generalize steps v (σ 0) = u at *
  generalize steps v (σ 1) = a at *
  generalize steps v (σ 2) = b at *
  have hc : steps v (σ 3) = -(u + a + b) := eq_neg_of_add_eq_zero_right hbal
  have hn := sq_nonneg ‖u + a‖
  rw [hc] at h
  simp only [← real_inner_self_eq_norm_sq, inner_neg_left, inner_neg_right, inner_add_left,
    inner_add_right, real_inner_comm u a, real_inner_comm u b, real_inner_comm a b]
    at h hn hs ⊢
  have hs' : 0 < ⟪u, u⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos hs 2
  generalize ⟪u, u⟫ = S at *
  generalize ⟪a, a⟫ = p at *
  generalize ⟪b, b⟫ = q at *
  generalize ⟪u, a⟫ = X at *
  generalize ⟪u, b⟫ = Y at *
  generalize ⟪a, b⟫ = r at *
  have hdet : 0 < S * p * q + 2 * X * Y * r - S * r ^ 2 - p * Y ^ 2 - q * X ^ 2 := by
    refine pos_of_mul_pos_left (b := S + X + (X + p)) ?_ hn
    linarith
  have := mul_pos hs' hdet
  linarith

/-- The strict test of one further face at a point of tangency of a nearest wall. -/
private theorem tangency_test {S p q X Y r : ℝ} (ha : 0 < S * p - X ^ 2) (hb : 0 < S * q - Y ^ 2)
    (hdet : (S * r - X * Y) ^ 2 < (S * p - X ^ 2) * (S * q - Y ^ 2)) (hm : p + X < 0)
    (hn : -(p + X) / √(S * p - X ^ 2) ≤ -(q + Y) / √(S * q - Y ^ 2)) :
    (p + X) * (S * r - X * Y) < -(q + Y) * (S * p - X ^ 2) := by
  have sa := Real.sqrt_pos.mpr ha
  have sb := Real.sqrt_pos.mpr hb
  have qa := Real.sq_sqrt ha.le
  have qb := Real.sq_sqrt hb.le
  generalize √(S * p - X ^ 2) = s at *
  generalize √(S * q - Y ^ 2) = t at *
  rw [div_le_div_iff₀ sa sb] at hn
  rw [← qa, ← qb, ← mul_pow] at hdet
  have habs := abs_lt_of_sq_lt_sq hdet (mul_pos sa sb).le
  have h1 := (abs_lt.mp habs).1
  rw [← qa]
  have h2 : (p + X) * (S * r - X * Y) < -(p + X) * (s * t) := by nlinarith
  have h3 : -(p + X) * (s * t) ≤ -(q + Y) * s ^ 2 := by nlinarith
  linarith

/-- The template of a wall key. -/
def keyTemplate (K : WallKey) : Template := ⟨√K.offsetSq, √K.slopeSq, K.nu⟩

/-- At a nearest wall of a singleton the opposite pair has a positive dot, and the wall profile
satisfies the strict inequalities. -/
theorem singleton_admissible {v : Face → Point} (hv : AffineIndependent ℝ v)
    {τ : Equiv.Perm Face} (h : SingletonChart.Nearest v τ) :
    0 < ⟪steps v (τ 2), steps v (τ 3)⟫ ∧ (keyTemplate (singletonWallKey v τ)).Admissible := by
  obtain ⟨hs, hn⟩ := h
  have ne (i j : Face) (hij : i ≠ j) : τ i ≠ τ j := τ.injective.ne hij
  have m1 := minor_steps_pos hv (ne 0 1 (by decide))
  have m2 := minor_steps_pos hv (ne 0 2 (by decide))
  have m3 := minor_steps_pos hv (ne 0 3 (by decide))
  have m23 := minor_steps_pos hv (ne 2 3 (by decide))
  have g2 := gram_pos hv τ
  have g3 : (‖steps v (τ 0)‖ ^ 2 * ⟪steps v (τ 1), steps v (τ 3)⟫ -
      ⟪steps v (τ 0), steps v (τ 1)⟫ * ⟪steps v (τ 0), steps v (τ 3)⟫) ^ 2 <
      minor (steps v (τ 0)) (steps v (τ 1)) * minor (steps v (τ 0)) (steps v (τ 3)) :=
    gram_pos hv ((Equiv.swap 2 3).trans τ)
  have e1 : excess (steps v (τ 0)) (steps v (τ 1)) < 0 := hs 0
  have n2 : singletonWall (steps v (τ 0)) (steps v (τ 1)) ≤
      singletonWall (steps v (τ 0)) (steps v (τ 2)) := hn 1
  have n3 : singletonWall (steps v (τ 0)) (steps v (τ 1)) ≤
      singletonWall (steps v (τ 0)) (steps v (τ 3)) := hn 2
  have t2 := tangency_test m1 m2 g2 e1 n2
  have t3 := tangency_test m1 m3 g3 e1 n3
  have hbal := relabel_balance v τ
  have hc : steps v (τ 3) = -(steps v (τ 0) + steps v (τ 1) + steps v (τ 2)) :=
    eq_neg_of_add_eq_zero_right hbal
  -- The two tests bound the product `x N` of the axial dot and the skew numerator.
  obtain ⟨N, hN⟩ : ∃ N, N = ⟪steps v (τ 0), steps v (τ 2)⟫ * ⟪steps v (τ 1), steps v (τ 3)⟫ -
    ⟪steps v (τ 0), steps v (τ 3)⟫ * ⟪steps v (τ 1), steps v (τ 2)⟫ := ⟨_, rfl⟩
  have hbound : |⟪steps v (τ 0), steps v (τ 1)⟫ * N| <
      ⟪steps v (τ 2), steps v (τ 3)⟫ * minor (steps v (τ 0)) (steps v (τ 1)) := by
    rw [hN, abs_lt]
    rw [hc] at t3 ⊢
    unfold minor
    simp only [← real_inner_self_eq_norm_sq, inner_neg_left, inner_neg_right, inner_add_left,
      inner_add_right, real_inner_comm (steps v (τ 0)) (steps v (τ 1)),
      real_inner_comm (steps v (τ 0)) (steps v (τ 2)),
      real_inner_comm (steps v (τ 1)) (steps v (τ 2))] at t2 t3 ⊢
    constructor <;> linarith
  have hdot : 0 < ⟪steps v (τ 2), steps v (τ 3)⟫ :=
    pos_of_mul_pos_left ((abs_nonneg _).trans_lt hbound) m1.le
  have ang := (steps_angle_mem hv (ne 2 3 (by decide))).1
  obtain ⟨o1, o2⟩ := opening_mem hdot ang
  have hskew := skewCosSq_lt_one hv τ
  refine ⟨hdot, o1, o2, Real.sqrt_nonneg _, Real.sqrt_pos.mpr ?_, ?_⟩
  · exact div_pos (mul_pos (by linarith) (by positivity)) (by positivity)
  · change √_ < wedgePole (reciprocalOpening (steps v (τ 2)) (steps v (τ 3)))
    rw [wedgePole_reciprocalOpening m23]
    have r1 := Real.sqrt_pos.mpr m1
    have r23 := Real.sqrt_pos.mpr m23
    have q1 := Real.sq_sqrt m1.le
    have q23 := Real.sq_sqrt m23.le
    unfold pairWall
    rw [Real.sqrt_lt' (div_pos hdot r23)]
    change axialSlope (steps v (τ 0)) (steps v (τ 1)) ^ 2 * (_ ^ 2 /
      (minor (steps v (τ 0)) (steps v (τ 1)) * minor (steps v (τ 2)) (steps v (τ 3)))) < _
    rw [← hN]
    unfold axialSlope
    have hsq := sq_lt_sq' (by linarith [abs_nonneg (⟪steps v (τ 0), steps v (τ 1)⟫ * N)]) hbound
    rw [sq_abs] at hsq
    rw [div_pow, div_pow, neg_sq, q1, q23, div_mul_div_comm,
      div_lt_div_iff₀ (mul_pos m1 (mul_pos m1 m23)) m23]
    generalize minor (steps v (τ 0)) (steps v (τ 1)) = A at *
    generalize minor (steps v (τ 2)) (steps v (τ 3)) = B at *
    nlinarith [mul_pos m23 (sub_pos.mpr hsq)]

end HearingTetrahedra.LowContactGerm
