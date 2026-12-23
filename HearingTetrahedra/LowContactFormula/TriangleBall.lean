import HearingTetrahedra.LowContactFormula.PairFrame
import HearingTetrahedra.LowContactFormula.DiameterOrder
import HearingTetrahedra.LowContactFormula.PairBlocks

/-!
# The enclosing ball of a triangle that is not obtuse

The center of the circumscribed circle has explicit barycentric coordinates, which are nonnegative
if the triangle is not obtuse.  This gives the ball of an order with three contacts, including the
case of a right angle, where one weight vanishes.
-/

noncomputable section

open Finset Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Gram minor is symmetric. -/
theorem gramMinor_comm (u v : V) : gramMinor u v = gramMinor v u := by
  rw [gramMinor, gramMinor, real_inner_comm, mul_comm]

/-- The center of the circle through zero and two points. -/
def centerOffset (u v : V) : V :=
  (‖v‖ ^ 2 * (‖u‖ ^ 2 - ⟪u, v⟫) / (2 * gramMinor u v)) • u +
    (‖u‖ ^ 2 * (‖v‖ ^ 2 - ⟪u, v⟫) / (2 * gramMinor u v)) • v

/-- The center is at equal distance from the origin and from the first vector. -/
theorem centerOffset_left {u v : V} (h : 0 < gramMinor u v) :
    2 * ⟪centerOffset u v, u⟫ = ‖u‖ ^ 2 := by
  rw [centerOffset, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm u v]
  have h1 : gramMinor u v = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := rfl
  field_simp
  rw [h1]
  ring

/-- The center is at equal distance from the origin and from the second vector. -/
theorem centerOffset_right {u v : V} (h : 0 < gramMinor u v) :
    2 * ⟪centerOffset u v, v⟫ = ‖v‖ ^ 2 := by
  rw [centerOffset, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have h1 : gramMinor u v = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := rfl
  field_simp
  rw [h1]
  ring

/-- The square of the radius of the circle. -/
theorem norm_sq_centerOffset {u v : V} (h : 0 < gramMinor u v) :
    ‖centerOffset u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖u - v‖ ^ 2 / (4 * gramMinor u v) := by
  have h1 := centerOffset_left h
  have h2 := centerOffset_right h
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 2 [centerOffset]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, norm_sub_sq_real,
    show ⟪centerOffset u v, u⟫ = ‖u‖ ^ 2 / 2 by linarith,
    show ⟪centerOffset u v, v⟫ = ‖v‖ ^ 2 / 2 by linarith]
  field_simp
  ring

/-- Reflection of the circle in the midpoint of a side. -/
theorem centerOffset_sub {u v : V} (h : 0 < gramMinor u v) :
    centerOffset u (u - v) = u - centerOffset u v := by
  have h1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real _ _
  have h2 : ⟪u, u - v⟫ = ‖u‖ ^ 2 - ⟪u, v⟫ := by rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have h3 : gramMinor u v = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := rfl
  have h4 : gramMinor u (u - v) = gramMinor u v := by
    rw [h3, gramMinor, h1, h2]
    ring
  rw [centerOffset, centerOffset, h4, h1, h2, smul_sub]
  have h5 : (‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2) * (‖u‖ ^ 2 - (‖u‖ ^ 2 - ⟪u, v⟫)) /
      (2 * gramMinor u v) + ‖u‖ ^ 2 * (‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 - (‖u‖ ^ 2 - ⟪u, v⟫)) /
        (2 * gramMinor u v) = 1 - ‖v‖ ^ 2 * (‖u‖ ^ 2 - ⟪u, v⟫) / (2 * gramMinor u v) := by
    rw [← add_div, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity), h3]
    ring
  have h6 : ‖u‖ ^ 2 * (‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 - (‖u‖ ^ 2 - ⟪u, v⟫)) /
      (2 * gramMinor u v) = ‖u‖ ^ 2 * (‖v‖ ^ 2 - ⟪u, v⟫) / (2 * gramMinor u v) := by
    congr 1
    ring
  rw [add_sub, ← add_smul, h5, h6]
  module

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The weights of three points. -/
def tripleWeight (k f g : K) (x y z : ℝ) (l : K) : ℝ :=
  if l = k then x else if l = f then y else if l = g then z else 0

/-- A sum with the weights of three points has three terms. -/
theorem sum_tripleWeight {W : Type*} [AddCommGroup W] [Module ℝ W] {k f g : K} (hkf : k ≠ f)
    (hkg : k ≠ g) (hfg : f ≠ g) (x y z : ℝ) (p : K → W) :
    ∑ l, tripleWeight k f g x y z l • p l = x • p k + (y • p f + z • p g) := by
  have h (l : K) : tripleWeight k f g x y z l • p l = (if l = k then x • p l else 0) +
      ((if l = f then y • p l else 0) + if l = g then z • p l else 0) := by
    rw [tripleWeight]
    by_cases h1 : l = k
    · subst h1
      simp [hkf, hkg]
    · by_cases h2 : l = f
      · subst h2
        simp [h1, hfg]
      · by_cases h3 : l = g
        · subst h3
          simp [h1, h2]
        · simp [h1, h2, h3]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The data of a triangle that is not obtuse, whose circle encloses all points. -/
structure TriangleData (p : K → V) (k f g : K) : Prop where
  ne_kf : k ≠ f
  ne_kg : k ≠ g
  ne_fg : f ≠ g
  gram_pos : 0 < gramMinor (p f - p k) (p g - p k)
  inner_k : 0 ≤ ⟪p f - p k, p g - p k⟫
  inner_f : 0 ≤ ‖p f - p k‖ ^ 2 - ⟪p f - p k, p g - p k⟫
  inner_g : 0 ≤ ‖p g - p k‖ ^ 2 - ⟪p f - p k, p g - p k⟫
  encloses : ∀ l, 0 ≤ 2 * ⟪centerOffset (p f - p k) (p g - p k), p l - p k⟫ - ‖p l - p k‖ ^ 2

namespace TriangleData

variable {p : K → V} {k f g : K} (T : TriangleData p k f g)

/-- The barycentric coordinates of the center. -/
def weight (p : K → V) (k f g : K) : K → ℝ :=
  let u := p f - p k
  let v := p g - p k
  tripleWeight k f g (‖u - v‖ ^ 2 * ⟪u, v⟫ / (2 * gramMinor u v))
    (‖v‖ ^ 2 * (‖u‖ ^ 2 - ⟪u, v⟫) / (2 * gramMinor u v))
    (‖u‖ ^ 2 * (‖v‖ ^ 2 - ⟪u, v⟫) / (2 * gramMinor u v))

include T in
/-- The weights of the triangle sum to one. -/
private theorem weight_sum : ∑ l, weight p k f g l = 1 := by
  have h1 := sum_tripleWeight T.ne_kf T.ne_kg T.ne_fg
    (‖(p f - p k) - (p g - p k)‖ ^ 2 * ⟪p f - p k, p g - p k⟫ /
      (2 * gramMinor (p f - p k) (p g - p k)))
    (‖p g - p k‖ ^ 2 * (‖p f - p k‖ ^ 2 - ⟪p f - p k, p g - p k⟫) /
      (2 * gramMinor (p f - p k) (p g - p k)))
    (‖p f - p k‖ ^ 2 * (‖p g - p k‖ ^ 2 - ⟪p f - p k, p g - p k⟫) /
      (2 * gramMinor (p f - p k) (p g - p k))) fun _ : K => (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at h1
  refine h1.trans ?_
  have h2 := T.gram_pos
  have h3 : gramMinor (p f - p k) (p g - p k) =
    ‖p f - p k‖ ^ 2 * ‖p g - p k‖ ^ 2 - ⟪p f - p k, p g - p k⟫ ^ 2 := rfl
  rw [← add_div, ← add_div, div_eq_one_iff_eq (by positivity), h3, norm_sub_sq_real]
  ring

include T in
/-- The weighted mean of the three points is the center of the circle. -/
private theorem weight_center :
    ∑ l, weight p k f g l • p l = p k + centerOffset (p f - p k) (p g - p k) := by
  have h1 := weight_sum T
  have h2 : ∑ l, weight p k f g l • p l =
      (∑ l, weight p k f g l) • p k + ∑ l, weight p k f g l • (p l - p k) := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, add_sub_cancel]
  rw [h2, h1, one_smul]
  congr 1
  refine (sum_tripleWeight T.ne_kf T.ne_kg T.ne_fg _ _ _ fun l => p l - p k).trans ?_
  rw [sub_self, smul_zero, zero_add]
  rfl

omit [Fintype K] [DecidableEq K] in
/-- The square of the distance from a displaced point, relative to a vertex. -/
private theorem distance_sq (p : K → V) (k l : K) (q : V) :
    ‖p l - (p k + q)‖ ^ 2 = ‖q‖ ^ 2 - (2 * ⟪q, p l - p k⟫ - ‖p l - p k‖ ^ 2) := by
  rw [← sub_sub, norm_sub_sq_real, real_inner_comm]
  ring

/-- The enclosing ball. -/
def ball : EnclosingBall p where
  weight := weight p k f g
  weight_nonneg l := by
    have h1 := T.gram_pos
    have h2 := T.inner_k
    have h3 := T.inner_f
    have h4 := T.inner_g
    simp only [weight, tripleWeight]
    split_ifs <;> positivity
  weight_sum := weight_sum T
  radius := ‖centerOffset (p f - p k) (p g - p k)‖
  radius_nonneg := norm_nonneg _
  encloses l := by
    rw [weight_center T]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [distance_sq]
    linarith [T.encloses l]
  touches l hl := by
    rw [weight_center T]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [distance_sq, sub_eq_self]
    by_cases h1 : l = k
    · subst h1
      simp
    by_cases h2 : l = f
    · subst h2
      linarith [centerOffset_left T.gram_pos]
    by_cases h3 : l = g
    · subst h3
      linarith [centerOffset_right T.gram_pos]
    · simp only [weight, tripleWeight, if_neg h1, if_neg h2, if_neg h3] at hl
      exact absurd hl (lt_irrefl _)

/-- The slack of a point in the ball of the triangle. -/
theorem ball_slack (l : K) : T.ball.slack l =
    2 * ⟪centerOffset (p f - p k) (p g - p k), p l - p k⟫ - ‖p l - p k‖ ^ 2 := by
  have h1 : T.ball.center = p k + centerOffset (p f - p k) (p g - p k) := weight_center T
  rw [EnclosingBall.slack, h1, distance_sq]
  change ‖centerOffset (p f - p k) (p g - p k)‖ ^ 2 - _ = _
  ring

/-- The three points of the triangle lie on the boundary of the ball. -/
theorem ball_slack_vertex {l : K} (hl : l = k ∨ l = f ∨ l = g) : T.ball.slack l = 0 := by
  rw [ball_slack]
  rcases hl with rfl | rfl | rfl
  · simp
  · linarith [centerOffset_left T.gram_pos]
  · linarith [centerOffset_right T.gram_pos]

/-- All other points have weight zero. -/
theorem ball_weight_other {l : K} (h1 : l ≠ k) (h2 : l ≠ f) (h3 : l ≠ g) :
    T.ball.weight l = 0 := by
  change tripleWeight k f g _ _ _ l = 0
  rw [tripleWeight, if_neg h1, if_neg h2, if_neg h3]

omit [Fintype K] [DecidableEq K] in
include T in
/-- The three sides of the triangle are positive. -/
private theorem side_pos : 0 < ‖p f - p k‖ ^ 2 ∧ 0 < ‖p g - p k‖ ^ 2 ∧
    0 < ‖(p f - p k) - (p g - p k)‖ ^ 2 := by
  have h := T.gram_pos
  have h3 : gramMinor (p f - p k) (p g - p k) =
    ‖p f - p k‖ ^ 2 * ‖p g - p k‖ ^ 2 - ⟪p f - p k, p g - p k⟫ ^ 2 := rfl
  have h4 := sq_nonneg ⟪p f - p k, p g - p k⟫
  refine ⟨?_, ?_, ?_⟩
  · refine (sq_nonneg _).lt_of_ne fun h0 => ?_
    rw [h3, ← h0, zero_mul] at h
    linarith
  · refine (sq_nonneg _).lt_of_ne fun h0 => ?_
    rw [h3, ← h0, mul_zero] at h
    linarith
  · refine (sq_nonneg _).lt_of_ne fun h0 => ?_
    have h5 : p f - p k = p g - p k := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero
      |>.mp h0.symm))
    rw [h3, h5, real_inner_self_eq_norm_sq] at h
    linarith

/-- The first vertex has positive weight if and only if its angle is acute. -/
theorem ball_weight_k : 0 < T.ball.weight k ↔ 0 < ⟪p f - p k, p g - p k⟫ := by
  obtain ⟨h1, h2, h3⟩ := T.side_pos
  have h := T.gram_pos
  change 0 < tripleWeight k f g _ _ _ k ↔ _
  rw [tripleWeight, if_pos rfl]
  constructor
  · intro h4
    refine T.inner_k.lt_of_ne fun h0 => ?_
    rw [← h0, mul_zero, zero_div] at h4
    exact lt_irrefl _ h4
  · intro h4
    positivity

/-- The second vertex has positive weight if and only if its angle is acute. -/
theorem ball_weight_f :
    0 < T.ball.weight f ↔ 0 < ‖p f - p k‖ ^ 2 - ⟪p f - p k, p g - p k⟫ := by
  obtain ⟨h1, h2, h3⟩ := T.side_pos
  have h := T.gram_pos
  change 0 < tripleWeight k f g _ _ _ f ↔ _
  rw [tripleWeight, if_neg T.ne_kf.symm, if_pos rfl]
  constructor
  · intro h4
    refine T.inner_f.lt_of_ne fun h0 => ?_
    rw [← h0, mul_zero, zero_div] at h4
    exact lt_irrefl _ h4
  · intro h4
    positivity

/-- The third vertex has positive weight if and only if its angle is acute. -/
theorem ball_weight_g :
    0 < T.ball.weight g ↔ 0 < ‖p g - p k‖ ^ 2 - ⟪p f - p k, p g - p k⟫ := by
  obtain ⟨h1, h2, h3⟩ := T.side_pos
  have h := T.gram_pos
  change 0 < tripleWeight k f g _ _ _ g ↔ _
  rw [tripleWeight, if_neg T.ne_kg.symm, if_neg T.ne_fg.symm, if_pos rfl]
  constructor
  · intro h4
    refine T.inner_g.lt_of_ne fun h0 => ?_
    rw [← h0, mul_zero, zero_div] at h4
    exact lt_irrefl _ h4
  · intro h4
    positivity

/-- The vector from a point to the center. -/
theorem center_sub (l : K) :
    T.ball.center - p l = centerOffset (p f - p k) (p g - p k) - (p l - p k) := by
  rw [show T.ball.center = p k + centerOffset (p f - p k) (p g - p k) from weight_center T]
  abel

end TriangleData

/-- **An orthonormal frame adapted to a plane.** -/
theorem exists_plane_frame [FiniteDimensional ℝ V] (hV : finrank ℝ V = 3) {D D' e₀ : V}
    (h : 0 < gramMinor D D') (he₀ : ‖e₀‖ = 1) (h₁ : ⟪e₀, D⟫ = 0) (h₂ : ⟪e₀, D'⟫ = 0) :
    ∃ e₁ : V, Orthonormal ℝ ![e₁, e₀] ∧ ⟪e₁, D⟫ = 0 ∧ 0 < ⟪D', e₁⟫ ∧
      ‖D‖ * ⟪D', e₁⟫ = √(gramMinor D D') ∧
        ∀ v : V, ‖v‖ ^ 2 = ⟪(‖D‖)⁻¹ • D, v⟫ ^ 2 + (⟪e₁, v⟫ ^ 2 + ⟪e₀, v⟫ ^ 2) := by
  have h3 : gramMinor D D' = ‖D‖ ^ 2 * ‖D'‖ ^ 2 - ⟪D, D'⟫ ^ 2 := rfl
  have hD : D ≠ 0 := by
    rintro rfl
    rw [h3, norm_zero, inner_zero_left] at h
    norm_num at h
  have hD0 : 0 < ‖D‖ := norm_pos_iff.mpr hD
  let y : V := ‖D‖ ^ 2 • D' - ⟪D, D'⟫ • D
  have hDy : ⟪D, y⟫ = 0 := by
    simp only [y]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hD'y : ⟪D', y⟫ = gramMinor D D' := by
    simp only [y]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm D D', h3]
    ring
  have hy : y ≠ 0 := fun h0 => by
    rw [h0, inner_zero_right] at hD'y
    exact h.ne hD'y
  have hyn : ‖y‖ = ‖D‖ * √(gramMinor D D') := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt h.le, ← real_inner_self_eq_norm_sq]
    have h4 : ⟪y, y⟫ = ‖D‖ ^ 2 * ⟪D', y⟫ - ⟪D, D'⟫ * ⟪D, y⟫ := by
      nth_rewrite 1 [show y = ‖D‖ ^ 2 • D' - ⟪D, D'⟫ • D from rfl]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    rw [h4, hDy, hD'y, mul_zero, sub_zero]
  have hs := Real.sqrt_pos.mpr h
  obtain ⟨b, hb0, hb1⟩ := exists_adapted_basis hV hD hy hDy
  have c0 : ⟪b 0, e₀⟫ = 0 := by
    rw [hb0, real_inner_smul_left, real_inner_comm, h₁, mul_zero]
  have c1 : ⟪b 1, e₀⟫ = 0 := by
    have : ⟪y, e₀⟫ = 0 := by
      simp only [y]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm e₀ D', h₂,
        real_inner_comm e₀ D, h₁, mul_zero, mul_zero, sub_zero]
    rw [hb1, real_inner_smul_left, this, mul_zero]
  have c2 : ⟪b 2, e₀⟫ ^ 2 = 1 := by
    have h4 := norm_sq_basis b e₀
    rw [he₀, c0, c1] at h4
    linarith
  refine ⟨b 1, ?_, ?_, ?_, ?_, fun v => ?_⟩
  · rw [orthonormal_iff_ite]
    have b11 : ⟪b 1, b 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1]; norm_num
    have b00 : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀]; norm_num
    intro i j
    fin_cases i <;> fin_cases j
    · exact b11
    · exact c1
    · exact (real_inner_comm _ _).trans c1
    · exact b00
  · rw [hb1, real_inner_smul_left, real_inner_comm, hDy, mul_zero]
  · rw [hb1, real_inner_smul_right, hD'y]
    have := norm_pos_iff.mpr hy
    positivity
  · rw [hb1, real_inner_smul_right, hD'y, hyn]
    have h5 := Real.mul_self_sqrt h.le
    field_simp
    nlinarith
  · have h4 := norm_sq_basis b v
    have h5 := inner_basis b e₀ v
    have c0' : ⟪b 0, e₀⟫ = 0 := c0
    rw [c0', c1, zero_mul, zero_mul] at h5
    have h6 : ⟪e₀, v⟫ ^ 2 = ⟪b 2, v⟫ ^ 2 := by
      have h7 : ⟪e₀, v⟫ = ⟪b 2, e₀⟫ * ⟪b 2, v⟫ := by linarith
      rw [h7, mul_pow, c2, one_mul]
    rw [h4, h6, ← hb0]

end HearingTetrahedra.LowContactFormula
