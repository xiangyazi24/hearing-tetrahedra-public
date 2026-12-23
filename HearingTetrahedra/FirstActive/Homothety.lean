import HearingTetrahedra.FirstActive.AcuteSplit
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Module

/-!
# Corner homothety at a minimizing triangle

A minimizing triangle that is not collinear does not have two active corners.  If two distinct
corners are incident to a common face `j`, moving one corner at a time toward the opposite
vertex `v j` is admissible for the cycle problem: the displacement preserves every face
incidence other than possibly `j`, and the repeated face stays covered at the other corner.  At
a minimum the right derivative in each of the three directions is nonnegative.  Their sum is
minus the perimeter, because the simultaneous motion is the homothety with ratio `1 - ε` about
`v j`.  This contradicts the positivity of the perimeter of a nondegenerate triangle.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram
open scoped RealInnerProductSpace

/-- The three corners of a triple, indexed by `Fin 3`. -/
def corner (t : Triple) : Fin 3 → Point :=
  ![t.1, t.2.1, t.2.2]

/-- Replace one corner of a triple by a given point. -/
def setCorner (t : Triple) (i : Fin 3) (p : Point) : Triple :=
  (if i = 0 then p else t.1, if i = 1 then p else t.2.1,
    if i = 2 then p else t.2.2)

/-- Updating corner `i` changes only that coordinate. -/
theorem corner_setCorner (t : Triple) (i : Fin 3) (p : Point) (k : Fin 3) :
    corner (setCorner t i p) k = if k = i then p else corner t k := by
  fin_cases i <;> fin_cases k <;> simp [corner, setCorner]

/-- A triple is determined by its three indexed corners. -/
theorem eq_of_corner_eq {t s : Triple}
    (h : ∀ k : Fin 3, corner t k = corner s k) : t = s := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  cases t with
  | mk t1 t23 =>
    cases t23 with
    | mk t2 t3 =>
      cases s with
      | mk s1 s23 =>
        cases s23 with
        | mk s2 s3 =>
          have e0 : t1 = s1 := by simpa [corner] using h0
          have e1 : t2 = s2 := by simpa [corner] using h1
          have e2 : t3 = s3 := by simpa [corner] using h2
          rw [e0, e1, e2]

/-- The three corners of a triangle are pairwise distinct. -/
def PairwiseDistinct (t : Triple) : Prop :=
  ∀ i k : Fin 3, i ≠ k → corner t i ≠ corner t k

/-- Noncollinearity is strictness of all three triangle inequalities. -/
def Noncollinear (t : Triple) : Prop :=
  ∀ i k l : Fin 3, i ≠ k → k ≠ l → i ≠ l →
    dist (corner t i) (corner t l) <
      dist (corner t i) (corner t k) + dist (corner t k) (corner t l)

/-- A nondegenerate triangle has pairwise distinct, noncollinear corners. -/
def Nondegenerate (t : Triple) : Prop :=
  PairwiseDistinct t ∧ Noncollinear t

/-- Admissibility of the three-corner cycle without selecting the active corner. -/
def CycleFeasible (v : Face → Point) (t : Triple) : Prop :=
  (∀ i : Fin 3, Inside v (corner t i)) ∧
    (∀ j : Face, ∃ i : Fin 3, j ∈ faces v (corner t i)) ∧
      (∃ i : Fin 3, ActiveContact v (corner t i))

/-- A cycle minimizer is admissible and has least perimeter among admissible cycles. -/
def CycleMinimizer (v : Face → Point) (t : Triple) : Prop :=
  CycleFeasible v t ∧ ∀ q : Triple, CycleFeasible v q →
    trianglePerimeter t ≤ trianglePerimeter q

/-- The first cyclic relabeling of the three corners. -/
def rotate12 (q : Triple) : Triple :=
  (q.2.1, q.2.2, q.1)

/-- The second cyclic relabeling of the three corners. -/
def rotate23 (q : Triple) : Triple :=
  (q.2.2, q.1, q.2.1)

/-- A cyclic relabeling preserves the perimeter. -/
theorem trianglePerimeter_rotate12 (q : Triple) :
    trianglePerimeter (rotate12 q) = trianglePerimeter q := by
  dsimp only [trianglePerimeter, rotate12]
  ring

/-- The other cyclic relabeling preserves the perimeter. -/
theorem trianglePerimeter_rotate23 (q : Triple) :
    trianglePerimeter (rotate23 q) = trianglePerimeter q := by
  dsimp only [trianglePerimeter, rotate23]
  ring

/-- A marked feasible triangle is cycle-feasible. -/
theorem feasibleTriangle_cycleFeasible {v : Face → Point} {t : Triple}
    (h : FeasibleTriangle v t) : CycleFeasible v t := by
  obtain ⟨hx, hy, hz, hact, hall⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [corner] using hx
    · simpa [corner] using hy
    · simpa [corner] using hz
  · intro k
    rcases hall k with h0 | h1 | h2
    · exact ⟨0, by simpa [corner] using h0⟩
    · exact ⟨1, by simpa [corner] using h1⟩
    · exact ⟨2, by simpa [corner] using h2⟩
  · exact ⟨0, by simpa [corner] using hact⟩

/-- When the first corner is active, a cycle-feasible triple is marked feasible. -/
theorem feasible_of_cycle_active_zero {v : Face → Point} {q : Triple}
    (hq : CycleFeasible v q) (ha : ActiveContact v (corner q 0)) :
    FeasibleTriangle v q := by
  obtain ⟨hins, hcov, _⟩ := hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [corner] using hins 0
  · simpa [corner] using hins 1
  · simpa [corner] using hins 2
  · simpa [corner] using ha
  · intro i
    obtain ⟨r, hr⟩ := hcov i
    fin_cases r
    · exact Or.inl (by simpa [corner] using hr)
    · exact Or.inr (Or.inl (by simpa [corner] using hr))
    · exact Or.inr (Or.inr (by simpa [corner] using hr))

/-- When the second corner is active, rotating the corners marks it first. -/
theorem feasible_of_cycle_active_one {v : Face → Point} {q : Triple}
    (hq : CycleFeasible v q) (ha : ActiveContact v (corner q 1)) :
    FeasibleTriangle v (rotate12 q) := by
  obtain ⟨hins, hcov, _⟩ := hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [corner, rotate12] using hins 1
  · simpa [corner, rotate12] using hins 2
  · simpa [corner, rotate12] using hins 0
  · simpa [corner, rotate12] using ha
  · intro i
    obtain ⟨r, hr⟩ := hcov i
    fin_cases r
    · exact Or.inr (Or.inr (by simpa [corner, rotate12] using hr))
    · exact Or.inl (by simpa [corner, rotate12] using hr)
    · exact Or.inr (Or.inl (by simpa [corner, rotate12] using hr))

/-- When the third corner is active, the other rotation marks it first. -/
theorem feasible_of_cycle_active_two {v : Face → Point} {q : Triple}
    (hq : CycleFeasible v q) (ha : ActiveContact v (corner q 2)) :
    FeasibleTriangle v (rotate23 q) := by
  obtain ⟨hins, hcov, _⟩ := hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [corner, rotate23] using hins 2
  · simpa [corner, rotate23] using hins 0
  · simpa [corner, rotate23] using hins 1
  · simpa [corner, rotate23] using ha
  · intro i
    obtain ⟨r, hr⟩ := hcov i
    fin_cases r
    · exact Or.inr (Or.inl (by simpa [corner, rotate23] using hr))
    · exact Or.inr (Or.inr (by simpa [corner, rotate23] using hr))
    · exact Or.inl (by simpa [corner, rotate23] using hr)

/-- A minimum among marked triangles is a cycle minimizer. -/
theorem cycleMinimizer_of_marked {v : Face → Point} {t : Triple}
    (ht : FeasibleTriangle v t)
    (hmin : ∀ q : Triple, FeasibleTriangle v q →
      trianglePerimeter t ≤ trianglePerimeter q) : CycleMinimizer v t := by
  refine ⟨feasibleTriangle_cycleFeasible ht, ?_⟩
  intro q hq
  have hq' := hq
  obtain ⟨_, _, hactq⟩ := hq
  obtain ⟨r, hr⟩ := hactq
  fin_cases r
  · exact hmin q (feasible_of_cycle_active_zero hq' hr)
  · have hm := hmin (rotate12 q) (feasible_of_cycle_active_one hq' hr)
    rwa [trianglePerimeter_rotate12] at hm
  · have hm := hmin (rotate23 q) (feasible_of_cycle_active_two hq' hr)
    rwa [trianglePerimeter_rotate23] at hm

/-- An affine combination of points has the same combination of barycentric coordinates. -/
theorem bary_affine_comb (v : Face → Point) (i : Face) {a b : ℝ} (hab : a + b = 1)
    (x y : Point) :
    bary v i (a • x + b • y) = a * bary v i x + b * bary v i y := by
  have hz : a • x + b • y - v 0 = a • (x - v 0) + b • (y - v 0) := by
    have hv0 : v 0 = a • v 0 + b • v 0 := by
      rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hv0]
    rw [smul_sub, smul_sub]
    abel
  simp only [bary]
  rw [hz, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have ha : a = 1 - b := by linarith
  rw [ha]
  ring

/-- A midpoint of two points of the closed solid lies in the closed solid. -/
theorem inside_midpoint (v : Face → Point) {x y : Point}
    (hx : Inside v x) (hy : Inside v y) :
    Inside v ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  intro i
  rw [bary_affine_comb v i (by norm_num) x y]
  exact add_nonneg (mul_nonneg (by norm_num) (hx i)) (mul_nonneg (by norm_num) (hy i))

/-- The distance from a midpoint to either endpoint is half the side. -/
theorem dist_midpoint_left {x y : Point} :
    dist ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) x =
      (1 / 2) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - x = (1 / 2 : ℝ) • (y - x) := by
    rw [smul_sub]
    module
  rw [h, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_sub_rev y x]

/-- The distance from a midpoint to the other endpoint is half the side. -/
theorem dist_midpoint_right {x y : Point} :
    dist ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) y =
      (1 / 2) * dist x y := by
  have h : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y =
      (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x := by
    abel
  rw [h, dist_midpoint_left, dist_comm y x]

/-- The perimeter is the sum of the three cyclic corner distances. -/
theorem trianglePerimeter_eq_corner (t : Triple) :
    trianglePerimeter t = dist (corner t 0) (corner t 1) +
      dist (corner t 1) (corner t 2) + dist (corner t 2) (corner t 0) := by
  simp [trianglePerimeter, corner]

/-- The perimeter is the sum of the three pairwise corner distances. -/
theorem trianglePerimeter_perm (s : Triple) {i b c : Fin 3}
    (hib : i ≠ b) (hic : i ≠ c) (hbc : b ≠ c) :
    trianglePerimeter s = dist (corner s i) (corner s b) +
      dist (corner s i) (corner s c) + dist (corner s b) (corner s c) := by
  fin_cases i <;> fin_cases b <;> fin_cases c <;>
    simp_all [trianglePerimeter, corner, dist_comm] <;>
    try ring

/-- Barycentric coordinates along the segment from a point to a vertex. -/
theorem bary_toward_vertex {v : Face → Point} (hv : AffineIndependent ℝ v)
    (j k : Face) (x : Point) (ε : ℝ) :
    bary v k (x + ε • (v j - x)) =
      (1 - ε) * bary v k x + ε * (if k = j then 1 else 0) := by
  have h2 := bary_sub v k (x + ε • (v j - x)) x
  rw [add_sub_cancel_left, real_inner_smul_right, ← bary_sub v k (v j) x,
    bary_vertex v hv] at h2
  rw [mul_sub] at h2
  rw [show (1 - ε) * bary v k x = bary v k x - ε * bary v k x by ring]
  linarith only [h2]

/-- The closed solid is convex under the segment motion toward a vertex. -/
theorem inside_toward_vertex {v : Face → Point} (hv : AffineIndependent ℝ v)
    (j : Face) {x : Point} (hx : Inside v x) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Inside v (x + ε • (v j - x)) := by
  intro k
  rw [bary_toward_vertex hv j k x ε]
  exact add_nonneg (mul_nonneg (by linarith) (hx k))
    (mul_nonneg hε0 (by split_ifs <;> norm_num))

/-- A face incidence distinct from the opposite face survives motion toward the vertex. -/
theorem mem_faces_toward_vertex {v : Face → Point} (hv : AffineIndependent ℝ v)
    {j k : Face} {x : Point} (hx : k ∈ faces v x) (hk : k ≠ j) (ε : ℝ) :
    k ∈ faces v (x + ε • (v j - x)) := by
  rw [mem_faces, bary_toward_vertex hv j k x ε, mem_faces.mp hx, if_neg hk]
  ring

/-- Move corner `i` by the fraction `ε` of its displacement to vertex `v j`. -/
def moveCorner (v : Face → Point) (j : Face) (t : Triple) (i : Fin 3) (ε : ℝ) : Triple :=
  setCorner t i (corner t i + ε • (v j - corner t i))

/-- The moved corner follows the segment toward the vertex. -/
theorem corner_moveCorner_self (v : Face → Point) (j : Face) (t : Triple)
    (i : Fin 3) (ε : ℝ) :
    corner (moveCorner v j t i ε) i = corner t i + ε • (v j - corner t i) := by
  simp [moveCorner, corner_setCorner]

/-- Unmoved corners stay fixed. -/
theorem corner_moveCorner_ne {v : Face → Point} {j : Face} {t : Triple}
    {i k : Fin 3} (hki : k ≠ i) (ε : ℝ) :
    corner (moveCorner v j t i ε) k = corner t k := by
  simp [moveCorner, corner_setCorner, hki]

/-- At parameter zero the motion is the identity. -/
theorem moveCorner_zero (v : Face → Point) (j : Face) (t : Triple) (i : Fin 3) :
    moveCorner v j t i 0 = t := by
  apply eq_of_corner_eq
  intro k
  by_cases hki : k = i
  · subst k
    simp [moveCorner, corner_setCorner]
  · simp [moveCorner, corner_setCorner, hki]

/-- Moving one corner toward a vertex preserves cycle feasibility when another
corner is active and another corner remains on the repeated face. -/
theorem cycleFeasible_moveCorner {v : Face → Point} (hv : AffineIndependent ℝ v)
    {t : Triple} (ht : CycleFeasible v t) {j : Face} {i : Fin 3}
    {a : Fin 3} (ha : a ≠ i) (hact : ActiveContact v (corner t a))
    {f : Fin 3} (hf : f ≠ i) (hjf : j ∈ faces v (corner t f))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    CycleFeasible v (moveCorner v j t i ε) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    by_cases hki : k = i
    · subst k
      rw [corner_moveCorner_self]
      exact inside_toward_vertex hv j (ht.1 i) hε0 hε1
    · rw [corner_moveCorner_ne hki]
      exact ht.1 k
  · intro k
    obtain ⟨r, hr⟩ := ht.2.1 k
    by_cases hri : r = i
    · subst r
      by_cases hkj : k = j
      · subst k
        refine ⟨f, ?_⟩
        rw [corner_moveCorner_ne hf ε]
        exact hjf
      · refine ⟨i, ?_⟩
        rw [corner_moveCorner_self v j t i ε]
        exact mem_faces_toward_vertex hv hr hkj ε
    · refine ⟨r, ?_⟩
      rw [corner_moveCorner_ne hri ε]
      exact hr
  · refine ⟨a, ?_⟩
    rw [corner_moveCorner_ne ha ε]
    exact hact

/-- The derivative of the distance to a fixed point along a linear motion. -/
theorem hasDerivAt_dist_move {P Q u : Point} (h : P ≠ Q) :
    HasDerivAt (fun ε : ℝ => dist (P + ε • u) Q)
      (⟪u, P - Q⟫ / ‖P - Q‖) 0 :=
  hasDerivAt_add_smul_dist (X := Q) (Y := P) (u := u) h

/-- The same derivative with the distance written in the opposite order. -/
theorem hasDerivAt_dist_move_right {P Q u : Point} (h : P ≠ Q) :
    HasDerivAt (fun ε : ℝ => dist Q (P + ε • u))
      (⟪u, P - Q⟫ / ‖P - Q‖) 0 := by
  have h' := hasDerivAt_dist_move (P := P) (Q := Q) (u := u) h
  have hfun : (fun ε : ℝ => dist Q (P + ε • u)) =
      fun ε : ℝ => dist (P + ε • u) Q := by
    funext ε
    exact dist_comm Q (P + ε • u)
  rw [hfun]
  exact h'

/-- The one-corner derivative of the perimeter in direction `v j - corner i`. -/
def cornerDerivative (v : Face → Point) (j : Face) (t : Triple) (i : Fin 3) : ℝ :=
  ∑ k : Fin 3, if k = i then 0 else
    ⟪v j - corner t i, corner t i - corner t k⟫ / ‖corner t i - corner t k‖

/-- The derivative of a perimeter with one corner moving linearly. -/
private theorem hasDerivAt_perimeter_common {P Q R u : Point}
    (hPQ : P ≠ Q) (hPR : P ≠ R) :
    HasDerivAt (fun ε : ℝ =>
        dist (P + ε • u) Q + dist Q R + dist R (P + ε • u))
      (⟪u, P - Q⟫ / ‖P - Q‖ + ⟪u, P - R⟫ / ‖P - R‖) 0 := by
  have h1 := hasDerivAt_dist_move (P := P) (Q := Q) (u := u) hPQ
  have h2 := hasDerivAt_dist_move_right (P := P) (Q := R) (u := u) hPR
  have hc : HasDerivAt (fun _ : ℝ => dist Q R) 0 0 :=
    hasDerivAt_const (0 : ℝ) (dist Q R)
  have h := (h1.add hc).add h2
  have hfun : (((fun ε : ℝ => dist (P + ε • u) Q) + fun _ : ℝ => dist Q R) +
      fun ε : ℝ => dist R (P + ε • u)) =
      fun ε : ℝ => dist (P + ε • u) Q + dist Q R + dist R (P + ε • u) := by
    funext ε
    rfl
  rw [hfun] at h
  simpa using h

/-- Each of the three single-corner perimeter motions has its corner derivative. -/
theorem hasDerivAt_perimeter_moveCorner {v : Face → Point} {t : Triple}
    (hdist : PairwiseDistinct t) (j : Face) (i : Fin 3) :
    HasDerivAt (fun ε : ℝ => trianglePerimeter (moveCorner v j t i ε))
      (cornerDerivative v j t i) 0 := by
  fin_cases i
  · change HasDerivAt (fun ε : ℝ => trianglePerimeter (moveCorner v j t 0 ε))
      (cornerDerivative v j t 0) 0
    have hfun : (fun ε : ℝ => trianglePerimeter (moveCorner v j t 0 ε)) =
        fun ε : ℝ => dist (corner t 0 + ε • (v j - corner t 0)) (corner t 1) +
          dist (corner t 1) (corner t 2) +
          dist (corner t 2) (corner t 0 + ε • (v j - corner t 0)) := by
      funext ε
      simp [trianglePerimeter_eq_corner, moveCorner, setCorner, corner, dist_comm]
      try ring
    rw [hfun]
    have hd := hasDerivAt_perimeter_common (P := corner t 0) (Q := corner t 1)
      (R := corner t 2) (u := v j - corner t 0)
      (hdist 0 1 (by decide)) (hdist 0 2 (by decide))
    convert hd using 1
    simp [cornerDerivative, Fin.sum_univ_three]
  · change HasDerivAt (fun ε : ℝ => trianglePerimeter (moveCorner v j t 1 ε))
      (cornerDerivative v j t 1) 0
    have hfun : (fun ε : ℝ => trianglePerimeter (moveCorner v j t 1 ε)) =
        fun ε : ℝ => dist (corner t 1 + ε • (v j - corner t 1)) (corner t 0) +
          dist (corner t 0) (corner t 2) +
          dist (corner t 2) (corner t 1 + ε • (v j - corner t 1)) := by
      funext ε
      simp [trianglePerimeter_eq_corner, moveCorner, setCorner, corner, dist_comm]
      try ring
    rw [hfun]
    have hd := hasDerivAt_perimeter_common (P := corner t 1) (Q := corner t 0)
      (R := corner t 2) (u := v j - corner t 1)
      (hdist 1 0 (by decide)) (hdist 1 2 (by decide))
    convert hd using 1
    simp [cornerDerivative, Fin.sum_univ_three]
  · change HasDerivAt (fun ε : ℝ => trianglePerimeter (moveCorner v j t 2 ε))
      (cornerDerivative v j t 2) 0
    have hfun : (fun ε : ℝ => trianglePerimeter (moveCorner v j t 2 ε)) =
        fun ε : ℝ => dist (corner t 2 + ε • (v j - corner t 2)) (corner t 0) +
          dist (corner t 0) (corner t 1) +
          dist (corner t 1) (corner t 2 + ε • (v j - corner t 2)) := by
      funext ε
      simp [trianglePerimeter_eq_corner, moveCorner, setCorner, corner, dist_comm]
      try ring
    rw [hfun]
    have hd := hasDerivAt_perimeter_common (P := corner t 2) (Q := corner t 0)
      (R := corner t 1) (u := v j - corner t 2)
      (hdist 2 0 (by decide)) (hdist 2 1 (by decide))
    convert hd using 1
    simp [cornerDerivative, Fin.sum_univ_three]

/-- The sum of a pair of opposite corner derivatives is minus the side length. -/
theorem homothety_pair_derivative {V P Q : Point} (h : P ≠ Q) :
    ⟪V - P, P - Q⟫ / ‖P - Q‖ + ⟪V - Q, Q - P⟫ / ‖Q - P‖ = -dist P Q := by
  have hpq : ‖P - Q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hqp : ‖Q - P‖ = ‖P - Q‖ := norm_sub_rev Q P
  have hsum : ⟪V - P, P - Q⟫ + ⟪V - Q, Q - P⟫ = -(‖P - Q‖ ^ 2) := by
    have h1 : ⟪V - Q, Q - P⟫ = -⟪V - Q, P - Q⟫ := by
      rw [show Q - P = -(P - Q) by abel, inner_neg_right]
    rw [h1, ← sub_eq_add_neg, ← inner_sub_left]
    have hdiff : V - P - (V - Q) = Q - P := by abel
    rw [hdiff, show Q - P = -(P - Q) by abel, inner_neg_left,
      real_inner_self_eq_norm_sq]
  rw [hqp, dist_eq_norm, ← add_div, hsum]
  field_simp [hpq]

/-- The three single-corner derivatives sum to minus the perimeter. -/
theorem sum_cornerDerivative {v : Face → Point} {t : Triple}
    (hdist : PairwiseDistinct t) (j : Face) :
    ∑ i : Fin 3, cornerDerivative v j t i = -trianglePerimeter t := by
  have h01 := homothety_pair_derivative (V := v j) (P := corner t 0) (Q := corner t 1)
    (hdist 0 1 (by decide))
  have h02 := homothety_pair_derivative (V := v j) (P := corner t 0) (Q := corner t 2)
    (hdist 0 2 (by decide))
  have h12 := homothety_pair_derivative (V := v j) (P := corner t 1) (Q := corner t 2)
    (hdist 1 2 (by decide))
  rw [Fin.sum_univ_three, trianglePerimeter_eq_corner]
  simp [cornerDerivative, Fin.sum_univ_three]
  have h20 : dist (corner t 2) (corner t 0) = dist (corner t 0) (corner t 2) :=
    dist_comm _ _
  linarith

/-- A right minimum has nonnegative right derivative. -/
theorem nonneg_of_right_min {f : ℝ → ℝ} {d : ℝ} (hder : HasDerivAt f d 0)
    (hmin : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → f 0 ≤ f ε) : 0 ≤ d := by
  have ht := hder.tendsto_slope_zero_right
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  have hpos : 0 < ε := hε.1
  have hle : f 0 ≤ f ε := hmin ε hpos hε.2.le
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hpos.le) (sub_nonneg.mpr hle)

/-- Two distinct active corners cannot share a repeated face at a nondegenerate
minimizing cycle. -/
theorem false_of_repeated_face_two_active {v : Face → Point}
    (hv : AffineIndependent ℝ v) {t : Triple}
    (hmin : CycleMinimizer v t) (hdist : PairwiseDistinct t)
    {j : Face} {a b : Fin 3} (hab : a ≠ b)
    (hja : j ∈ faces v (corner t a)) (hjb : j ∈ faces v (corner t b))
    {c d : Fin 3} (hcd : c ≠ d)
    (hactc : ActiveContact v (corner t c))
    (hactd : ActiveContact v (corner t d)) : False := by
  have hderiv_nonneg : ∀ i : Fin 3, 0 ≤ cornerDerivative v j t i := by
    intro i
    have hact : ∃ p : Fin 3, p ≠ i ∧ ActiveContact v (corner t p) := by
      by_cases hci : c = i
      · refine ⟨d, ?_, hactd⟩
        intro hd
        exact hcd (hd.trans hci.symm).symm
      · exact ⟨c, hci, hactc⟩
    have hface : ∃ q : Fin 3, q ≠ i ∧ j ∈ faces v (corner t q) := by
      by_cases hai : a = i
      · refine ⟨b, ?_, hjb⟩
        intro hb
        exact hab (hb.trans hai.symm).symm
      · exact ⟨a, hai, hja⟩
    obtain ⟨p, hpi, hactp⟩ := hact
    obtain ⟨q, hqi, hjq⟩ := hface
    have hmin0 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (fun ε : ℝ => trianglePerimeter (moveCorner v j t i ε)) 0 ≤
          (fun ε : ℝ => trianglePerimeter (moveCorner v j t i ε)) ε := by
      intro ε hε0 hε1
      dsimp only
      rw [moveCorner_zero]
      exact hmin.2 (moveCorner v j t i ε)
        (cycleFeasible_moveCorner hv hmin.1 hpi hactp hqi hjq hε0.le hε1)
    exact nonneg_of_right_min (hasDerivAt_perimeter_moveCorner hdist j i) hmin0
  have hsum_nonneg : 0 ≤ ∑ i : Fin 3, cornerDerivative v j t i :=
    Finset.sum_nonneg (fun i _ => hderiv_nonneg i)
  have hsum_eq := sum_cornerDerivative (v := v) (t := t) hdist j
  rw [hsum_eq] at hsum_nonneg
  have hper_pos : 0 < trianglePerimeter t := by
    rw [trianglePerimeter_eq_corner]
    have h01 : 0 < dist (corner t 0) (corner t 1) :=
      dist_pos.mpr (hdist 0 1 (by decide))
    have h12 : 0 ≤ dist (corner t 1) (corner t 2) := dist_nonneg
    have h20 : 0 ≤ dist (corner t 2) (corner t 0) := dist_nonneg
    linarith
  linarith

/-- Two distinct indices among three leave a third index. -/
private theorem exists_two_ne (i : Fin 3) :
    ∃ b c : Fin 3, i ≠ b ∧ i ≠ c ∧ b ≠ c := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

/-- Two distinct indices among three determine a third distinct index. -/
private theorem exists_third {a b : Fin 3} (hab : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;> simp_all <;>
    (first
      | exact ⟨2, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨0, by decide, by decide⟩)

/-- Every corner of a noncollinear minimizing cycle lies on some closed face. -/
theorem exists_face_corner_of_minimizer {v : Face → Point} {t : Triple}
    (hmin : CycleMinimizer v t) (hnc : Noncollinear t) (i : Fin 3) :
    ∃ j : Face, j ∈ faces v (corner t i) := by
  by_contra hno
  obtain ⟨b, c, hib, hic, hbc⟩ := exists_two_ne i
  let m : Point := (1 / 2 : ℝ) • corner t b + (1 / 2 : ℝ) • corner t c
  let t' : Triple := setCorner t i m
  have hfeas : CycleFeasible v t' := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      by_cases hki : k = i
      · subst k
        have hcm : corner t' i = m := by
          change corner (setCorner t i m) i = m
          rw [corner_setCorner, if_pos rfl]
        rw [hcm]
        exact inside_midpoint v (hmin.1.1 b) (hmin.1.1 c)
      · have hck : corner t' k = corner t k := by
          change corner (setCorner t i m) k = corner t k
          rw [corner_setCorner, if_neg hki]
        rw [hck]
        exact hmin.1.1 k
    · intro j
      obtain ⟨r, hr⟩ := hmin.1.2.1 j
      have hri : r ≠ i := by
        rintro rfl
        exact hno ⟨j, hr⟩
      refine ⟨r, ?_⟩
      have hcr : corner t' r = corner t r := by
        change corner (setCorner t i m) r = corner t r
        rw [corner_setCorner, if_neg hri]
      rw [hcr]
      exact hr
    · obtain ⟨r, hact⟩ := hmin.1.2.2
      have hri : r ≠ i := by
        rintro rfl
        obtain ⟨p, q, _, hp, _⟩ := hact
        exact hno ⟨p, hp⟩
      refine ⟨r, ?_⟩
      have hcr : corner t' r = corner t r := by
        change corner (setCorner t i m) r = corner t r
        rw [corner_setCorner, if_neg hri]
      rw [hcr]
      exact hact
  have hminle := hmin.2 t' hfeas
  have hper' : trianglePerimeter t' =
      dist (corner t' i) (corner t' b) + dist (corner t' i) (corner t' c) +
        dist (corner t' b) (corner t' c) :=
    trianglePerimeter_perm t' hib hic hbc
  have hti : corner t' i = m := by
    change corner (setCorner t i m) i = m
    rw [corner_setCorner, if_pos rfl]
  have htb : corner t' b = corner t b := by
    change corner (setCorner t i m) b = corner t b
    rw [corner_setCorner, if_neg (Ne.symm hib)]
  have htc : corner t' c = corner t c := by
    change corner (setCorner t i m) c = corner t c
    rw [corner_setCorner, if_neg (Ne.symm hic)]
  rw [hti, htb, htc] at hper'
  have hmbd : dist m (corner t b) = (1 / 2) * dist (corner t b) (corner t c) := by
    dsimp only [m]
    exact dist_midpoint_left
  have hmcd : dist m (corner t c) = (1 / 2) * dist (corner t b) (corner t c) := by
    dsimp only [m]
    exact dist_midpoint_right
  rw [hmbd, hmcd] at hper'
  have hper : trianglePerimeter t =
      dist (corner t i) (corner t b) + dist (corner t i) (corner t c) +
        dist (corner t b) (corner t c) :=
    trianglePerimeter_perm t hib hic hbc
  have hineq := hnc b i c (Ne.symm hib) hic hbc
  rw [dist_comm (corner t b) (corner t i)] at hineq
  rw [hper'] at hminle
  rw [hper] at hminle
  linarith

/-- Two distinct active corners together with one incident face at every corner
force a face incident to two distinct corners. -/
theorem exists_repeated_face_of_two_active {v : Face → Point} {t : Triple}
    {a b : Fin 3} (hab : a ≠ b)
    (hacta : ActiveContact v (corner t a))
    (hactb : ActiveContact v (corner t b))
    (hface : ∀ i : Fin 3, ∃ j : Face, j ∈ faces v (corner t i)) :
    ∃ j : Face, ∃ p q : Fin 3, p ≠ q ∧
      j ∈ faces v (corner t p) ∧ j ∈ faces v (corner t q) := by
  classical
  obtain ⟨c, hca, hcb⟩ := exists_third hab
  by_contra hno
  have hdisj : ∀ p q : Fin 3, p ≠ q →
      Disjoint (faces v (corner t p)) (faces v (corner t q)) := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro j hjp hjq
    exact hno ⟨j, p, q, hpq, hjp, hjq⟩
  obtain ⟨p1, q1, hpq1, hp1, hq1⟩ := hacta
  have ha_card : 1 < (faces v (corner t a)).card :=
    Finset.one_lt_card.mpr ⟨p1, hp1, q1, hq1, hpq1.1⟩
  obtain ⟨p2, q2, hpq2, hp2, hq2⟩ := hactb
  have hb_card : 1 < (faces v (corner t b)).card :=
    Finset.one_lt_card.mpr ⟨p2, hp2, q2, hq2, hpq2.1⟩
  obtain ⟨j0, hj0⟩ := hface c
  have hc_card : 0 < (faces v (corner t c)).card :=
    Finset.card_pos.mpr ⟨j0, hj0⟩
  have hbc_disj : Disjoint (faces v (corner t b)) (faces v (corner t c)) :=
    hdisj b c (Ne.symm hcb)
  have ha_disj : Disjoint (faces v (corner t a))
      (faces v (corner t b) ∪ faces v (corner t c)) := by
    rw [Finset.disjoint_union_right]
    exact ⟨hdisj a b hab, hdisj a c (Ne.symm hca)⟩
  have hcard_bc := Finset.card_union_of_disjoint hbc_disj
  have hcard_abc := Finset.card_union_of_disjoint ha_disj
  have hle : (faces v (corner t a) ∪
      (faces v (corner t b) ∪ faces v (corner t c))).card ≤ 4 := by
    calc _ ≤ (Finset.univ : Finset Face).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 4 := by simp
  rw [hcard_abc, hcard_bc] at hle
  omega

/-- At most one corner of a nondegenerate minimizing cycle is an active contact. -/
theorem at_most_one_active_corner {v : Face → Point} (hv : AffineIndependent ℝ v)
    {t : Triple} (hmin : CycleMinimizer v t) (hnd : Nondegenerate t)
    {a b : Fin 3} (ha : ActiveContact v (corner t a))
    (hb : ActiveContact v (corner t b)) : a = b := by
  by_contra hab
  have hface : ∀ i : Fin 3, ∃ j : Face, j ∈ faces v (corner t i) :=
    fun i => exists_face_corner_of_minimizer hmin hnd.2 i
  obtain ⟨j, p, q, hpq, hjp, hjq⟩ :=
    exists_repeated_face_of_two_active hab ha hb hface
  exact false_of_repeated_face_two_active hv hmin hnd.1 hpq hjp hjq hab ha hb

end HearingTetrahedra.FirstActive
