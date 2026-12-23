import HearingTetrahedra.TetraGram.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Width and barycentric gradients of a tetrahedron

The gradients of the barycentric coordinates express opposite-edge line distances and vertex
altitudes. The sector inequality then bounds each sum of gradients, strictly except for sums
indexed by two faces.
-/

noncomputable section

namespace HearingTetrahedra.FourFacePaths

open TetraGram
open scoped RealInnerProductSpace

variable (v : Face → Point)

/-- The gradient of the barycentric coordinate opposite face `i`. -/
def grad (i : Face) : Point := (signedContent v)⁻¹ • normal v i

/-- The affine barycentric coordinate with its prescribed value at vertex zero. -/
def bary (i : Face) (x : Point) : ℝ :=
  (if i = 0 then 1 else 0) + ⟪grad v i, x - v 0⟫

/-- At vertex `j` the coordinate opposite face `i` is the Kronecker delta. -/
theorem bary_vertex (hv : AffineIndependent ℝ v) (i j : Face) :
    bary v i (v j) = if i = j then 1 else 0 := by
  rw [bary, grad, real_inner_smul_left, normal_inner_sub]
  split_ifs <;> simp [signedContent_ne_zero v hv]

/-- The sum of the four barycentric gradients vanishes. -/
theorem grad_sum : ∑ i, grad v i = 0 := by
  simp only [grad, ← Finset.smul_sum, normal_sum, smul_zero]

/-- Summing one constant at its designated label and zero elsewhere gives that constant. -/
private theorem sum_indicator (i : Face) (a : ℝ) :
    (∑ j : Face, if i = j then a else 0) = a := by
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ h
    rw [if_neg h.symm]
  · simp

/-- The barycentric coordinates of every point sum to one. -/
theorem bary_sum (x : Point) : ∑ i, bary v i x = 1 := by
  have h : (∑ i : Face, if i = 0 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single (0 : Face)]
    · rw [if_pos rfl]
    · intro i _ hi
      rw [if_neg hi]
    · simp
  simp only [bary, Finset.sum_add_distrib, h, ← sum_inner, grad_sum, inner_zero_left, add_zero]

/-- Differences of barycentric coordinates are inner products with their gradients. -/
theorem bary_sub (i : Face) (x y : Point) :
    bary v i x - bary v i y = ⟪grad v i, x - y⟫ := by
  simp only [bary, inner_sub_right]
  ring

/-- Translating a point adds the inner product of the translation with the gradient. -/
private theorem bary_add (i : Face) (x d : Point) :
    bary v i (x + d) = bary v i x + ⟪grad v i, d⟫ := by
  have h := bary_sub v i (x + d) x
  rw [add_sub_cancel_left] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- Every family of real barycentric coordinates of sum one describes a point. -/
private theorem exists_point_bary (hv : AffineIndependent ℝ v)
    (a : Face → ℝ) (ha : ∑ j, a j = 1) :
    ∃ x : Point, ∀ i, bary v i x = a i := by
  refine ⟨v 0 + ∑ j, a j • (v j - v 0), fun i => ?_⟩
  have hpair (j : Face) : ⟪grad v i, v j - v 0⟫ =
      (if i = j then 1 else 0) - (if i = 0 then 1 else 0) := by
    rw [← bary_sub, bary_vertex v hv, bary_vertex v hv]
  rw [bary_add, bary_vertex v hv, inner_sum]
  simp only [real_inner_smul_right, hpair, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ha, one_mul]
  have hsum : (∑ j, a j * (if i = j then (1 : ℝ) else 0)) = a i := by
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, mul_one]
    · intro j _ hj
      rw [if_neg hj.symm, mul_zero]
    · simp
  rw [hsum]
  ring

/-- A barycentric gradient is nonzero on a nondegenerate tetrahedron. -/
private theorem grad_ne_zero (hv : AffineIndependent ℝ v) (i : Face) : grad v i ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  have h := bary_sub v i (v i) (v j)
  rw [bary_vertex v hv, bary_vertex v hv, if_pos rfl, if_neg hj.symm, sub_zero] at h
  intro hz
  rw [hz, inner_zero_left] at h
  exact one_ne_zero h

/-- For a set of face labels, the common affine locus of those faces. -/
def edgeLine (s : Finset Face) : Set Point :=
  {x | ∀ i ∈ s, bary v i x = 0}

/-- The affine plane of the triangle opposite vertex `i`. -/
def facePlane (i : Face) : Set Point := {x | bary v i x = 0}

/-- The lines on opposite sides of a pair of faces have this normal separation. -/
def pairWidth (i j : Face) : ℝ := ‖grad v i + grad v j‖⁻¹

/-- The width is the smallest line separation among the opposite-edge pairs. -/
def width : ℝ :=
  min (pairWidth v 0 1)
    (min (pairWidth v 0 2)
      (min (pairWidth v 0 3)
        (min (pairWidth v 1 2) (min (pairWidth v 1 3) (pairWidth v 2 3)))))

/-- The altitude at vertex `i` is the reciprocal norm of its barycentric gradient. -/
def altitude (i : Face) : ℝ := ‖grad v i‖⁻¹

/-- In this sector the minimum opposite-edge line separation is below every altitude. -/
def Sector : Prop := ∀ i, width v < altitude v i

/-- The normal sum for a pair of distinct faces is nonzero. -/
private theorem pair_grad_ne_zero (hv : AffineIndependent ℝ v) (i j : Face) (hij : i ≠ j) :
    grad v i + grad v j ≠ 0 := by
  obtain ⟨k, l, _, hc⟩ := opposite_pair hij
  have hk : k ∈ ({i, j} : Finset Face)ᶜ := by rw [hc]; exact Finset.mem_insert_self _ _
  have hik : i ≠ k := by
    intro h
    subst k
    exact (Finset.mem_compl.mp hk) (Finset.mem_insert_self _ _)
  have hjk : j ≠ k := by
    intro h
    subst k
    exact (Finset.mem_compl.mp hk) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have h : ⟪grad v i + grad v j, v i - v k⟫ = 1 := by
    rw [inner_add_left, ← bary_sub, ← bary_sub, bary_vertex v hv, bary_vertex v hv,
      bary_vertex v hv, bary_vertex v hv, if_pos rfl, if_neg hik, if_neg hij.symm, if_neg hjk,
      sub_zero, sub_zero, add_zero]
  intro hz
  rw [hz, inner_zero_left] at h
  exact zero_ne_one h

/-- Each opposite-edge line separation is positive. -/
theorem pairWidth_pos (hv : AffineIndependent ℝ v) (i j : Face) (hij : i ≠ j) :
    0 < pairWidth v i j :=
  inv_pos.mpr (norm_pos_iff.mpr (pair_grad_ne_zero v hv i j hij))

/-- The minimum opposite-edge line separation is positive. -/
theorem width_pos (hv : AffineIndependent ℝ v) : 0 < width v := by
  simp only [width, lt_min_iff]
  exact ⟨pairWidth_pos v hv 0 1 (by decide), pairWidth_pos v hv 0 2 (by decide),
    pairWidth_pos v hv 0 3 (by decide), pairWidth_pos v hv 1 2 (by decide),
    pairWidth_pos v hv 1 3 (by decide), pairWidth_pos v hv 2 3 (by decide)⟩

/-- The width is at most the line separation for any chosen pair of distinct faces. -/
theorem width_le_pair (i j : Face) (hij : i ≠ j) : width v ≤ pairWidth v i j := by
  refine on_distinct_faces (P := fun i j => width v ≤ pairWidth v i j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j hij
  · intro k l h
    simpa only [pairWidth, add_comm] using h
  all_goals
    unfold width
    first
    | exact min_le_left _ _
    | apply (min_le_right _ _).trans
      first
      | exact min_le_left _ _
      | apply (min_le_right _ _).trans
        first
        | exact min_le_left _ _
        | apply (min_le_right _ _).trans
          first
          | exact min_le_left _ _
          | apply (min_le_right _ _).trans
            first | exact min_le_left _ _ | exact min_le_right _ _

/-- A sum over complementary face sets has the same norm as the original sum. -/
private theorem norm_grad_sum_compl (s : Finset Face) :
    ‖∑ i ∈ s, grad v i‖ = ‖∑ i ∈ sᶜ, grad v i‖ := by
  have h := (Finset.sum_add_sum_compl s (grad v)).trans (grad_sum v)
  rw [eq_neg_of_add_eq_zero_left h, norm_neg]

/-- In the sector, multiplying a single gradient norm by the width gives a strict bound. -/
private theorem width_mul_grad_lt (hv : AffineIndependent ℝ v) (hs : Sector v) (i : Face) :
    width v * ‖grad v i‖ < 1 := by
  have h := hs i
  rw [altitude, ← one_div] at h
  exact (lt_div_iff₀ (norm_pos_iff.mpr (grad_ne_zero v hv i))).mp h

/-- The width times a sum of gradients has norm strictly less than one unless
there are exactly two gradients. -/
theorem grad_strict (hv : AffineIndependent ℝ v) (hs : Sector v) (s : Finset Face)
    (hn : s.card ≠ 2) : width v * ‖∑ i ∈ s, grad v i‖ < 1 := by
  have hcard : s.card ≤ 4 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ s
  have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases hcases with h | h | h | h
  · rw [Finset.card_eq_zero.mp h, Finset.sum_empty, norm_zero, mul_zero]
    exact zero_lt_one
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    rw [Finset.sum_singleton]
    exact width_mul_grad_lt v hv hs i
  · have hc : (sᶜ).card = 1 := by rw [Finset.card_compl, Fintype.card_fin, h]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    rw [norm_grad_sum_compl v s, hi, Finset.sum_singleton]
    exact width_mul_grad_lt v hv hs i
  · have hc : (sᶜ).card = 0 := by rw [Finset.card_compl, Fintype.card_fin, h]
    rw [norm_grad_sum_compl v s, Finset.card_eq_zero.mp hc, Finset.sum_empty, norm_zero, mul_zero]
    exact zero_lt_one

/-- In the sector, the width times the norm of any sum of gradients is at most one. -/
theorem grad_bound (hv : AffineIndependent ℝ v) (hs : Sector v) (s : Finset Face) :
    width v * ‖∑ i ∈ s, grad v i‖ ≤ 1 := by
  by_cases hc : s.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
    rw [Finset.sum_pair hij]
    apply (le_div_iff₀ (norm_pos_iff.mpr (pair_grad_ne_zero v hv i j hij))).mp
    rw [one_div]
    exact width_le_pair v i j hij
  · exact (grad_strict v hv hs s hc).le

/-- The normal displacement across two levels whose values differ by one. -/
private def normalStep (g : Point) : Point := (‖g‖ ^ 2)⁻¹ • g

/-- The unit change of level is attained by the prescribed normal displacement. -/
private theorem inner_normalStep (g : Point) (hg : g ≠ 0) :
    ⟪g, normalStep g⟫ = 1 := by
  rw [normalStep, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_pos_iff.mpr hg).ne')]

/-- The normal displacement has length the reciprocal norm of the normal. -/
private theorem norm_normalStep (g : Point) (hg : g ≠ 0) :
    ‖normalStep g‖ = ‖g‖⁻¹ := by
  have hn := norm_pos_iff.mpr hg
  rw [normalStep, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hn 2))]
  field_simp [hn.ne']

/-- Cauchy–Schwarz gives a lower bound on the distance across two levels
whose values differ by one. -/
private theorem inv_norm_le_dist_of_inner (g x y : Point) (hg : g ≠ 0)
    (h : ⟪g, x - y⟫ = 1) : ‖g‖⁻¹ ≤ dist x y := by
  have hc := abs_real_inner_le_norm g (x - y)
  rw [h, abs_one] at hc
  rw [← one_div, dist_eq_norm]
  exact (div_le_iff₀ (norm_pos_iff.mpr hg)).mpr (by rwa [mul_comm])

/-- The altitude is the attained minimum of the distances from a vertex to
the affine plane through the other three vertices. -/
theorem altitude_isLeast (hv : AffineIndependent ℝ v) (i : Face) :
    IsLeast {d | ∃ x ∈ facePlane v i, dist (v i) x = d} (altitude v i) := by
  have hg := grad_ne_zero v hv i
  refine ⟨?_, ?_⟩
  · let x := v i - normalStep (grad v i)
    have hx : v i - x = normalStep (grad v i) := sub_sub_cancel _ _
    have hb := bary_sub v i (v i) x
    rw [bary_vertex v hv, if_pos rfl, hx, inner_normalStep _ hg] at hb
    refine ⟨x, ?_, ?_⟩
    · change bary v i x = 0
      linarith only [hb]
    · rw [dist_eq_norm, hx, norm_normalStep _ hg, altitude]
  · rintro _ ⟨x, hx, rfl⟩
    change bary v i x = 0 at hx
    apply inv_norm_le_dist_of_inner (grad v i) (v i) x hg
    rw [← bary_sub, bary_vertex v hv, if_pos rfl, hx, sub_zero]

/-- The barycentric coordinates indexed by a pair sum to one on the opposite line. -/
private theorem bary_pair_on_opposite {i j : Face} (hij : i ≠ j) (x : Point)
    (hx : x ∈ edgeLine v ({i, j} : Finset Face)ᶜ) :
    bary v i x + bary v j x = 1 := by
  have hs := Finset.sum_add_sum_compl ({i, j} : Finset Face) (fun k => bary v k x)
  rw [Finset.sum_pair hij, Finset.sum_eq_zero hx, add_zero] at hs
  exact hs.trans (bary_sum v x)

/-- The reciprocal norm of the pair gradient is the attained least distance
between the two opposite affine lines. -/
theorem pairWidth_isLeast (hv : AffineIndependent ℝ v) (i j : Face) (hij : i ≠ j) :
    IsLeast {d | ∃ x ∈ edgeLine v {i, j}, ∃ y ∈ edgeLine v ({i, j} : Finset Face)ᶜ,
      dist x y = d} (pairWidth v i j) := by
  let g := grad v i + grad v j
  have hg : g ≠ 0 := pair_grad_ne_zero v hv i j hij
  refine ⟨?_, ?_⟩
  · let d := normalStep g
    let a : Face → ℝ := fun k => (if i = k then ⟪grad v i, d⟫ else 0) +
      (if j = k then ⟪grad v j, d⟫ else 0)
    have ha : ∑ k, a k = 1 := by
      simp only [a, Finset.sum_add_distrib, sum_indicator, ← inner_add_left]
      exact inner_normalStep g hg
    obtain ⟨y, hy⟩ := exists_point_bary v hv a ha
    let x := y - d
    have hd : y - x = d := sub_sub_cancel _ _
    refine ⟨x, ?_, y, ?_, ?_⟩
    · intro k hk
      have hb := bary_sub v k y x
      rw [hd, hy k] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp only [a, if_true, if_neg hij.symm, add_zero] at hb
        linarith only [hb]
      · simp only [a, if_true, if_neg hij, zero_add] at hb
        linarith only [hb]
    · intro k hk
      have hne := Finset.mem_compl.mp hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      rw [hy]
      simp only [a, if_neg (Ne.symm hne.1), if_neg (Ne.symm hne.2), add_zero]
    · rw [dist_comm x y, dist_eq_norm, hd, norm_normalStep g hg, pairWidth]
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    have hi := hx i (Finset.mem_insert_self _ _)
    have hj := hx j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [dist_comm x y]
    apply inv_norm_le_dist_of_inner g y x hg
    change ⟪grad v i + grad v j, y - x⟫ = 1
    rw [inner_add_left, ← bary_sub, ← bary_sub, hi, hj, sub_zero, sub_zero]
    exact bary_pair_on_opposite v hij y hy

end HearingTetrahedra.FourFacePaths
