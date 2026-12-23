import HearingTetrahedra.FourFacePaths.Path
import Mathlib.Tactic.Linarith

/-!
# The feet of a shortest opposite-edge perpendicular

The minimum distance between opposite edge lines is attained at feet in the open edges. The
strict altitude comparison bounds each nonzero barycentric coordinate of those feet by one.
Minimality makes the segment perpendicular to both edge directions.
-/

noncomputable section

namespace HearingTetrahedra.FourFacePaths

open TetraGram
open scoped RealInnerProductSpace

/-- The feet of a width-minimizing common perpendicular on opposite open edges. -/
structure OppositeFeet (v : Face → Point) (x y : Point) : Prop where
  /-- The first foot lies in the tetrahedron. -/
  inside_left : Inside v x
  /-- The second foot lies in the tetrahedron. -/
  inside_right : Inside v y
  /-- Exactly two faces contain the first foot. -/
  pair : (faces v x).card = 2
  /-- The other two faces contain the second foot. -/
  opposite : faces v y = (faces v x)ᶜ
  /-- The feet are separated by the minimum opposite-edge line distance. -/
  distance : dist x y = width v
  /-- The distance between the feet minimizes distance between their two lines. -/
  minimal : ∀ x' ∈ edgeLine v (faces v x), ∀ y' ∈ edgeLine v (faces v y),
    dist x y ≤ dist x' y'
  /-- The displacement is perpendicular to the direction of the first line. -/
  normal_left : ∀ u : Point, (∀ i ∈ faces v x, ⟪grad v i, u⟫ = 0) → ⟪u, y - x⟫ = 0
  /-- The displacement is perpendicular to the direction of the second line. -/
  normal_right : ∀ u : Point, (∀ i ∈ faces v y, ⟪grad v i, u⟫ = 0) → ⟪u, y - x⟫ = 0

/-- A point at distance one width from a point on a face plane has that face's
coordinate strictly below one. -/
private theorem bary_lt_one_of_dist {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hs : Sector v) {x y : Point} (hd : dist x y = width v) {i : Face}
    (hy : bary v i y = 0) : bary v i x < 1 := by
  have hstrict := grad_strict v hv hs {i} (by simp)
  rw [Finset.sum_singleton] at hstrict
  have hinner := real_inner_le_norm (grad v i) (x - y)
  rw [← bary_sub, hy, sub_zero, ← dist_eq_norm, hd, mul_comm] at hinner
  exact hinner.trans_lt hstrict

/-- The two coordinates supported on the complementary edge sum to one and are
strictly below one, so both are positive. -/
private theorem inside_of_opposite_distance {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hs : Sector v) {x y : Point} (hp : (faces v y).card = 2)
    (ho : faces v x = (faces v y)ᶜ) (hd : dist x y = width v) : Inside v x := by
  obtain ⟨i, j, hij, hfaces⟩ := Finset.card_eq_two.mp hp
  have hzero : (∑ k ∈ (faces v y)ᶜ, bary v k x) = 0 := by
    rw [← ho]
    exact Finset.sum_eq_zero fun _ hk => mem_faces.mp hk
  have hsum := (Finset.sum_add_sum_compl (faces v y) (fun k => bary v k x)).trans (bary_sum v x)
  rw [hzero, add_zero, hfaces, Finset.sum_pair hij] at hsum
  have hiy : i ∈ faces v y := by
    rw [hfaces]
    exact Finset.mem_insert_self i {j}
  have hjy : j ∈ faces v y := by
    rw [hfaces]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  have hi := bary_lt_one_of_dist hv hs hd (mem_faces.mp hiy)
  have hj := bary_lt_one_of_dist hv hs hd (mem_faces.mp hjy)
  intro k
  by_cases hk : k ∈ faces v y
  · rw [hfaces] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · linarith only [hsum, hj]
    · linarith only [hsum, hi]
  · have hx : k ∈ faces v x := by
      rw [ho]
      exact Finset.mem_compl.mpr hk
    exact (mem_faces.mp hx).ge

/-- A displacement tangent to all incident faces stays on their common affine locus. -/
private theorem add_smul_mem_edgeLine {v : Face → Point} (x u : Point)
    (hu : ∀ i ∈ faces v x, ⟪grad v i, u⟫ = 0) (t : ℝ) :
    x + t • u ∈ edgeLine v (faces v x) := by
  intro i hi
  have h := bary_sub v i (x + t • u) x
  rw [add_sub_cancel_left, real_inner_smul_right, hu i hi, mul_zero,
    mem_faces.mp hi, sub_zero] at h
  exact h

/-- A distance-minimizing point on an affine line has displacement perpendicular to the line. -/
private theorem inner_eq_zero_of_min_distance (x y u : Point)
    (hmin : ∀ t : ℝ, dist x y ≤ dist (x + t • u) y) : ⟪u, y - x⟫ = 0 := by
  by_cases hu : u = 0
  · rw [hu, inner_zero_left]
  let d := y - x
  let a := ⟪u, d⟫
  let b := ‖u‖ ^ 2
  let t := a / b
  have hb : 0 < b := pow_pos (norm_pos_iff.mpr hu) 2
  have htb : t * b = a := div_mul_cancel₀ a hb.ne'
  have hdist : ‖d‖ ≤ ‖d - t • u‖ := by
    have h := hmin t
    rw [dist_comm x y, dist_comm (x + t • u) y, dist_eq_norm, dist_eq_norm,
      show y - (x + t • u) = d - t • u by dsimp only [d]; abel] at h
    exact h
  have hsq := pow_le_pow_left₀ (norm_nonneg d) hdist 2
  have hmul : t ^ 2 * b = t * a := by rw [← htb]; ring
  have hdrop : ‖d - t • u‖ ^ 2 = ‖d‖ ^ 2 - t * a := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm u d, show ‖u‖ ^ 2 = b from rfl, hmul]
    change _ = ‖d‖ ^ 2 - t * ⟪u, d⟫
    ring
  change a = 0
  by_contra ha
  have hpositive : 0 < t * a := by
    dsimp only [t]
    rw [div_mul_eq_mul_div, ← sq]
    exact div_pos (sq_pos_of_ne_zero ha) hb
  linarith only [hsq, hdrop, hpositive]

/-- Opposite edge-line points separated by exactly the width are open-edge
feet of a common perpendicular. -/
theorem opposite_feet {v : Face → Point} (hv : AffineIndependent ℝ v) (hs : Sector v)
    {x y : Point} (hpair : (faces v x).card = 2)
    (hopp : faces v y = (faces v x)ᶜ) (hd : dist x y = width v) : OppositeFeet v x y := by
  have hcomp : faces v x = (faces v y)ᶜ := by rw [hopp, compl_compl]
  have hp : (faces v y).card = 2 := by rw [hopp, Finset.card_compl, Fintype.card_fin, hpair]
  have hmin : ∀ x' ∈ edgeLine v (faces v x), ∀ y' ∈ edgeLine v (faces v y),
      dist x y ≤ dist x' y' := by
    obtain ⟨i, j, hij, hf⟩ := Finset.card_eq_two.mp hpair
    intro x' hx' y' hy'
    rw [hf] at hx'
    rw [hopp, hf] at hy'
    exact hd.trans_le ((width_le_pair v i j hij).trans
      ((pairWidth_isLeast v hv i j hij).2 ⟨x', hx', y', hy', rfl⟩))
  have hx : x ∈ edgeLine v (faces v x) := fun _ hi => mem_faces.mp hi
  have hy : y ∈ edgeLine v (faces v y) := fun _ hi => mem_faces.mp hi
  refine ⟨inside_of_opposite_distance hv hs hp hcomp hd,
    inside_of_opposite_distance hv hs hpair hopp ((dist_comm y x).trans hd),
    hpair, hopp, hd, hmin, ?_, ?_⟩
  · intro u hu
    exact inner_eq_zero_of_min_distance x y u fun t =>
      hmin _ (add_smul_mem_edgeLine x u hu t) y hy
  · intro u hu
    have h := inner_eq_zero_of_min_distance y x u (fun t => by
      rw [dist_comm y x, dist_comm (y + t • u) x]
      exact hmin x hx _ (add_smul_mem_edgeLine y u hu t))
    rw [show y - x = -(x - y) by abel, inner_neg_right, h, neg_zero]

/-- The minimum defining the width is attained by a pair of distinct face labels. -/
private theorem exists_pair_eq_width (v : Face → Point) :
    ∃ i j : Face, i ≠ j ∧ width v = pairWidth v i j := by
  let P (s : ℝ) : Prop := ∃ i j : Face, i ≠ j ∧ s = pairWidth v i j
  have hpair (i j : Face) (hij : i ≠ j) : P (pairWidth v i j) := ⟨i, j, hij, rfl⟩
  have hmin {a b : ℝ} (ha : P a) (hb : P b) : P (min a b) := by
    rcases le_total a b with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  show P (width v)
  exact hmin (hpair 0 1 (by decide)) (hmin (hpair 0 2 (by decide))
    (hmin (hpair 0 3 (by decide)) (hmin (hpair 1 2 (by decide))
      (hmin (hpair 1 3 (by decide)) (hpair 2 3 (by decide))))))

/-- The minimum opposite-edge line separation is attained on open edges in the sector. -/
theorem exists_opposite_feet {v : Face → Point} (hv : AffineIndependent ℝ v) (hs : Sector v) :
    ∃ x y : Point, OppositeFeet v x y := by
  obtain ⟨i, j, hij, hw⟩ := exists_pair_eq_width v
  obtain ⟨x, hx, y, hy, hxy⟩ := (pairWidth_isLeast v hv i j hij).1
  have hvisit : Visits v x [] y := by
    intro k
    by_cases hk : k ∈ ({i, j} : Finset Face)
    · exact Or.inl (mem_faces.mpr (hx k hk))
    · exact Or.inr (Or.inr (mem_faces.mpr (hy k (Finset.mem_compl.mpr hk))))
  obtain ⟨hpair, hopp, hd, _⟩ := fourFacePath_eq hv hs hvisit (hxy.trans hw.symm)
  exact ⟨x, y, opposite_feet hv hs hpair hopp hd⟩

end HearingTetrahedra.FourFacePaths
