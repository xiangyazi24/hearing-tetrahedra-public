import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustCarrier

/-! # The altitude family is locally a family of parallel translates

In the product chart the member with parameter `r` starts at the point `r` times the drift away
from the altitude foot on the base. Away from the two hinge parameters the first flight, and near
them the second flight, move by parallel translation in the parameter. This holds also near the
parameter `0`, where the member passes through the vertex: the first flight stays away from it. -/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open ProductEndpoint
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Face → Point} (G : ProductGeometry v)

namespace ProductChart

/-- The drift is not zero. -/
theorem drift_ne_zero : drift G ≠ 0 := by
  intro h
  have h1 := inner_drift_j G
  rw [h, inner_zero_left] at h1
  exact (coneForm G).X_pos.ne h1

/-- The drift is normal to the base normal. -/
theorem inner_drift_base : ⟪drift G, altitudeBaseNormal v⟫ = 0 := by
  rw [G.base_decomposition, inner_add_right, inner_add_right, real_inner_smul_right,
    inner_drift_a, inner_drift_j, inner_drift_k]
  ring

/-- The base normal is a unit vector. -/
theorem inner_base_base (G : ProductGeometry v) :
    ⟪altitudeBaseNormal v, altitudeBaseNormal v⟫ = 1 := by
  conv_lhs => arg 3; rw [G.base_decomposition]
  rw [inner_add_right, inner_add_right, real_inner_smul_right, inner_na, inner_nj, inner_nk]
  have h := (coneForm G).unit
  linear_combination h

/-- At the tie of the second planar normal the reflected drift has the length of the drift. -/
theorem norm_drift_add (hk : sqK G = 2 * pairing G) :
    ‖drift G + altitudeNormals v G.k‖ = ‖drift G‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_add_sq_real, inner_drift_k]
  change _ + sqK G = _
  rw [hk]
  ring

/-- At the tie of the first planar normal the reflected drift has the length of the drift. -/
theorem norm_drift_sub (hj : sqJ G = 2 * pairing G) :
    ‖drift G - altitudeNormals v G.j‖ = ‖drift G‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sub_sq_real, inner_drift_j]
  change _ + sqJ G = _
  rw [hj]
  ring

/-- The first flight of a member. -/
theorem path_first {r u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hr : |r| ≤ 1 - u) :
    path G r u = v 0 + (altitudeBaseNormal v + r • drift G - u • altitudeBaseNormal v) := by
  rw [path_apply, foldTime_eq hu, member]
  have h1 := abs_le.mp hr
  split_ifs with h
  · rw [flight, min_eq_left (by linarith), max_eq_left (by linarith)]
    module
  · rw [flight, min_eq_left (by linarith), max_eq_left (by linarith)]
    module

/-- The second flight of a member with nonnegative parameter. -/
theorem path_second_pos {r u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) (h : 1 - r ≤ u) :
    path G r u = v 0 + ((1 - u) • (altitudeBaseNormal v - altitudeNormals v G.k) +
      r • (drift G + altitudeNormals v G.k)) := by
  rw [path_apply, foldTime_eq hu, member, if_pos hr, flight, min_eq_right h,
    max_eq_right (by linarith)]
  module

/-- The second flight of a member with negative parameter. -/
theorem path_second_neg {r u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hr : r < 0) (h : 1 + r ≤ u) :
    path G r u = v 0 + ((1 - u) • (altitudeBaseNormal v - altitudeNormals v G.j) +
      r • (drift G - altitudeNormals v G.j)) := by
  rw [path_apply, foldTime_eq hu, member, if_neg (not_le.mpr hr), flight,
    min_eq_right (by linarith), max_eq_right (by linarith)]
  module

/-- The axial coordinate of a member is the time left to the vertex. -/
theorem inner_path_axis (r t : ℝ) :
    ⟪path G r t - v 0, G.axis⟫ = (1 - foldTime t) * G.scale := by
  have hn := inner_na G
  have hd := inner_drift_a G
  have hj := G.orthogonal_j
  have hk := G.orthogonal_k
  have hj' : ⟪altitudeNormals v G.j, G.axis⟫ = 0 := by rw [real_inner_comm, hj]
  have hk' : ⟪altitudeNormals v G.k, G.axis⟫ = 0 := by rw [real_inner_comm, hk]
  have hmm : min (foldTime t) (1 - |r|) + max 0 (foldTime t - (1 - |r|)) = foldTime t := by
    rcases le_total (foldTime t) (1 - |r|) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith), add_zero]
    · rw [min_eq_right h, max_eq_right (by linarith)]
      ring
  rw [path_apply, add_sub_cancel_left, member]
  split_ifs with h
  · rw [abs_of_nonneg h] at hmm
    simp only [flight, inner_sub_left, inner_add_left, real_inner_smul_left, hn, hd, hk']
    linear_combination (-G.scale) * hmm
  · rw [abs_of_neg (not_le.mp h)] at hmm
    simp only [flight, inner_sub_left, inner_add_left, real_inner_smul_left, inner_neg_left, hn,
      hd, hj']
    linear_combination (-G.scale) * hmm

/-- Positivity of the barycentric coordinates from the planar and axial heights. -/
theorem bary_pos_of_heights {p : Point} (ha : 0 < ⟪p, G.axis⟫)
    (hj : 0 < ⟪p, altitudeNormals v G.j⟫) (hk : 0 < ⟪p, altitudeNormals v G.k⟫)
    (h0 : ⟪p, altitudeBaseNormal v⟫ < 1) (m : Face) : 0 < bary v m (v 0 + p) := by
  have hc (l : Fin 3) : bary v l.succ (v 0 + p) = ⟪p, altitudeNormals v l⟫ := by
    rw [bary, if_neg (Fin.succ_ne_zero l), zero_add, add_sub_cancel_left, real_inner_comm]
    rfl
  refine Fin.cases ?_ (fun l => ?_) m
  · rw [bary, if_pos rfl, add_sub_cancel_left, real_inner_comm]
    have h1 : ⟪p, grad v 0⟫ = -⟪p, altitudeBaseNormal v⟫ := by
      rw [altitudeBaseNormal, inner_neg_right, neg_neg]
    rw [h1]
    linarith
  · have h3 : l = G.i ∨ l = G.j ∨ l = G.k := by
      have h4 := G.hij
      have h5 := G.hik
      have h6 := G.hjk
      omega
    rw [hc]
    rcases h3 with rfl | rfl | rfl
    · rw [G.axial_normal, real_inner_smul_right]
      exact mul_pos G.scale_pos ha
    · exact hj
    · exact hk

/-- The first flight is in the interior. -/
theorem first_inside {r u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hr : |r| < 1 - u) (m : Face) :
    0 < bary v m (path G r u) := by
  have F := coneForm G
  have hX := F.X_pos
  have gx := F.guard_x
  have gy := F.guard_y
  have h1 := abs_lt.mp hr
  rw [path_first G ⟨hu0.le, hu1.le⟩ hr.le]
  have hj' : ⟪altitudeNormals v G.j, G.axis⟫ = 0 := by rw [real_inner_comm, G.orthogonal_j]
  refine bary_pos_of_heights G ?_ ?_ ?_ ?_ m
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_na, inner_drift_a]
    nlinarith [mul_pos (sub_pos.mpr hu1) G.scale_pos]
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_nj, inner_drift_j]
    nlinarith [mul_pos hX (show 0 < 1 - u + r by linarith [h1.1]),
      mul_nonneg (show 0 ≤ 1 - u by linarith) (show 0 ≤ sqJ G - 2 * pairing G by linarith)]
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_nk, inner_drift_k]
    nlinarith [mul_pos hX (show 0 < 1 - u - r by linarith [h1.2]),
      mul_nonneg (show 0 ≤ 1 - u by linarith) (show 0 ≤ sqK G - 2 * pairing G by linarith)]
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_base_base G,
      inner_drift_base]
    linarith

/-- The second flight near the tie of the second planar normal is in the interior. -/
theorem second_inside_pos (hk : sqK G = 2 * pairing G) {r u : ℝ} (hu0 : 3 / 4 ≤ u)
    (hu1 : u < 1)
    (hr : r ∈ Icc (3 / 8 : ℝ) 1) (m : Face) : 0 < bary v m (path G r u) := by
  have F := coneForm G
  have hX := F.X_pos
  have gx := F.guard_x
  have hA := F.A_pos
  have hun := F.unit
  have hX2 : pairing G ≤ 1 / 2 := by linarith
  have hnj := inner_nj G
  have hnk := inner_nk G
  have hdj := inner_drift_j G
  have hdk := inner_drift_k G
  have hkj := inner_kj G
  have hkk : ⟪altitudeNormals v G.k, altitudeNormals v G.k⟫ = sqK G := inner_kk G
  have hka : ⟪altitudeNormals v G.k, G.axis⟫ = 0 := by rw [real_inner_comm, G.orthogonal_k]
  have hkn : ⟪altitudeNormals v G.k, altitudeBaseNormal v⟫ = sqK G - pairing G := by
    rw [real_inner_comm, hnk]
  rw [path_second_pos G ⟨by linarith [hu0], by linarith [hu1]⟩ (by linarith [hr.1])
    (by linarith [hu0, hr.1])]
  refine bary_pos_of_heights G ?_ ?_ ?_ ?_ m
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_na, inner_drift_a, hka]
    nlinarith [mul_pos (show 0 < 1 - u by linarith [hu1]) G.scale_pos]
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hnj, hdj, hkj]
    nlinarith [mul_pos (show 0 < 1 - u by linarith [hu1]) (show 0 < sqJ G by linarith)]
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hnk, hdk, hkk, hk]
    nlinarith [mul_pos hX (show 0 < r - (1 - u) by linarith [hu0, hr.1])]
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_base_base G,
      inner_drift_base, hkn, hk]
    nlinarith [mul_le_mul_of_nonneg_right hX2 (show 0 ≤ r by linarith [hr.1]), hr.2, hu0,
      mul_nonneg hX.le (show 0 ≤ 1 - u by linarith [hu1])]

/-- The second flight near the tie of the first planar normal is in the interior. -/
theorem second_inside_neg (hj : sqJ G = 2 * pairing G) {r u : ℝ} (hu0 : 3 / 4 ≤ u)
    (hu1 : u < 1)
    (hr : r ∈ Icc (-1 : ℝ) (-(3 / 8))) (m : Face) : 0 < bary v m (path G r u) := by
  have F := coneForm G
  have hX := F.X_pos
  have gy := F.guard_y
  have hA := F.A_pos
  have hun := F.unit
  have hX2 : pairing G ≤ 1 / 2 := by linarith
  have hnj := inner_nj G
  have hnk := inner_nk G
  have hdj := inner_drift_j G
  have hdk := inner_drift_k G
  have hjk := inner_jk G
  have hjj : ⟪altitudeNormals v G.j, altitudeNormals v G.j⟫ = sqJ G := inner_jj G
  have hja : ⟪altitudeNormals v G.j, G.axis⟫ = 0 := by rw [real_inner_comm, G.orthogonal_j]
  have hjn : ⟪altitudeNormals v G.j, altitudeBaseNormal v⟫ = sqJ G - pairing G := by
    rw [real_inner_comm, hnj]
  rw [path_second_neg G ⟨by linarith [hu0], by linarith [hu1]⟩ (by linarith [hr.2])
    (by linarith [hu0, hr.2])]
  refine bary_pos_of_heights G ?_ ?_ ?_ ?_ m
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_na, inner_drift_a, hja]
    nlinarith [mul_pos (show 0 < 1 - u by linarith [hu1]) G.scale_pos]
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hnj, hdj, hjj, hj]
    nlinarith [mul_pos hX (show 0 < -r - (1 - u) by linarith [hu0, hr.2])]
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hnk, hdk, hjk]
    nlinarith [mul_pos (show 0 < 1 - u by linarith [hu1]) (show 0 < sqK G by linarith)]
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_base_base G,
      inner_drift_base, hjn, hj]
    nlinarith [mul_le_mul_of_nonneg_right hX2 (show 0 ≤ -r by linarith [hr.2]), hr.1, hu0,
      mul_nonneg hX.le (show 0 ≤ 1 - u by linarith [hu1])]

/-- **The local straight families.** Around every admissible parameter there is a time window in
which the admissible members nearby are parallel translates of the central one, in the interior. -/
theorem exists_local_translates {r₀ : ℝ} (hr₀ : r₀ ∈ params G) :
    ∃ (a b : ℝ) (e : Point), a < b ∧ ‖e‖ = ‖drift G‖ ∧ ⟪e, path G r₀ b - path G r₀ a⟫ = 0 ∧
      ∀ r ∈ params G, |r - r₀| ≤ 1 / 8 → ∀ u ∈ Icc a b,
        path G r u = path G r₀ u + (r - r₀) • e ∧ ∀ m, 0 < bary v m (path G r u) := by
  have hrange (r : ℝ) (hr : r ∈ params G) : r ∈ Icc (-1 : ℝ) 1 := by
    rcases hr with h | ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]
      exact ⟨by norm_num, zero_le_one⟩
    · exact ⟨by linarith [h.1], h.2⟩
    · exact ⟨h.1, by linarith [h.2]⟩
  have h0 := hrange r₀ hr₀
  by_cases hsmall : |r₀| ≤ 1 / 2
  · have hwin : ∀ r : ℝ, |r - r₀| ≤ 1 / 8 → ∀ u ∈ Icc (1 / 16 : ℝ) (1 / 8), |r| < 1 - u := by
      intro r hr u hu
      have h1 := abs_le.mp hr
      have h2 := abs_le.mp hsmall
      exact abs_lt.mpr ⟨by linarith [hu.2, h1.1, h2.1], by linarith [hu.2, h1.2, h2.2]⟩
    have hself : |r₀ - r₀| ≤ 1 / 8 := by norm_num
    have hu (u : ℝ) (h : u ∈ Icc (1 / 16 : ℝ) (1 / 8)) : u ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [h.1], by linarith [h.2]⟩
    have hform (r : ℝ) (hr : |r - r₀| ≤ 1 / 8) (u : ℝ) (h : u ∈ Icc (1 / 16 : ℝ) (1 / 8)) :=
      path_first G (hu u h) (hwin r hr u h).le
    refine ⟨1 / 16, 1 / 8, drift G, by norm_num, rfl, ?_, fun r _ hr u h => ⟨?_, ?_⟩⟩
    · rw [hform r₀ hself _ ⟨by norm_num, le_rfl⟩, hform r₀ hself _ ⟨le_rfl, by norm_num⟩]
      simp only [inner_sub_right, inner_add_right, real_inner_smul_right, inner_drift_base]
      ring
    · rw [hform r hr u h, hform r₀ hself u h]
      module
    · exact first_inside G (by linarith [h.1]) (by linarith [h.2]) (hwin r hr u h)
  have hu (u : ℝ) (h : u ∈ Icc (3 / 4 : ℝ) (7 / 8)) : u ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [h.1], by linarith [h.2]⟩
  rcases lt_abs.mp (not_le.mp hsmall) with hpos | hneg
  · have hk : sqK G = 2 * pairing G := by
      rcases hr₀ with h | ⟨h, -⟩ | ⟨-, h⟩
      · linarith
      · exact h
      · linarith [h.2]
    have hnear (r : ℝ) (hr : r ∈ params G) (hd : |r - r₀| ≤ 1 / 8) : r ∈ Icc (3 / 8 : ℝ) 1 :=
      ⟨by linarith [(abs_le.mp hd).1], (hrange r hr).2⟩
    have hself : |r₀ - r₀| ≤ 1 / 8 := by norm_num
    have hform (r : ℝ) (hr : r ∈ Icc (3 / 8 : ℝ) 1) (u : ℝ) (h : u ∈ Icc (3 / 4 : ℝ) (7 / 8)) :=
      path_second_pos G (hu u h) (r := r) (by linarith [hr.1]) (by linarith [hr.1, h.1])
    have h00 := hnear r₀ hr₀ hself
    refine ⟨3 / 4, 7 / 8, drift G + altitudeNormals v G.k, by norm_num, norm_drift_add G hk, ?_,
      fun r hr hd u h => ⟨?_, second_inside_pos G hk h.1 (by linarith [h.2]) (hnear r hr hd)⟩⟩
    · rw [hform r₀ h00 _ ⟨by norm_num, le_rfl⟩, hform r₀ h00 _ ⟨le_rfl, by norm_num⟩]
      have hkk : ⟪altitudeNormals v G.k, altitudeNormals v G.k⟫ = sqK G := inner_kk G
      have hkn : ⟪altitudeNormals v G.k, altitudeBaseNormal v⟫ = sqK G - pairing G := by
        rw [real_inner_comm, inner_nk]
      have h1 : ⟪drift G + altitudeNormals v G.k,
          altitudeBaseNormal v - altitudeNormals v G.k⟫ = 0 := by
        simp only [inner_add_left, inner_sub_right, inner_drift_base, inner_drift_k, hkn, hkk]
        ring
      simp only [inner_sub_right, inner_add_right (𝕜 := ℝ) (drift G + _) (v 0),
        inner_add_right (𝕜 := ℝ) (drift G + _) ((1 - _ : ℝ) • _), real_inner_smul_right, h1]
      ring
    · rw [hform r (hnear r hr hd) u h, hform r₀ h00 u h]
      module
  · have hj : sqJ G = 2 * pairing G := by
      rcases hr₀ with h | ⟨-, h⟩ | ⟨h, -⟩
      · linarith
      · linarith [h.1]
      · exact h
    have hnear (r : ℝ) (hr : r ∈ params G) (hd : |r - r₀| ≤ 1 / 8) :
        r ∈ Icc (-1 : ℝ) (-(3 / 8)) :=
      ⟨(hrange r hr).1, by linarith [(abs_le.mp hd).2]⟩
    have hself : |r₀ - r₀| ≤ 1 / 8 := by norm_num
    have hform (r : ℝ) (hr : r ∈ Icc (-1 : ℝ) (-(3 / 8))) (u : ℝ)
        (h : u ∈ Icc (3 / 4 : ℝ) (7 / 8)) :=
      path_second_neg G (hu u h) (r := r) (by linarith [hr.2]) (by linarith [hr.2, h.1])
    have h00 := hnear r₀ hr₀ hself
    refine ⟨3 / 4, 7 / 8, drift G - altitudeNormals v G.j, by norm_num, norm_drift_sub G hj, ?_,
      fun r hr hd u h => ⟨?_, second_inside_neg G hj h.1 (by linarith [h.2]) (hnear r hr hd)⟩⟩
    · rw [hform r₀ h00 _ ⟨by norm_num, le_rfl⟩, hform r₀ h00 _ ⟨le_rfl, by norm_num⟩]
      have hjj : ⟪altitudeNormals v G.j, altitudeNormals v G.j⟫ = sqJ G := inner_jj G
      have hjn : ⟪altitudeNormals v G.j, altitudeBaseNormal v⟫ = sqJ G - pairing G := by
        rw [real_inner_comm, inner_nj]
      have h1 : ⟪drift G - altitudeNormals v G.j,
          altitudeBaseNormal v - altitudeNormals v G.j⟫ = 0 := by
        simp only [inner_sub_left, inner_sub_right, inner_drift_base, inner_drift_j, hjn, hjj]
        ring
      simp only [inner_sub_right, inner_add_right (𝕜 := ℝ) (drift G - _) (v 0),
        inner_add_right (𝕜 := ℝ) (drift G - _) ((1 - _ : ℝ) • _), real_inner_smul_right, h1]
      ring
    · rw [hform r (hnear r hr hd) u h, hform r₀ h00 u h]
      module

end ProductChart

end HearingTetrahedra.Wave.OrbitCover
