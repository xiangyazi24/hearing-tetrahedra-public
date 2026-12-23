import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustBase
import Mathlib.Topology.CompactOpen

/-!
# Rays close to the altitude and to the interior members of the family

The altitude and the members of the family with a parameter between the two tied ends touch the
base once in each period, at an open point. The closed rays of length two that are close to them
have the same property, so they belong to the family.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open ProductEndpoint
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Face → Point}

/-- A coordinate that is positive along a path during a compact time is positive for all close
paths. -/
theorem eventually_pos {Y : Path} {m : Face} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, 0 < bary v m (Y t)) :
    ∀ᶠ y : Path in 𝓝 Y, ∀ t ∈ Icc a b, 0 < bary v m (y t) :=
  ContinuousMap.eventually_mapsTo (U := {x | 0 < bary v m x}) isCompact_Icc
    (isOpen_lt continuous_const (continuous_bary m)) h

/-- The squared distance to a contact point, while only faces through this point can be
touched. -/
theorem RayLaws.dist_contact {L : ℝ} {y : Path} (h : RayLaws v L y) {I : Set Face} {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hI : ∀ k ∈ I, bary v k (y c) = 0)
    (hoff : ∀ t ∈ Ioo a b, y t ∈ offFaces v I) :
    ∀ t ∈ Icc a b, ‖y t - y c‖ ^ 2 = (t - c) ^ 2 := by
  obtain ⟨d, m, h1⟩ := h.radial I (y c) hI a b (hc.1.trans hc.2) hoff
  have h2 := h1 c ⟨hc.1.le, hc.2.le⟩
  rw [sub_self, norm_zero] at h2
  have h3 (t : ℝ) (ht : t ∈ Icc a b) : ‖y t - y c‖ ^ 2 = (t - c) * (t + c + m) := by
    rw [h1 t ht]
    linear_combination -h2
  have h4 : 2 * c + m = 0 := by
    by_contra h5
    rcases lt_or_gt_of_ne h5 with h6 | h6
    · set u := min (b - c) (-(2 * c + m)) / 2 with hu
      have g1 : 0 < min (b - c) (-(2 * c + m)) := lt_min (by linarith [hc.2]) (by linarith)
      have g2 := min_le_left (b - c) (-(2 * c + m))
      have g3 := min_le_right (b - c) (-(2 * c + m))
      have g4 := h3 (c + u) ⟨by linarith [hc.1], by linarith⟩
      have g5 : (c + u - c) * (c + u + c + m) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith [sq_nonneg ‖y (c + u) - y c‖]
    · set u := min (c - a) (2 * c + m) / 2 with hu
      have g1 : 0 < min (c - a) (2 * c + m) := lt_min (by linarith [hc.1]) h6
      have g2 := min_le_left (c - a) (2 * c + m)
      have g3 := min_le_right (c - a) (2 * c + m)
      have g4 := h3 (c - u) ⟨by linarith, by linarith [hc.2]⟩
      have g5 : (c - u - c) * (c - u + c + m) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith [sq_nonneg ‖y (c - u) - y c‖]
  intro t ht
  rw [h3 t ht]
  linear_combination (t - c) * h4

/-- While only one face can be touched it is touched at most once, if the path is off this face at
the end. -/
theorem RayLaws.contact_unique {L : ℝ} {y : Path} (h : RayLaws v L y) {m : Face} {a b c c' : ℝ}
    (hc : c ∈ Ioo a b) (hc' : c' ∈ Ioo a b) (h0 : bary v m (y c) = 0)
    (h0' : bary v m (y c') = 0) (hoff : ∀ t ∈ Ioo a b, ∀ k, k ≠ m → 0 < bary v k (y t))
    (hb : 0 < bary v m (y b)) : c' = c := by
  by_contra hne
  have hoff' : ∀ t ∈ Ioo a b, y t ∈ offFaces v {m} := fun t ht k hk => hoff t ht k hk
  have hab : a < b := hc.1.trans hc.2
  have h1 := h.dist_contact hc (fun k hk => by rw [mem_singleton_iff.mp hk]; exact h0) hoff'
  set e := y c' - y c with he
  have hme : ⟪grad v m, e⟫ = 0 := by rw [he, ← bary_sub, h0, h0', sub_self]
  obtain ⟨d, k, h2⟩ := h.affine {m} e (fun k hk => by rw [mem_singleton_iff.mp hk]; exact hme)
    a b hab hoff'
  have hee : ⟪e, e⟫ = (c' - c) ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    exact h1 c' (Ioo_subset_Icc_self hc')
  have g1 := h2 b ⟨hab.le, le_rfl⟩
  have g2 := h2 c (Ioo_subset_Icc_self hc)
  have g3 := h2 c' (Ioo_subset_Icc_self hc')
  have hcc : c' - c ≠ 0 := sub_ne_zero.mpr hne
  have g4 : k = c' - c := by
    have h3 : ⟪y c' - y c, e⟫ = (c' - c) * k := by
      rw [inner_sub_left, g2, g3]
      ring
    rw [← he, hee] at h3
    exact mul_left_cancel₀ hcc (by linarith)
  have g5 : ⟪y b - y c, e⟫ = (b - c) * (c' - c) := by
    rw [inner_sub_left, g1, g2, g4]
    ring
  have g6 : (c' - c) • (y b - y c) - (b - c) • e = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
      h1 b ⟨hab.le, le_rfl⟩, ← real_inner_self_eq_norm_sq e, hee, real_inner_smul_left,
      real_inner_smul_right, g5, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have g7 : (c' - c) * ⟪grad v m, y b - y c⟫ = 0 := by
    rw [← real_inner_smul_right, sub_eq_zero.mp g6, real_inner_smul_right, hme, mul_zero]
  have g8 := (mul_eq_zero.mp g7).resolve_left hcc
  rw [← bary_sub, h0, sub_zero] at g8
  exact hb.ne' g8

/-- A ray that is off the base outside a short interval touches the base in this interval. -/
theorem RayLaws.exists_contact {y : Path} (h : RayLaws v 2 y) {δ : ℝ} (hδ1 : δ < 1)
    (hfree : ∀ t ∈ Icc δ (2 - δ), 0 < bary v 0 (y t)) :
    0 < bary v 0 (y (-δ)) ∧ ∃ c ∈ Ioo (-δ) δ, bary v 0 (y c) = 0 := by
  obtain ⟨t₀, ht₀⟩ := h.touches 0
  obtain ⟨c, hc, hyc⟩ := h.periodic.exists_mem_Ico two_pos t₀ (-δ)
  rw [hyc] at ht₀
  have hneg : 0 < bary v 0 (y (-δ)) := by
    rw [← h.periodic (-δ)]
    exact hfree _ ⟨by linarith, by linarith⟩
  refine ⟨hneg, c, ⟨lt_of_le_of_ne hc.1 fun h1 => ?_, ?_⟩, ht₀⟩
  · rw [h1] at hneg
    exact hneg.ne' ht₀
  · by_contra! h1
    exact (hfree c ⟨h1, by linarith [hc.2]⟩).ne' ht₀

/-- If the base contact in the short interval is unique, then the ray is off the base between
two successive contacts. -/
theorem RayLaws.free_of_unique {y : Path} (h : RayLaws v 2 y) {δ c : ℝ}
    (hfree : ∀ t ∈ Icc δ (2 - δ), 0 < bary v 0 (y t)) (hc : c ∈ Ioo (-δ) δ)
    (huniq : ∀ t ∈ Icc (-δ) δ, t ≠ c → 0 < bary v 0 (y t)) :
    ∀ t ∈ Ioo c (c + 2), 0 < bary v 0 (y t) := by
  intro t ht
  rcases le_total t δ with h1 | h1
  · exact huniq t ⟨by linarith [ht.1, hc.1], h1⟩ ht.1.ne'
  rcases le_total t (2 - δ) with h2 | h2
  · exact hfree t ⟨h1, h2⟩
  · have h3 := huniq (t - 2) ⟨by linarith, by linarith [ht.2, hc.2]⟩ (by linarith [ht.2])
    rwa [← h.periodic (t - 2), sub_add_cancel] at h3

/-- A ray that is off the base outside a short interval, and in this interval touches at most the
base, has one open base contact in each period. -/
theorem RayLaws.open_base {y : Path} (h : RayLaws v 2 y) {δ : ℝ} (hδ1 : δ < 1)
    (hside : ∀ l : Fin 3, ∀ t ∈ Icc (-δ) δ, 0 < bary v l.succ (y t))
    (hfree : ∀ t ∈ Icc δ (2 - δ), 0 < bary v 0 (y t)) :
    ∃ c, bary v 0 (y c) = 0 ∧ (∀ l : Fin 3, 0 < bary v l.succ (y c)) ∧
      ∀ t ∈ Ioo c (c + 2), 0 < bary v 0 (y t) := by
  obtain ⟨hneg, c, hc, ht₀⟩ := h.exists_contact hδ1 hfree
  refine ⟨c, ht₀, fun l => hside l c (Ioo_subset_Icc_self hc),
    h.free_of_unique hfree hc fun t ht hne => ?_⟩
  rcases ht.1.eq_or_lt with h1 | h1
  · rw [← h1]; exact hneg
  rcases ht.2.eq_or_lt with h2 | h2
  · rw [h2]; exact hfree _ ⟨le_rfl, by linarith⟩
  refine lt_of_le_of_ne (h.inside t 0) fun h3 => hne ?_
  refine h.contact_unique hc ⟨h1, h2⟩ ht₀ h3.symm (fun u hu k hk => ?_)
    (hfree _ ⟨le_rfl, by linarith⟩)
  obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr hk
  exact hside l u (Ioo_subset_Icc_self hu)

namespace ProductChart

variable (G : ProductGeometry v)

/-- The parameters of the family that occur in the chart. -/
def params : Set ℝ :=
  {s | s = 0 ∨ (sqK G = 2 * pairing G ∧ s ∈ Icc (0 : ℝ) 1) ∨
    (sqJ G = 2 * pairing G ∧ s ∈ Icc (-1 : ℝ) 0)}

/-- The pairing does not depend on the order of the planar normals. -/
theorem pairing_swap : pairing G.swapPlanar = pairing G := by
  rw [pairing, pairing, real_inner_comm]
  rfl

/-- The base coordinate along a member with nonnegative parameter. -/
theorem base_member {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : bary v 0 (path G s t) =
    min (foldTime t) (1 - s) +
      (1 - (sqK G - pairing G)) * max 0 (foldTime t - (1 - s)) := by
  have h1 : ⟪drift G, altitudeBaseNormal v⟫ = 0 := by
    rw [G.base_decomposition, inner_add_right, inner_add_right, real_inner_smul_right,
      inner_drift_a, inner_drift_j, inner_drift_k]
    ring
  have h2 : ⟪altitudeNormals v G.k, altitudeBaseNormal v⟫ = sqK G - pairing G := by
    rw [real_inner_comm, inner_nk]
  rw [bary_base, path_apply, add_sub_cancel_left, member, if_pos hs, inner_flight, h1,
    inner_sub_left, h2, inner_nn G]
  ring

/-- The side coordinates at the start of a member with nonnegative parameter. -/
theorem side_start {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    bary v G.i.succ (path G s 0) = G.scale ^ 2 ∧
      bary v G.j.succ (path G s 0) = sqJ G - pairing G + s * pairing G ∧
        bary v G.k.succ (path G s 0) = sqK G - pairing G - s * pairing G := by
  have h0 : foldTime 0 = 0 := foldTime_eq ⟨le_rfl, zero_le_one⟩
  have h1 : path G s 0 - v 0 = altitudeBaseNormal v + s • drift G := by
    rw [path_apply, add_sub_cancel_left, h0, member, if_pos hs.1, flight,
      min_eq_left (by linarith [hs.2]), max_eq_left (by linarith [hs.2])]
    module
  simp only [bary_side, h1, inner_add_left, real_inner_smul_left, inner_nj, inner_nk,
    inner_drift_j, inner_drift_k, G.axial_normal, real_inner_smul_right, inner_na, inner_drift_a]
  refine ⟨by ring, trivial, by ring⟩

/-- The folded time vanishes only at the even integers. -/
theorem foldTime_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2) : 0 < foldTime t := by
  rcases le_total t 1 with h | h
  · rw [foldTime_eq ⟨ht.1.le, h⟩]
    exact ht.1
  · rw [← foldTime_neg, ← foldTime_periodic, foldTime_eq ⟨by linarith [ht.2], by linarith⟩]
    linarith [ht.2]

/-- The second planar square is less than one. -/
theorem sqK_lt_one : sqK G < 1 := by
  have h := coneForm G
  linarith [h.unit, h.A_pos, h.guard_x]

/-- A member with a parameter in the half-open unit interval is off the base between two starts. -/
theorem base_pos {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2) :
    0 < bary v 0 (path G s t) := by
  rw [base_member G hs.1]
  have h1 := lt_min (foldTime_pos ht) (sub_pos.mpr hs.2)
  have h2 : 0 ≤ 1 - (sqK G - pairing G) := by
    linarith [sqK_lt_one G, (coneForm G).X_pos]
  have h3 := mul_nonneg h2 (le_max_left 0 (foldTime t - (1 - s)))
  linarith

/-- Closed rays near a member with nonnegative parameter before the tied end. -/
private theorem eventually_open_nonneg {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∀ᶠ y : Path in 𝓝 (path G s), RayLaws v 2 y →
      ∃ c, ∃ r ∈ params G, shiftPath y c = path G r := by
  have hF := coneForm G
  have hX := hF.X_pos
  have hstart (l : Fin 3) : 0 < bary v l.succ (path G s 0) := by
    obtain ⟨h1, h2, h3⟩ := side_start G ⟨hs.1, hs.2.le⟩
    have h4 : l = G.i ∨ l = G.j ∨ l = G.k := by
      have h1 := G.hij
      have h2 := G.hik
      have h3 := G.hjk
      omega
    rcases h4 with rfl | rfl | rfl
    · rw [h1]
      exact hF.A_pos
    · rw [h2]
      nlinarith [hs.1, hF.guard_x]
    · rw [h3]
      nlinarith [hs.2, hF.guard_y]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l : Fin 3, 0 < bary v l.succ (path G s t) :=
    eventually_all.mpr fun l =>
      ((continuous_bary l.succ).comp (path G s).continuous).continuousAt.eventually
        (lt_mem_nhds (hstart l))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨δ, hδ, hδr, hδ1⟩ : ∃ δ, 0 < δ ∧ δ < r ∧ δ < 1 := by
    refine ⟨min r 1 / 2, half_pos (lt_min hr one_pos), ?_, ?_⟩
    · linarith [lt_min hr one_pos, min_le_left r 1]
    · linarith [lt_min hr one_pos, min_le_right r 1]
  have ev1 : ∀ᶠ y : Path in 𝓝 (path G s), ∀ l : Fin 3, ∀ t ∈ Icc (-δ) δ,
      0 < bary v l.succ (y t) := eventually_all.mpr fun l => eventually_pos fun t ht => by
    refine hball ?_ l
    rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ev2 : ∀ᶠ y : Path in 𝓝 (path G s), ∀ t ∈ Icc δ (2 - δ), 0 < bary v 0 (y t) :=
    eventually_pos fun t ht => base_pos G hs ⟨by linarith [ht.1], by linarith [ht.2]⟩
  filter_upwards [ev1, ev2] with y h1 h2 h
  obtain ⟨c, h3, h4, h5⟩ := h.open_base hδ1 h1 h2
  obtain ⟨r, h6, h7⟩ := mem_of_open_base G (h.shift c)
    (by rw [shiftPath_apply, zero_add]; exact h3)
    (fun l => by rw [shiftPath_apply, zero_add]; exact h4 l)
    fun t ht => by
      rw [shiftPath_apply]
      exact h5 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨c, r, h6.imp_right (Or.imp ?_ ?_), h7⟩
  · exact fun h8 => ⟨h8.1, h8.2.1, h8.2.2.le⟩
  · exact fun h8 => ⟨h8.1, h8.2.1.le, h8.2.2⟩

/-- The parameters of the chart with exchanged planar normals. -/
theorem params_swap {s : ℝ} (hs : s ∈ params G.swapPlanar) : -s ∈ params G := by
  have e1 : sqJ G.swapPlanar = sqK G := rfl
  have e2 : sqK G.swapPlanar = sqJ G := rfl
  simp only [params, mem_ofPred_eq, e1, e2, pairing_swap] at hs ⊢
  rcases hs with h | ⟨h, h1⟩ | ⟨h, h1⟩
  · exact Or.inl (by rw [h, neg_zero])
  · exact Or.inr (Or.inr ⟨h, by linarith [h1.2], by linarith [h1.1]⟩)
  · exact Or.inr (Or.inl ⟨h, by linarith [h1.2], by linarith [h1.1]⟩)

/-- Every closed ray of length two close to the altitude or to a member between the tied ends
belongs to the family, up to a time shift. -/
theorem eventually_open {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ y : Path in 𝓝 (path G s), RayLaws v 2 y →
      ∃ c, ∃ r ∈ params G, shiftPath y c = path G r := by
  rcases le_total 0 s with h | h
  · exact eventually_open_nonneg G ⟨h, hs.2⟩
  · have h1 := eventually_open_nonneg G.swapPlanar (s := -s) ⟨by linarith, by linarith [hs.1]⟩
    rw [path_swap, neg_neg] at h1
    filter_upwards [h1] with y h2 h3
    obtain ⟨c, r, h4, h5⟩ := h2 h3
    exact ⟨c, -r, params_swap G h4, by rw [h5, path_swap]⟩

end ProductChart

end HearingTetrahedra.Wave.OrbitCover
