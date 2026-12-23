import HearingTetrahedra.Wave.PeriodicTrace.ComponentCoverPolygon
import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustNear

/-!
# The members of the altitude family are periodic rays

Each member of the family of a normalized product chart is a broken line with unit velocities
that are reflected in the faces, at the edges and at the vertex. The reflection law holds at
every time, so the member and all its time shifts are periodic rays.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.CompressedRays
open ProductEndpoint
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover.ProductChart

variable {v : Face → Point} (G : ProductGeometry v)

/-- The reflection law at the opposite time of an even path. -/
theorem reflectsAt_neg {x : ℝ → Point} (hx : ∀ t, x (-t) = x t) {t : ℝ}
    (h : ReflectsAt v x t) : ReflectsAt v x (-t) := by
  obtain ⟨a, b, δ, hδ, hl, hr, ha, hb, htan⟩ := h
  refine ⟨-b, -a, δ, hδ, fun s hs => ?_, fun s hs => ?_, by rwa [norm_neg], by rwa [norm_neg],
    fun w hw => ?_⟩
  · rw [← hx s, hr (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, hx]
    module
  · rw [← hx s, hl (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, hx]
    module
  · rw [hx] at hw
    rw [inner_neg_right, inner_neg_right, htan w hw]

/-- The reflection law for an even path of period two holds at all times if it holds on the unit
interval. -/
theorem reflectsAt_of_unit {x : ℝ → Point} (hx : ∀ t, x (-t) = x t)
    (hp : Function.Periodic x 2) (h : ∀ t ∈ Icc (0 : ℝ) 1, ReflectsAt v x t) (t : ℝ) :
    ReflectsAt v x t := by
  have h1 : ∀ t ∈ Icc (-1 : ℝ) 1, ReflectsAt v x t := by
    intro t ht
    rcases le_total 0 t with h2 | h2
    · exact h t ⟨h2, ht.2⟩
    · rw [← neg_neg t]
      exact reflectsAt_neg hx (h (-t) ⟨by linarith, by linarith [ht.1]⟩)
  have h2 := toIcoMod_mem_Ico (two_pos : (0 : ℝ) < 2) (-1) t
  have h3 : toIcoMod (two_pos : (0 : ℝ) < 2) (-1) t = t + ((-toIcoDiv (two_pos : (0 : ℝ) < 2)
      (-1) t : ℤ) : ℝ) * 2 := by
    rw [toIcoMod, zsmul_eq_mul, Int.cast_neg]
    ring
  refine reflectsAt_of_shift (hp.int_mul (-toIcoDiv (two_pos : (0 : ℝ) < 2) (-1) t)) ?_
  rw [← h3]
  exact h1 _ ⟨h2.1, by linarith [h2.2]⟩

/-- A tangent vector is orthogonal to the normal of each touched face. -/
theorem inner_of_tangent {w x : Point} (hw : w ∈ tangent v x) {m : Face} (hm : bary v m x = 0) :
    ⟪w, grad v m⟫ = 0 := by
  rw [real_inner_comm]
  exact hw m (mem_faces.mpr hm)

section member

variable {G} {s : ℝ}

/-- The first flight of a member. -/
theorem first_flight (hs : 0 ≤ s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h1 : t ≤ 1 - s) :
    path G s t = v 0 + (altitudeBaseNormal v + s • drift G - t • altitudeBaseNormal v) := by
  rw [path_apply, foldTime_eq ht, member, if_pos hs, flight, min_eq_left h1,
    max_eq_left (by linarith), zero_smul, sub_zero]

/-- The second flight of a member. -/
theorem second_flight (hs : 0 ≤ s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h1 : 1 - s ≤ t) :
    path G s t = v 0 + (altitudeBaseNormal v + s • drift G - (1 - s) • altitudeBaseNormal v -
      (t - (1 - s)) • (altitudeBaseNormal v - altitudeNormals v G.k)) := by
  rw [path_apply, foldTime_eq ht, member, if_pos hs, flight, min_eq_right h1,
    max_eq_right (by linarith)]

/-- The coordinates of a member on the unit interval. -/
theorem coordinates (hs : s ∈ Icc (0 : ℝ) 1) (htie : s = 0 ∨ sqK G = 2 * pairing G) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    bary v G.i.succ (path G s t) = G.scale ^ 2 * (1 - t) ∧
      (t ≤ 1 - s → bary v G.j.succ (path G s t) =
        (sqJ G - pairing G) * (1 - t) + s * pairing G ∧
        bary v G.k.succ (path G s t) = (sqK G - pairing G) * (1 - t) - s * pairing G) ∧
      (1 - s ≤ t → bary v G.j.succ (path G s t) = sqJ G * (1 - t) ∧
        bary v G.k.succ (path G s t) = pairing G * (t - (1 - s))) := by
  have hk0 : ⟪altitudeNormals v G.k, G.axis⟫ = 0 := by rw [real_inner_comm, G.orthogonal_k]
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rcases le_total t (1 - s) with h | h
    · rw [first_flight hs.1 ht h, bary_side, add_sub_cancel_left, G.axial_normal]
      simp only [real_inner_smul_right, inner_sub_left, inner_add_left, real_inner_smul_left,
        inner_na, inner_drift_a]
      ring
    · rw [second_flight hs.1 ht h, bary_side, add_sub_cancel_left, G.axial_normal]
      simp only [real_inner_smul_right, inner_sub_left, inner_add_left, real_inner_smul_left,
        inner_na, inner_drift_a, hk0]
      ring
  · rw [first_flight hs.1 ht h, bary_side, bary_side, add_sub_cancel_left]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_nj, inner_nk,
      inner_drift_j, inner_drift_k]
    exact ⟨by ring, by ring⟩
  · rw [second_flight hs.1 ht h, bary_side, bary_side, add_sub_cancel_left]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_nj, inner_nk,
      inner_kj, inner_kk, inner_drift_j, inner_drift_k]
    refine ⟨by ring, ?_⟩
    rcases htie with h1 | h1
    · have h2 : t = 1 := le_antisymm ht.2 (by linarith)
      rw [h1, h2]
      ring
    · rw [h1]
      ring

/-- A member stays in the tetrahedron. -/
theorem member_inside (hs : s ∈ Icc (0 : ℝ) 1) (htie : s = 0 ∨ sqK G = 2 * pairing G) (t : ℝ) :
    Inside v (path G s t) := by
  have hF := coneForm G
  have hX := hF.X_pos
  have hu := foldTime_mem t
  have h0 : path G s t = path G s (foldTime t) := by
    rw [path_apply, path_apply, foldTime_eq hu]
  obtain ⟨h1, h2, h3⟩ := coordinates (G := G) hs htie hu
  intro m
  rcases face_cases G m with rfl | rfl | rfl | rfl
  · rw [base_member G hs.1]
    have h4 : 0 ≤ 1 - (sqK G - pairing G) := by linarith [sqK_lt_one G]
    exact add_nonneg (le_min hu.1 (by linarith [hs.2])) (mul_nonneg h4 (le_max_left _ _))
  · rw [h0, h1]
    exact mul_nonneg (sq_nonneg _) (by linarith [hu.2])
  · rw [h0]
    rcases le_total (foldTime t) (1 - s) with h | h
    · rw [(h2 h).1]
      exact add_nonneg (mul_nonneg (by linarith [hF.guard_x]) (by linarith [hu.2]))
        (mul_nonneg hs.1 hX.le)
    · rw [(h3 h).1]
      exact mul_nonneg (by linarith [hF.guard_x]) (by linarith [hu.2])
  · rw [h0]
    rcases le_total (foldTime t) (1 - s) with h | h
    · rw [(h2 h).2]
      rcases htie with h4 | h4
      · rw [h4, zero_mul, sub_zero]
        exact mul_nonneg (by linarith [hF.guard_y]) (by linarith [hu.2])
      · rw [h4]
        have := mul_nonneg hX.le (sub_nonneg.mpr h)
        linarith
    · rw [(h3 h).2]
      exact mul_nonneg hX.le (by linarith)

/-- The unit velocity of the second flight. -/
theorem norm_second (htie : sqK G = 2 * pairing G) :
    ‖altitudeBaseNormal v - altitudeNormals v G.k‖ = 1 := by
  have h1 : ⟪altitudeBaseNormal v - altitudeNormals v G.k,
      altitudeBaseNormal v - altitudeNormals v G.k⟫ = 1 := by
    simp only [inner_sub_left, inner_sub_right, inner_nn G, inner_kk]
    rw [real_inner_comm, inner_nk]
    linarith
  rw [real_inner_self_eq_norm_sq] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1

/-- The reflection law of a member on the unit interval. -/
theorem reflects_unit (hs : s ∈ Icc (0 : ℝ) 1) (htie : s = 0 ∨ sqK G = 2 * pairing G) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ReflectsAt v (path G s) t := by
  set n := altitudeBaseNormal v with hn
  set F := altitudeBaseNormal v - altitudeNormals v G.k with hF
  have n1 : ‖n‖ = 1 := norm_altitudeBaseNormal G.height
  have heven := path_neg G s
  have hrefl (u : ℝ) : path G s u = path G s (2 - u) := by
    rw [← heven u, ← path_periodic G s (-u)]
    congr 1
    ring
  have hF1 (h : 0 < s) : ‖F‖ = 1 := norm_second (htie.resolve_left h.ne')
  obtain ⟨c1, -, c3⟩ := coordinates (G := G) hs htie ht
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    have b0 : bary v 0 (path G s 0) = 0 := by
      rw [base_member G hs.1, foldTime_eq ⟨le_rfl, zero_le_one⟩,
        min_eq_left (by linarith [hs.2]), max_eq_left (by linarith [hs.2])]
      ring
    have tn (w : Point) (hw : w ∈ tangent v (path G s 0)) : ⟪w, n⟫ = 0 := by
      rw [hn, altitudeBaseNormal, inner_neg_right, inner_of_tangent hw b0, neg_zero]
    rcases hs.2.eq_or_lt with h1 | h1
    · have line (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : path G s u = path G s 0 - u • F := by
        rw [second_flight hs.1 hu (by linarith [hu.1]),
          second_flight hs.1 ⟨le_rfl, zero_le_one⟩ (by linarith)]
        module
      refine ⟨F, -F, 1, one_pos, fun u hu => ?_, fun u hu => ?_, hF1 (by linarith), ?_, ?_⟩
      · rw [← heven u, line (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
        module
      · rw [line u ⟨hu.1, by linarith [hu.2]⟩]
        module
      · rw [norm_neg]
        exact hF1 (by linarith)
      · intro w hw
        have h2 : ⟪w, altitudeNormals v G.k⟫ = 0 := inner_of_tangent hw (by
          rw [(c3 (by linarith)).2, h1]
          ring)
        have h3 : ⟪w, F⟫ = 0 := by
          rw [hF, inner_sub_right, h2, ← hn, tn w hw, sub_zero]
        rw [inner_neg_right, h3, neg_zero]
    · have line (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (1 - s)) : path G s u = path G s 0 - u • n := by
        rw [first_flight hs.1 ⟨hu.1, by linarith [hu.2, hs.1]⟩ hu.2,
          first_flight hs.1 ⟨le_rfl, zero_le_one⟩ (by linarith)]
        module
      refine ⟨n, -n, 1 - s, by linarith, fun u hu => ?_, fun u hu => ?_, n1, ?_, ?_⟩
      · rw [← heven u, line (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
        module
      · rw [line u ⟨hu.1, by linarith [hu.2]⟩]
        module
      · rw [norm_neg, n1]
      · intro w hw
        rw [inner_neg_right, tn w hw, neg_zero]
  rcases ht.2.eq_or_lt with h1 | h1
  · subst h1
    obtain ⟨c4, c5⟩ := c3 (by linarith [hs.1])
    have ti (w : Point) (hw : w ∈ tangent v (path G s 1)) : ⟪w, G.axis⟫ = 0 := by
      have h2 := inner_of_tangent hw (c1.trans (by ring))
      change ⟪w, altitudeNormals v G.i⟫ = 0 at h2
      rw [G.axial_normal, real_inner_smul_right] at h2
      exact (mul_eq_zero.mp h2).resolve_left G.scale_pos.ne'
    have tj (w : Point) (hw : w ∈ tangent v (path G s 1)) : ⟪w, altitudeNormals v G.j⟫ = 0 :=
      inner_of_tangent hw (c4.trans (by ring))
    rcases hs.1.eq_or_lt with h2 | h2
    · have line (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : path G s u = path G s 1 + (1 - u) • n := by
        rw [first_flight hs.1 hu (by linarith [hu.2]),
          first_flight hs.1 ⟨zero_le_one, le_rfl⟩ (by linarith)]
        module
      refine ⟨-n, n, 1, one_pos, fun u hu => ?_, fun u hu => ?_, by rw [norm_neg, n1], n1, ?_⟩
      · rw [line u ⟨by linarith [hu.1], hu.2⟩]
        module
      · rw [hrefl u, line (2 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
        module
      · intro w hw
        have h3 : ⟪w, altitudeNormals v G.k⟫ = 0 := inner_of_tangent hw (by
          rw [c5, ← h2]
          ring)
        have h4 : ⟪w, n⟫ = 0 := by
          rw [hn, G.base_decomposition, inner_add_right, inner_add_right, real_inner_smul_right,
            ti w hw, tj w hw, h3]
          ring
        rw [inner_neg_right, h4, neg_zero]
    · have line (u : ℝ) (hu : u ∈ Icc (1 - s) 1) : path G s u = path G s 1 + (1 - u) • F := by
        rw [second_flight hs.1 ⟨by linarith [hu.1, hs.2], hu.2⟩ hu.1,
          second_flight hs.1 ⟨zero_le_one, le_rfl⟩ (by linarith)]
        module
      refine ⟨-F, F, s, h2, fun u hu => ?_, fun u hu => ?_, by rw [norm_neg, hF1 h2], hF1 h2, ?_⟩
      · rw [line u hu]
        module
      · rw [hrefl u, line (2 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
        module
      · intro w hw
        have h4 : ⟪w, F⟫ = 0 := by
          rw [hF, G.base_decomposition, inner_sub_right, inner_add_right, inner_add_right,
            real_inner_smul_right, ti w hw, tj w hw]
          ring
        rw [inner_neg_right, h4, neg_zero]
  rcases lt_trichotomy t (1 - s) with h2 | h2 | h2
  · refine ⟨-n, -n, min t (1 - s - t), lt_min h0 (by linarith), fun u hu => ?_, fun u hu => ?_,
      by rw [norm_neg, n1], by rw [norm_neg, n1], fun _ _ => rfl⟩
    · have h3 := min_le_left t (1 - s - t)
      rw [first_flight hs.1 ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by linarith [hu.2]),
        first_flight hs.1 ht h2.le]
      module
    · have h3 := min_le_right t (1 - s - t)
      rw [first_flight hs.1 ⟨by linarith [hu.1], by linarith [hu.2, hs.1]⟩ (by linarith [hu.2]),
        first_flight hs.1 ht h2.le]
      module
  · have hs0 : 0 < s := by linarith
    refine ⟨-n, -F, min t s, lt_min h0 hs0, fun u hu => ?_, fun u hu => ?_,
      by rw [norm_neg, n1], by rw [norm_neg, hF1 hs0], fun w hw => ?_⟩
    · have h3 := min_le_left t s
      rw [first_flight hs.1 ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by linarith [hu.2]),
        first_flight hs.1 ht h2.le]
      module
    · have h3 := min_le_right t s
      rw [second_flight hs.1 ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by linarith [hu.1]),
        second_flight hs.1 ht h2.ge]
      module
    · have h4 : ⟪w, altitudeNormals v G.k⟫ = 0 := inner_of_tangent hw (by
        rw [(c3 h2.ge).2, h2]
        ring)
      rw [inner_neg_right, inner_neg_right, hF, inner_sub_right, h4, sub_zero]
  · have hs0 : 0 < s := by linarith
    refine ⟨-F, -F, min (1 - t) (t - (1 - s)), lt_min (by linarith) (by linarith),
      fun u hu => ?_, fun u hu => ?_, by rw [norm_neg, hF1 hs0], by rw [norm_neg, hF1 hs0],
      fun _ _ => rfl⟩
    · have h3 := min_le_right (1 - t) (t - (1 - s))
      rw [second_flight hs.1 ⟨by linarith [hu.1, hs.2], by linarith [hu.2]⟩ (by linarith [hu.1]),
        second_flight hs.1 ht h2.le]
      module
    · have h3 := min_le_left (1 - t) (t - (1 - s))
      rw [second_flight hs.1 ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by linarith [hu.1]),
        second_flight hs.1 ht h2.le]
      module

end member

/-- The reflection law for nonnegative parameters. -/
private theorem reflects_side {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (htie : s = 0 ∨ sqK G = 2 * pairing G) (t : ℝ) :
    Inside v (path G s t) ∧ ReflectsAt v (path G s) t :=
  ⟨member_inside hs htie t, reflectsAt_of_unit (path_neg G s) (path_periodic G s)
    (fun _ hu => reflects_unit hs htie hu) t⟩

/-- **The members of the family are in the tetrahedron and obey the reflection law.** -/
theorem reflects {s : ℝ} (hs : s ∈ params G) (t : ℝ) :
    Inside v (path G s t) ∧ ReflectsAt v (path G s) t := by
  have swapped (h1 : -s ∈ Icc (0 : ℝ) 1) (h2 : -s = 0 ∨ sqJ G = 2 * pairing G) :
      Inside v (path G s t) ∧ ReflectsAt v (path G s) t := by
    have h3 := reflects_side G.swapPlanar h1 (by rwa [pairing_swap]) t
    rwa [path_swap, neg_neg] at h3
  rcases hs with h | ⟨h, h1⟩ | ⟨h, h1⟩
  · exact reflects_side G ⟨h.ge, h.le.trans zero_le_one⟩ (Or.inl h) t
  · exact reflects_side G h1 (Or.inr h) t
  · exact swapped ⟨by linarith [h1.2], by linarith [h1.1]⟩ (Or.inr h)

end HearingTetrahedra.Wave.OrbitCover.ProductChart
