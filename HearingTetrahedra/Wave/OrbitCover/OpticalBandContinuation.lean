import HearingTetrahedra.Wave.ImageEvaluation.LawContinuation

/-! # Continuation of the image law with a fixed direction

A ray with the image law which stays off the faces outside `J` is unfolded by products of the
mirrors of `J` onto the straight line with the direction it has at the start. The germ of a ray
is restated here from `ImageEvaluation/LawContinuation.lean`, where it is private. -/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped Topology RealInnerProductSpace ContDiff

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ} {y : Path}

/-- A point whose distances to two points add up to their distance divides the segment in the
ratio of these distances. -/
private theorem smul_sub_eq_of_dist {p x q : Point} {α β : ℝ} (hβ : 0 < β) (hα : 0 ≤ α)
    (h1 : dist p x ≤ α) (h2 : dist x q ≤ β) (h : dist p q = α + β) :
    β • (x - p) = α • (q - x) := by
  have h3 := dist_triangle p x q
  have e1 : dist p x = α := by linarith
  have e2 : dist x q = β := by linarith
  have hc : 0 < α + β := by linarith
  have h4 : x = AffineMap.lineMap p q (α / (α + β)) := by
    refine eq_lineMap_of_dist_eq_mul_of_dist_eq_mul ?_ ?_
    · rw [h, div_mul_cancel₀ _ hc.ne', e1]
    · rw [h, sub_mul, div_mul_cancel₀ _ hc.ne', e2]
      ring
  rw [AffineMap.lineMap_apply_module'] at h4
  have h5 : (α + β) • (x - p) = α • (q - p) := by
    conv_lhs => rw [h4]
    rw [add_sub_cancel_right, smul_smul, mul_div_cancel₀ _ hc.ne']
  linear_combination (norm := module) h5

/-- The straight germ of a ray that follows the image law: the ray comes straight along `e`, and
a product of mirrors continues it along `e`. -/
private theorem exists_germ (hy : PeriodicRay v L y) (hlaw : FollowsImageLaw v y) (t : ℝ) :
    ∃ M ∈ contactGroup v (contactFaces v (y t)), ∃ e : Point, ‖e‖ = 1 ∧ ∃ δ : ℝ, 0 < δ ∧
      M (y t) = y t ∧ (∀ s ∈ Icc (t - δ) t, y s = y t + (s - t) • e) ∧
      ∀ u ∈ Icc t (t + δ), M (y u) = y t + (u - t) • e := by
  obtain ⟨M, hM, δ, hδ, h⟩ := hlaw t
  have hlip (a b : ℝ) : dist (y a) (y b) ≤ |a - b| := by
    have h1 := (lipschitz_of_periodicRay hy).dist_le_mul a b
    rwa [NNReal.coe_one, one_mul, Real.dist_eq] at h1
  have hfix : M (y t) = y t := by
    refine (eq_of_forall_dist_le fun ε hε => ?_).symm
    obtain ⟨d, hd, hdδ, hdε⟩ : ∃ d : ℝ, 0 < d ∧ d < δ ∧ 4 * d ≤ ε :=
      ⟨min (δ / 2) (ε / 4), by positivity,
        (min_le_left _ _).trans_lt (by linarith), by linarith [min_le_right (δ / 2) (ε / 4)]⟩
    have h1 := h (t - d) ⟨by linarith, by linarith⟩ (t + d) ⟨by linarith, by linarith⟩
    have h2 := hlip t (t - d)
    have h3 := hlip (t + d) t
    rw [show t - (t - d) = d by ring, abs_of_pos hd] at h2
    rw [show t + d - t = d by ring, abs_of_pos hd] at h3
    have h4 := dist_triangle4 (y t) (y (t - d)) (M (y (t + d))) (M (y t))
    rw [M.dist_map] at h4
    linarith
  -- the collinearity across the time `t`
  have key (s u : ℝ) (hs : s ∈ Ioo (t - δ) t) (hu : u ∈ Ioo t (t + δ)) :
      (u - t) • (y t - y s) = (t - s) • (M (y u) - y t) := by
    refine smul_sub_eq_of_dist (by linarith [hu.1]) (by linarith [hs.2]) ?_ ?_ ?_
    · have h1 := hlip s t
      rwa [abs_of_nonpos (by linarith [hs.2]), neg_sub] at h1
    · have h1 := hlip t u
      rw [abs_of_nonpos (by linarith [hu.1]), neg_sub] at h1
      rwa [← M.dist_map, hfix] at h1
    · rw [h s hs u hu]
      ring
  obtain ⟨d, hd, hdδ⟩ : ∃ d : ℝ, 0 < d ∧ 2 * d = δ := ⟨δ / 2, by positivity, by ring⟩
  have hu0 : t + d ∈ Ioo t (t + δ) := ⟨by linarith, by linarith⟩
  have hs0 : t - d ∈ Ioo (t - δ) t := ⟨by linarith, by linarith⟩
  let e : Point := d⁻¹ • (M (y (t + d)) - y t)
  have hleft (s : ℝ) (hs : s ∈ Ioo (t - δ) t) : y t - y s = (t - s) • e := by
    have h1 := key s (t + d) hs hu0
    rw [show t + d - t = d by ring] at h1
    calc y t - y s = d⁻¹ • d • (y t - y s) := by rw [inv_smul_smul₀ hd.ne']
      _ = (t - s) • e := by rw [h1, smul_comm]
  have hnorm : ‖e‖ = 1 := by
    have h1 := h (t - d) hs0 (t + d) hu0
    have h2 := hlip (t - d) t
    have h3 : dist (y t) (M (y (t + d))) ≤ d := by
      have h4 := hlip t (t + d)
      rw [abs_of_nonpos (by linarith), neg_sub, add_sub_cancel_left] at h4
      rwa [← M.dist_map, hfix] at h4
    have h5 := dist_triangle (y (t - d)) (y t) (M (y (t + d)))
    rw [abs_of_nonpos (by linarith), neg_sub, sub_sub_cancel] at h2
    have h6 : dist (y t) (M (y (t + d))) = d := by linarith
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hd.le, ← dist_eq_norm, dist_comm, h6,
      inv_mul_cancel₀ hd.ne']
  refine ⟨M, hM, e, hnorm, d, hd, hfix, fun s hs => ?_, fun u hu => ?_⟩
  · rcases hs.2.eq_or_lt with rfl | hst
    · simp
    have h1 := hleft s ⟨by linarith [hs.1], hst⟩
    linear_combination (norm := module) -h1
  · rcases hu.1.eq_or_lt with rfl | htu
    · simp [hfix]
    have h1 := key (t - d) u hs0 ⟨htu, by linarith [hu.2]⟩
    rw [hleft _ hs0, show t - (t - d) = d by ring, smul_comm] at h1
    have h2 : (u - t) • e = M (y u) - y t := by
      have h3 := congrArg (fun z => d⁻¹ • z) h1
      simpa only [inv_smul_smul₀ hd.ne'] using h3
    rw [h2]
    abel

/-- A ray with the image law arrives at every time along a straight segment of unit speed. -/
theorem exists_left_germ (hy : PeriodicRay v L y) (hlaw : FollowsImageLaw v y) (t : ℝ) :
    ∃ p : Point, ‖p‖ = 1 ∧ ∃ ε > 0, ∀ s ∈ Icc (t - ε) t, y s = y t + (s - t) • p := by
  obtain ⟨-, -, p, hp, δ, hδ, -, hleft, -⟩ := exists_germ hy hlaw t
  exact ⟨p, hp, δ, hδ, hleft⟩

/-- **Continuation with a fixed direction.** If the ray arrives at time `a` with direction `p`
and at time `b` with direction `q`, one product `M` of the mirrors of `J` carries `y b` to
`y a + (b - a) • p` and turns `q` into `p`. -/
theorem exists_straight_motion (hy : PeriodicRay v L y) (hlaw : FollowsImageLaw v y)
    {J : Finset Face} {a b : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Icc a b, y s ∈ offFaces v J)
    {p : Point} {η : ℝ} (hη : 0 < η) (hp : ∀ s ∈ Icc (a - η) a, y s = y a + (s - a) • p) :
    ∃ M ∈ contactGroup v J, M (y b) = y a + (b - a) • p ∧
      ∀ (q : Point) (η' : ℝ), 0 < η' → (∀ s ∈ Icc (b - η') b, y s = y b + (s - b) • q) →
        M.linearIsometryEquiv q = p := by
  choose N hN e he δ hδ hfix hleft hright using exists_germ hy hlaw
  have hNJ (t : ℝ) (ht : t ∈ Icc a b) : N t ∈ contactGroup v J := by
    refine contactGroup_mono v (fun k hk => ?_) (hN t)
    by_contra hkJ
    have h1 := h t ht k hkJ
    rw [contactFaces, Finset.mem_filter] at hk
    exact h1.ne' hk.2
  have hea : e a = p := by
    have h1 := hleft a (max (a - η) (a - δ a)) ⟨le_max_right _ _,
      max_le (by linarith) (by linarith [hδ a])⟩
    have hlt : max (a - η) (a - δ a) < a := max_lt (by linarith) (by linarith [hδ a])
    have h2 := hp (max (a - η) (a - δ a)) ⟨le_max_left _ _, hlt.le⟩
    exact smul_right_injective Point (sub_ne_zero.mpr hlt.ne) (add_left_cancel (h1.symm.trans h2))
  let P : ℝ → Prop := fun t => ∃ M ∈ contactGroup v J,
    M (y t) = y a + (t - a) • p ∧ M.linearIsometryEquiv (e t) = p
  -- the property continues to the right
  have hstep (t : ℝ) (ht : t ∈ Icc a b) (hP : P t) (u : ℝ) (hu : u ∈ Icc t (t + δ t)) : P u := by
    obtain ⟨M, hM, hMt, hMe⟩ := hP
    rcases hu.1.eq_or_lt with rfl | htu
    · exact ⟨M, hM, hMt, hMe⟩
    have hdir : (N t).linearIsometryEquiv (e u) = e t := by
      obtain ⟨s, hs1, hsu, hst⟩ : ∃ s, u - δ u ≤ s ∧ s < u ∧ t ≤ s :=
        ⟨max (u - δ u) ((t + u) / 2), le_max_left _ _,
          max_lt (by linarith [hδ u]) (by linarith),
          le_trans (by linarith) (le_max_right _ _)⟩
      have h1 := hright t s ⟨hst, by linarith [hu.2]⟩
      have h2 := hright t u hu
      rw [hleft u s ⟨hs1, hsu.le⟩] at h1
      have h3 := (N t).map_vadd (y u) ((s - u) • e u)
      simp only [vadd_eq_add, map_smul] at h3
      rw [add_comm (y u), h3, h2] at h1
      have h4 : (s - u) • (N t).linearIsometryEquiv (e u) = (s - u) • e t := by
        linear_combination (norm := module) h1
      exact smul_right_injective Point (sub_ne_zero.mpr hsu.ne) h4
    refine ⟨M * N t, mul_mem hM (hNJ t ht), ?_, ?_⟩
    · change M (N t (y u)) = y a + (u - a) • p
      rw [hright t u hu, add_comm (y t)]
      have h3 := M.map_vadd (y t) ((u - t) • e t)
      simp only [vadd_eq_add, map_smul] at h3
      rw [h3, hMt, hMe]
      module
    · change M.linearIsometryEquiv ((N t).linearIsometryEquiv (e u)) = p
      rw [hdir, hMe]
  -- the property passes to the limit from the left
  have hall (t : ℝ) (ht : t ∈ Icc a b) : P t := by
    by_contra hPt
    let S : Set ℝ := {t | t ∈ Icc a b ∧ ¬ P t}
    have hS : S.Nonempty := ⟨t, ht, hPt⟩
    have hbdd : BddBelow S := ⟨a, fun s hs => hs.1.1⟩
    let T := sInf S
    have haT : a ≤ T := le_csInf hS fun s hs => hs.1.1
    have hTb : T ≤ b := (csInf_le hbdd (show t ∈ S from ⟨ht, hPt⟩)).trans ht.2
    have hbefore (s : ℝ) (hs : a ≤ s) (hsT : s < T) : P s := by
      by_contra h1
      exact absurd (csInf_le hbdd (show s ∈ S from ⟨⟨hs, hsT.le.trans hTb⟩, h1⟩))
        (not_le.mpr hsT)
    have hPT : P T := by
      rcases haT.eq_or_lt with h1 | h1
      · refine ⟨1, one_mem _, ?_, ?_⟩
        · rw [← h1, sub_self, zero_smul, add_zero]
          rfl
        · rw [← h1]
          exact hea
      obtain ⟨s, hs1, hs2, hsT⟩ : ∃ s, a ≤ s ∧ T - δ T / 2 ≤ s ∧ s < T :=
        ⟨max a (T - δ T / 2), le_max_left _ _, le_max_right _ _,
          max_lt h1 (by linarith [hδ T])⟩
      obtain ⟨M, hM, hMs, hMe⟩ := hbefore s hs1 hsT
      have hys : y s = y T + (s - T) • e T := hleft T s ⟨by linarith [hδ T], hsT.le⟩
      have hdir : e s = e T := by
        obtain ⟨r, hr1, hr2, hrs⟩ : ∃ r, s - δ s ≤ r ∧ T - δ T ≤ r ∧ r < s :=
          ⟨max (s - δ s) (s - δ T / 2), le_max_left _ _,
            le_trans (by linarith) (le_max_right _ _),
            max_lt (by linarith [hδ s]) (by linarith [hδ T])⟩
        have h2 := hleft s r ⟨hr1, hrs.le⟩
        rw [hleft T r ⟨hr2, by linarith⟩, hys] at h2
        have h3 : (r - s) • e s = (r - s) • e T := by
          linear_combination (norm := module) -h2
        exact smul_right_injective Point (sub_ne_zero.mpr hrs.ne) h3
      refine ⟨M, hM, ?_, by rw [← hdir]; exact hMe⟩
      have h2 : y T = y s + (T - s) • e T := by
        rw [hys]
        module
      have h3 := M.map_vadd (y s) ((T - s) • e T)
      simp only [vadd_eq_add, map_smul] at h3
      rw [h2, add_comm (y s), h3, hMs, ← hdir, hMe]
      module
    obtain ⟨s, hsS, hs⟩ := exists_lt_of_csInf_lt hS (show sInf S < T + δ T by
      change T < T + δ T
      linarith [hδ T])
    exact hsS.2 (hstep T ⟨haT, hTb⟩ hPT s ⟨csInf_le hbdd hsS, hs.le⟩)
  obtain ⟨M, hM, hMb, hMe⟩ := hall b ⟨hab, le_rfl⟩
  refine ⟨M, hM, hMb, fun q η' hη' hq => ?_⟩
  have h1 := hleft b (max (b - η') (b - δ b)) ⟨le_max_right _ _,
    max_le (by linarith) (by linarith [hδ b])⟩
  have hlt : max (b - η') (b - δ b) < b := max_lt (by linarith) (by linarith [hδ b])
  have h2 := hq (max (b - η') (b - δ b)) ⟨le_max_left _ _, hlt.le⟩
  have h3 : e b = q :=
    smul_right_injective Point (sub_ne_zero.mpr hlt.ne) (add_left_cancel (h1.symm.trans h2))
  rw [← h3]
  exact hMe

end HearingTetrahedra.Wave.OrbitCover
