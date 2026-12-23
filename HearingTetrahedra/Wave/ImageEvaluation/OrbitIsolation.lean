import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedSymmetry
import HearingTetrahedra.Wave.ImageEvaluation.LawContinuation
import HearingTetrahedra.Wave.ImageEvaluation.OrbitItinerary

/-!
# Isolated image orbits are isolated among the rays with the image law

Let a closed ray be an isolated axis of a product of images. A ray of the same period that is near
it and follows the image law is unfolded by the same motions, because the group elements of nearby
rays agree. Its unfolded length is the translation length of the motion, so it lies on the axis.
Hence it is a time shift of the given ray.
-/

noncomputable section

open Filter Set
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m q : ℕ} {v : Fin 4 → Point} {L : ℝ}

/-- Points whose images have the distances of the unfolded line are unfolded to a parallel line. -/
theorem unfoldsAlong_of_dist {M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point} {ν : Fin (m + 1) → Point}
    {x x' : Fin (m + 1) → Point} {s : Fin (m + 1) → ℝ} (h : UnfoldsAlong M ν (x, s))
    (hdist : ∀ j, dist (x' j) (M j (x' (j + 1))) = s j) : UnfoldsAlong M ν (x', s) := by
  have hnorm (j) : ‖gapVector M x' j‖ = s j := by
    rw [gapVector, ← dist_eq_norm, dist_comm, hdist]
  have h1 (j) : ⟪ν j, gapVector M x' j⟫ - s j =
      ⟪ν (j + 1), x' (j + 1) - x (j + 1)⟫ - ⟪ν j, x' j - x j⟫ := by
    have h2 : gapVector M x' j = s j • ν j +
        ((M j).linearIsometryEquiv (x' (j + 1) - x (j + 1)) - (x' j - x j)) := by
      have h3 : gapVector M x j = s j • ν j := (h j).2.1
      rw [← h3, gapVector, gapVector, motion_apply (M j) (x' (j + 1)),
        motion_apply (M j) (x (j + 1)), map_sub]
      abel
    rw [h2, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, (h j).1,
      inner_sub_right]
    conv_lhs => rw [← (h j).2.2, LinearIsometryEquiv.inner_map_map, (h j).2.2]
    ring
  have h2 (j) : ⟪ν j, gapVector M x' j⟫ - s j ≤ 0 := by
    have h3 := real_inner_le_norm (ν j) (gapVector M x' j)
    rw [(h j).1, hnorm, one_mul] at h3
    linarith
  have h3 : ∑ j, (⟪ν j, gapVector M x' j⟫ - s j) = 0 := by
    simp only [h1]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) fun j => ⟪ν j, x' j - x j⟫
  have h4 := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => h2 j).mp h3
  refine fun j => ⟨(h j).1, ?_, (h j).2.2⟩
  have h5 : ⟪ν j, gapVector M x' j⟫ = s j := by linarith [h4 j (Finset.mem_univ j)]
  change gapVector M x' j = s j • ν j
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, hnorm, norm_smul,
    (h j).1, real_inner_smul_right, real_inner_comm, h5, mul_one, Real.norm_eq_abs, sq_abs]
  ring

variable {O : DirectedOrbit v L} {a : Fin q → ℝ} {τ : ℕ → ℝ}

/-- A ray that is uniformly close to an isolated image orbit, follows the image law and passes the
plane through the base point at time zero is the orbit. -/
private theorem exists_uniform_radius (hL : 0 < L) (h : PlaceData v O.path L a τ)
    (I : ImageItinerary O a) (hI : I.Adapted) (hiso : I.Isolated) : ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ rays v L, FollowsImageLaw v y → (∀ t, dist (y t) (O.path t) < ε) →
        ⟪y 0 - O.path 0, O.dir⟫ = 0 → y = O.path := by
  classical
  have hdur (j : Fin (q + 2)) : 0 ≤ gapDuration L a j :=
    Fin.cases (gapDuration_pos h.pos h.sum_lt).1.ge
      (fun j => ((gapDuration_pos h.pos h.sum_lt).2 j).le) j
  have h1 (j) : ∃ μ : ℝ, 0 < μ ∧
      Metric.cthickening μ (Metric.closedBall (O.path (placeTime L a j)) (gapDuration L a j)) ⊆
        I.region j :=
    (isCompact_closedBall _ _).exists_cthickening_subset_open (I.isOpen j) (I.reach j)
  have h2 (p : Σ j, (I.group j).Element) : ∃ μ : ℝ, 0 < μ ∧ (p.2 ≠ I.element p.1 →
      μ ≤ |dist (O.path (placeTime L a p.1)) (imageMotion (I.group p.1) (I.place p.1) p.2
        (O.path (placeTime L a (p.1 + 1)))) - gapDuration L a p.1|) := by
    by_cases hp : p.2 = I.element p.1
    · exact ⟨1, one_pos, fun h => absurd hp h⟩
    · exact ⟨_, abs_pos.mpr (sub_ne_zero.mpr fun h => hp (I.unique p.1 _ h)), fun _ => le_rfl⟩
  choose μ₁ hμ₁ h1 using h1
  choose μ₂ hμ₂ h2 using h2
  obtain ⟨ε₁, hε₁, hle₁⟩ := exists_pos_le_all hμ₁
  obtain ⟨ε₂, hε₂, hle₂⟩ := exists_pos_le_all hμ₂
  refine ⟨min ε₁ (ε₂ / 2), by positivity, fun y hy hlaw hclose hzero => ?_⟩
  have hO : PeriodicRay v L O.path := O.mem
  have hy' : PeriodicRay v L y := hy
  have hper := PeriodicRay.periodic hy'
  have hlip := lipschitz_of_periodicRay hO
  have key (j) : dist (y (placeTime L a j)) (I.motion j (y (placeTime L a (j + 1)))) =
      gapDuration L a j := by
    obtain ⟨J, hJ, hmot⟩ := hI j
    obtain ⟨M, hM, hdist⟩ := exists_motion_of_followsImageLaw hy' hlaw (J := J)
      (a := placeTime L a j) (b := placeTime L a j + gapDuration L a j)
      (le_add_of_nonneg_right (hdur j)) fun s hs => by
        rw [← hJ]
        refine h1 j ?_
        refine Metric.mem_cthickening_of_dist_le (y s) (O.path s) _ _ ?_
          (((hclose s).trans_le (min_le_left _ _)).le.trans (hle₁ j))
        have h3 := hlip.dist_le_mul s (placeTime L a j)
        rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])] at h3
        exact Metric.mem_closedBall.mpr (h3.trans (by linarith [hs.2]))
    obtain ⟨γ, rfl⟩ := (hmot M).mp hM
    rw [h.next_place hper, add_sub_cancel_left] at hdist
    have hγ : γ = I.element j := by
      by_contra hne
      have h3 := (hle₂ ⟨j, γ⟩).trans (h2 ⟨j, γ⟩ hne)
      have h4 := (hclose (placeTime L a j)).trans_le (min_le_right _ _)
      have h5 := (hclose (placeTime L a (j + 1))).trans_le (min_le_right _ _)
      rw [← (imageMotion (I.group j) (I.place j) γ).dist_map] at h5
      have h6 := dist_triangle4 (O.path (placeTime L a j)) (y (placeTime L a j))
        (imageMotion (I.group j) (I.place j) γ (y (placeTime L a (j + 1))))
        (imageMotion (I.group j) (I.place j) γ (O.path (placeTime L a (j + 1))))
      have h7 := dist_triangle4 (y (placeTime L a j)) (O.path (placeTime L a j))
        (imageMotion (I.group j) (I.place j) γ (O.path (placeTime L a (j + 1))))
        (imageMotion (I.group j) (I.place j) γ (y (placeTime L a (j + 1))))
      rw [hdist, dist_comm (O.path _) (y _)] at h6
      rw [hdist, dist_comm (imageMotion (I.group j) (I.place j) γ (O.path _))] at h7
      dsimp only at h3
      rcases le_abs.mp h3 with h8 | h8 <;> linarith
    rw [hγ] at hdist
    exact hdist
  have hunf := unfoldsAlong_of_dist (x' := fun j => y (placeTime L a j)) I.unfoldsAlong key
  obtain ⟨σ, hσ, hσ1⟩ := mem_line_of_unfoldsAlong hiso hunf I.unfoldsAlong
  have h0 : σ 0 = 0 := by
    have h3 : y 0 = O.path 0 + σ 0 • O.dir := by
      have := hσ 0
      rwa [I.dir_zero] at this
    rw [h3, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      O.norm_dir] at hzero
    linarith
  have hall (j) : y (placeTime L a j) = O.path (placeTime L a j) := by
    have h3 := shift_sub_le (A := 0) hσ1 (fun j => by simp) j
    rw [h0, mul_zero, sub_zero] at h3
    have h4 := hσ j
    rw [abs_nonpos_iff.mp h3, zero_smul, add_zero] at h4
    exact h4
  exact h.eq_of_places hO hL hy' (hall 0) fun l => hall l.succ.succ

/-- Uniform closeness on one period is an open condition. -/
theorem eventually_dist_lt (y : Path) (hy : Function.Periodic y L) (hL : 0 < L) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ y' : Path in 𝓝 y, Function.Periodic y' L → ∀ t, dist (y' t) (y t) < ε := by
  have h1 := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (tendsto_id (x := 𝓝 y))) (Icc 0 L) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h1 ε hε] with y' h2 hy' t
  have e1 : (⌊t / L⌋ : ℝ) ≤ t / L := Int.floor_le _
  have e2 : t / L < ⌊t / L⌋ + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hL] at e1
  rw [div_lt_iff₀ hL] at e2
  have h3 := h2 (t - ⌊t / L⌋ * L) ⟨by linarith, by linarith⟩
  rw [show t = t - ⌊t / L⌋ * L + ⌊t / L⌋ * L by ring, hy'.int_mul, hy.int_mul, dist_comm]
  exact h3

/-- Time shifts of a ray with the image law follow the image law. -/
theorem FollowsImageLaw.timeShift {y : Path} (h : FollowsImageLaw v y) (c : ℝ) :
    FollowsImageLaw v (timeShift y c) := by
  intro t
  obtain ⟨M, hM, δ, hδ, h1⟩ := h (t + c)
  refine ⟨M, hM, δ, hδ, fun s hs u hu => ?_⟩
  have h2 := h1 (s + c) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (u + c)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [timeShift_apply, timeShift_apply, h2]
  ring

/-- **Isolated image orbits.** The rays near an isolated image orbit that follow the image law are
its time shifts. -/
theorem eventually_mem_shifts (hL : 0 < L) (h : PlaceData v O.path L a τ)
    (I : ImageItinerary O a) (hI : I.Adapted) (hiso : I.Isolated) :
    ∀ᶠ y in 𝓝 O.path, y ∈ rays v L → FollowsImageLaw v y → y ∈ range (timeShift O.path) := by
  obtain ⟨ε, hε, hmain⟩ := exists_uniform_radius hL h I hI hiso
  have hO : PeriodicRay v L O.path := O.mem
  have hr := O.radius_pos
  let r := min (ε / 4) (O.radius / 2)
  have hr0 : 0 < r := by positivity
  have hrε : r ≤ ε / 4 := min_le_left _ _
  have hrr : r ≤ O.radius / 2 := min_le_right _ _
  filter_upwards [eventually_dist_lt O.path (PeriodicRay.periodic hO) hL hr0] with y hclose hy hlaw
  have hy' : PeriodicRay v L y := hy
  have hclose := hclose (PeriodicRay.periodic hy')
  let f (t : ℝ) : ℝ := ⟪y t - O.path 0, O.dir⟫
  have hf : Continuous f := (y.continuous.sub continuous_const).inner continuous_const
  have hval (t : ℝ) (ht : |t| ≤ r) : |f t - t| ≤ r := by
    have h1 : f t - t = ⟪y t - O.path t, O.dir⟫ := by
      change ⟪y t - O.path 0, O.dir⟫ - t = _
      rw [O.straight t (by linarith), ← sub_sub, inner_sub_left (y t - O.path 0),
        real_inner_smul_left, real_inner_self_eq_norm_sq, O.norm_dir]
      ring
    rw [h1]
    have h2 := abs_real_inner_le_norm (y t - O.path t) O.dir
    rw [O.norm_dir, mul_one, ← dist_eq_norm] at h2
    exact h2.trans (hclose t).le
  have h1 : (0 : ℝ) ∈ Icc (f (-r)) (f r) := by
    have h2 := abs_le.mp (hval (-r) (by rw [abs_neg, abs_of_pos hr0]))
    have h3 := abs_le.mp (hval r (by rw [abs_of_pos hr0]))
    exact ⟨by linarith [h2.2], by linarith [h3.1]⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (by linarith : -r ≤ r) hf.continuousOn h1
  have h2 : timeShift y c = O.path := by
    refine hmain _ ((periodicRayTimeSymmetry v L y hy').1 c) (hlaw.timeShift c) (fun t => ?_) ?_
    · have h3 := (lipschitz_of_periodicRay hy').dist_le_mul (t + c) t
      rw [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_cancel_left] at h3
      have h4 := dist_triangle (y (t + c)) (y t) (O.path t)
      have h5 := abs_le.mpr hc
      rw [timeShift_apply]
      linarith [hclose t]
    · rw [timeShift_apply, zero_add]
      exact hfc
  refine ⟨-c, ?_⟩
  rw [← h2, timeShift_timeShift]
  ext1 t
  rw [timeShift_apply]
  congr 1
  ring

end HearingTetrahedra.Wave.ImageEvaluation
