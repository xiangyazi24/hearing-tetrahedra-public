import HearingTetrahedra.Wave.OrbitCover.OpticalBandContinuation
import HearingTetrahedra.Wave.OrbitCover.OpticalBandTwoSided
import HearingTetrahedra.Wave.OrbitCover.FaceContact

/-! # The rays near an unfolded ray unfold along the same data

The middle of `nearbyRaysUnfold`, stated without the displacement vector. -/

noncomputable section

open Set Filter
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths
open HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ} {n : ℕ} {τ : ℕ → ℝ} {d : ℕ → Point}
  {M : ℕ → Point ≃ᵃⁱ[ℝ] Point} {c : ℕ → Point}

/-- A ray with the image law is straight as long as it stays inside. -/
private theorem straight_inside {z : Path} (hz : PeriodicRay v L z) (hlaw : FollowsImageLaw v z)
    {t η : ℝ} (hη : 0 < η) (hin : ∀ s ∈ Icc (t - η) (t + η), ∀ k, 0 < bary v k (z s)) :
    ∃ p : Point, ‖p‖ = 1 ∧ ∀ s ∈ Icc (t - η) (t + η), z s = z t + (s - t) • p := by
  have hoff : ∀ s ∈ Icc (t - η) (t + η), z s ∈ offFaces v (∅ : Finset Face) :=
    fun s hs k _ => hin s hs k
  obtain ⟨p, hp1, ε, hε, hp⟩ := exists_left_germ hz hlaw (t - η)
  have hline : ∀ s ∈ Icc (t - η) (t + η), z s = z (t - η) + (s - (t - η)) • p := by
    intro s hs
    obtain ⟨N, hN, h1, -⟩ := exists_straight_motion hz hlaw hs.1
      (fun u hu => hoff u ⟨hu.1, hu.2.trans hs.2⟩) hε hp
    have h2 : N = 1 := by
      have h3 : contactGroup v ∅ = ⊥ := by simp [contactGroup]
      rw [h3, Subgroup.mem_bot] at hN
      exact hN
    rw [h2] at h1
    exact h1
  refine ⟨p, hp1, fun s hs => ?_⟩
  rw [hline s hs, hline t ⟨by linarith, by linarith⟩]
  module

private theorem eventually_close (y : Path) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : Path in 𝓝 y, ∀ s ∈ Icc a b, dist (z s) (y s) < ε := by
  have h : Tendsto (fun z : Path => z) (𝓝 y) (𝓝 y) := tendsto_id
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn] at h
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h _ (isCompact_Icc (a := a) (b := b))) ε hε]
    with z hz s hs
  rw [dist_comm]
  exact hz s hs

private theorem fold_inside (hv : AffineIndependent ℝ v) {x₀ : Point} (hch : HasChart v x₀)
    (hin : ∀ k, 0 ≤ bary v k x₀) {z : Point} (hz : ∀ k, 0 ≤ bary v k z) :
    fold v x₀ z = z := by
  obtain ⟨I, U, e, hc⟩ := hch
  exact fold_eq hv hc hin (z := z) (M := 1) (one_mem _) (fun k _ => hz k)

private theorem motion_sub (N : Point ≃ᵃⁱ[ℝ] Point) (a b : Point) :
    N a - N b = N.linearIsometryEquiv (a - b) := (N.map_vsub a b).symm

/-- **The rays near an unfolded ray** which follow the image law unfold, after the shift to the
normal start, along the same data. -/
theorem eventually_unfolding_near (hv : AffineIndependent ℝ v) {y : Path}
    (h : Unfolding v y L n τ d M c)
    (hopen : ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L → FollowsImageLaw v z) :
    ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L →
      Unfolding v (timeShift z (-⟪z 0 - y 0, d 0⟫)) L n τ d M c := by
  have hL := h.pos
  have hn := h.count
  have hτn : τ n = L := by
    have h1 := h.time_period 0
    rwa [zero_add, h.zero, zero_add] at h1
  have hτmono : StrictMono τ := strictMono_nat_of_lt_succ h.mono
  obtain ⟨ρ, hr⟩ := h.exists_room y.continuous
  -- a common margin in time
  obtain ⟨η, hη, hηρ, hηp⟩ : ∃ η > 0, η < ρ ∧ ∀ j < n, η ≤ τ (j + 1) - τ j := by
    have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, η < ρ ∧ ∀ j ∈ Finset.range n, η ≤ τ (j + 1) - τ j := by
      refine Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.radius)) ?_
      refine (Finset.eventually_all _).mpr fun j _ => ?_
      exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (sub_pos.mpr (h.mono j)))
    obtain ⟨η, h2, h3⟩ := (h1.and (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
    exact ⟨η, h3, h2.1, fun j hj => h2.2 j (Finset.mem_range.mpr hj)⟩
  -- times near a start are interior for paths close to `y`
  have hnear (z : Path) (hz : ∀ s ∈ Icc (-η) (L + η), dist (z s) (y s) < ρ)
      (hy : LipschitzWith 1 y) (j : ℕ) (hj : j ≤ n) (s : ℝ) (hs : s ∈ Icc (τ j - η) (τ j + η))
      (hs' : s ∈ Icc (-η) (L + η)) : ∀ k, 0 < bary v k (z s) := by
    refine hr.start j hj _ ?_
    have h1 := hy.dist_le_mul s (τ j)
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    have h2 : |s - τ j| ≤ η := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    calc dist (z s) (y (τ j)) ≤ dist (z s) (y s) + dist (y s) (y (τ j)) := dist_triangle _ _ _
      _ < ρ + ρ := add_lt_add_of_lt_of_le (hz s hs') (h1.trans (h2.trans hηρ.le))
      _ = 2 * ρ := by ring
  -- `y` is a periodic ray with the image law, hence Lipschitz
  have hyray : PeriodicRay v L y ∧ FollowsImageLaw v y := by
    obtain ⟨ρ', hρ', Y, hY, -⟩ := h.exists_displaced hv y.continuous
    have h0 := hY 0 (by simpa using hρ') (map_zero _)
    have h1 : Y 0 = y := by
      ext1 s
      have h2 := h0.2.2.2.2 s
      rw [norm_zero] at h2
      exact dist_le_zero.mp h2
    rw [h1] at h0
    exact ⟨h0.1, h0.2.1⟩
  have hylip := lipschitz_of_periodicRay hyray.1
  have hτ0 (j : ℕ) : 0 ≤ τ j := h.zero ▸ hτmono.monotone (Nat.zero_le j)
  have hτL (j : ℕ) (hj : j ≤ n) : τ j ≤ L := hτn ▸ hτmono.monotone hj
  -- the directions of a nearby path
  set P : Path → ℕ → Point := fun z j => η⁻¹ • (z (τ j + η) - z (τ j)) with hP
  have hev (t : ℝ) : Continuous fun z : Path => z t := continuous_eval_const t
  have hPc (j : ℕ) : Continuous fun z : Path => P z j :=
    ((hev (τ j + η)).sub (hev (τ j))).const_smul η⁻¹
  have hPper (z : Path) (hz : Function.Periodic z L) (j : ℕ) : P z (j + n) = P z j := by
    simp only [hP]
    rw [h.time_period, show τ j + L + η = τ j + η + L by ring, hz, hz]
  have hPy (j : ℕ) (hj : j < n) : P y j = d j := by
    have h1 := (h.piece j (τ j + η) ⟨by linarith, by linarith [hηp j hj]⟩).1
    have h2 := hnear y (fun s _ => by rw [dist_self]; exact hr.radius) hylip j hj.le (τ j + η)
      ⟨by linarith, le_rfl⟩ ⟨by linarith [hτ0 j], by linarith [hτL j hj.le]⟩
    -- the fold of an interior point
    have h3 : y (τ j + η) = y (τ j) + η • d j := by
      have h4 := hr.start j hj.le (y (τ j) + η • d j) (by
        rw [dist_self_add_left, norm_smul, h.norm, mul_one, Real.norm_of_nonneg hη.le]
        linarith [hr.radius])
      rw [h1, add_sub_cancel_left, fold_inside hv (h.chart j) (h.center j) fun k => (h4 k).le]
    simp only [hP]
    rw [h3, add_sub_cancel_left, inv_smul_smul₀ hη.ne']
  -- the motions of a nearby path are those of `y`
  have hmot (j : ℕ) (hj : j < n) : ∀ᶠ z : Path in 𝓝 y,
      ∀ N ∈ contactGroup v (contactFaces v (c j)),
        N (z (τ (j + 1))) = z (τ j) + (τ (j + 1) - τ j) • P z j → N = M j := by
    obtain ⟨I, U, f, hc⟩ := h.chart j
    have hfin := finite_contactGroup hc
    have h1 : ∀ᶠ z : Path in 𝓝 y, ∀ N ∈ (contactGroup v (contactFaces v (c j)) : Set _),
        N (z (τ (j + 1))) = z (τ j) + (τ (j + 1) - τ j) • P z j → N = M j := by
      refine (hfin.eventually_all).mpr fun N hN => ?_
      by_cases hNM : N = M j
      · exact Eventually.of_forall fun _ _ => hNM
      have hcont : Continuous fun z : Path =>
          dist (N (z (τ (j + 1)))) (z (τ j) + (τ (j + 1) - τ j) • P z j) :=
        (N.continuous.comp (hev _)).dist ((hev _).add ((hPc j).const_smul (τ (j + 1) - τ j)))
      have h2 : dist (N (y (τ (j + 1)))) (y (τ j) + (τ (j + 1) - τ j) • P y j) ≠ 0 := by
        rw [hPy j hj, ← h.join j]
        intro h3
        have h4 := dist_eq_zero.mp h3
        have hx := h.inside (j + 1)
        have h5 : (M j)⁻¹ * N = 1 := by
          have h6 : ((M j)⁻¹ * N) (y (τ (j + 1))) = y (τ (j + 1)) := by
            change (M j).symm (N (y (τ (j + 1)))) = _
            rw [h4, (M j).symm_apply_apply]
          exact motion_eq_one hv hc (h.center j) (mul_mem (inv_mem (h.motion j)) hN)
            (z := y (τ (j + 1))) (fun k _ => hx k) (by rw [h6]; exact fun k _ => hx k)
        exact hNM (inv_mul_eq_one.mp h5).symm
      filter_upwards [hcont.continuousAt.eventually_ne h2] with z hz hzeq
      exact absurd (dist_eq_zero.mpr hzeq) hz
    exact h1
  -- the conclusion for the nearby rays
  have hθc : Continuous fun z : Path => -⟪z 0 - y 0, d 0⟫ :=
    (((hev 0).sub continuous_const).inner continuous_const).neg
  have hθ0 : -⟪y 0 - y 0, d 0⟫ = 0 := by rw [sub_self, inner_zero_left, neg_zero]
  have hθev : ∀ᶠ z : Path in 𝓝 y, |(-⟪z 0 - y 0, d 0⟫)| < η := by
    have h1 := (hθc.abs.tendsto y)
    rw [hθ0, abs_zero] at h1
    exact (tendsto_order.mp h1).2 η hη
  have hmotall : ∀ᶠ z : Path in 𝓝 y, ∀ j ∈ Finset.range n,
      ∀ N ∈ contactGroup v (contactFaces v (c j)),
        N (z (τ (j + 1))) = z (τ j) + (τ (j + 1) - τ j) • P z j → N = M j :=
    (Finset.eventually_all _).mpr fun j hj => hmot j (Finset.mem_range.mp hj)
  filter_upwards [eventually_close y (-η) (L + η) hr.radius, hmotall, hθev,
    hopen] with z hz hzm hzθ hzlaw hzr
  have hlaw := hzlaw hzr
  have hzr' : PeriodicRay v L z := hzr
  have hper := PeriodicRay.periodic hzr'
  have hz0 : ∀ s k, 0 ≤ bary v k (z s) := fun s k => PeriodicRay.inside hzr' s k
  -- properties which repeat after `n` pieces
  have hrepeat (Q : ℕ → Prop) (hQ : ∀ j, Q (j + n) ↔ Q j) (h1 : ∀ j < n, Q j) : ∀ j, Q j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases lt_or_ge j n with hj | hj
      · exact h1 j hj
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
        exact (hQ m).mpr (ih m (by omega))
  have hτ1 (j : ℕ) : τ (j + n + 1) = τ (j + 1) + L := by
    rw [show j + n + 1 = j + 1 + n by omega, h.time_period]
  -- the straight starts
  have hstart : ∀ j, ‖P z j‖ = 1 ∧ ∀ s ∈ Icc (τ j - η) (τ j + η),
      z s = z (τ j) + (s - τ j) • P z j ∧ ∀ k, 0 < bary v k (z s) := by
    refine hrepeat _ (fun j => ?_) (fun j hj => ?_)
    · rw [hPper z hper, h.time_period]
      refine and_congr_right fun _ => ⟨fun H s hs => ?_, fun H s hs => ?_⟩
      · have h1 := H (s + L) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rwa [hper, hper, add_sub_add_right_eq_sub] at h1
      · have h1 := H (s - L) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [hper.sub_eq, sub_sub, add_comm L] at h1
        rw [hper]
        exact h1
    have hin : ∀ s ∈ Icc (τ j - η) (τ j + η), ∀ k, 0 < bary v k (z s) := fun s hs =>
      hnear z hz hylip j hj.le s hs ⟨by linarith [hs.1, hτ0 j], by linarith [hs.2, hτL j hj.le]⟩
    obtain ⟨p, hp1, hp⟩ := straight_inside hzr' hlaw hη hin
    have hpP : P z j = p := by
      simp only [hP]
      rw [hp (τ j + η) ⟨by linarith, le_rfl⟩, add_sub_cancel_left, add_sub_cancel_left,
        inv_smul_smul₀ hη.ne']
    rw [hpP]
    exact ⟨hp1, fun s hs => ⟨hp s hs, hin s hs⟩⟩
  -- the pieces
  have hpieces : ∀ j,
      M j (z (τ (j + 1))) = z (τ j) + (τ (j + 1) - τ j) • P z j ∧
      (M j).linearIsometryEquiv (P z (j + 1)) = P z j ∧
      ∀ s ∈ Icc (τ j - η) (τ (j + 1) + η),
        z s = fold v (c j) (z (τ j) + (s - τ j) • P z j) ∧
          ∀ k, k ∉ contactFaces v (c j) → 0 < bary v k (z s) := by
    refine hrepeat _ (fun j => ?_) (fun j hj => ?_)
    · rw [h.motion_period, h.center_period, hPper z hper, show j + n + 1 = j + 1 + n by omega,
        hPper z hper, h.time_period, h.time_period, hper, hper,
        show τ (j + 1) + L - (τ j + L) = τ (j + 1) - τ j by ring]
      refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun H s hs => ?_, fun H s hs => ?_⟩
      · have h1 := H (s + L) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rwa [hper, add_sub_add_right_eq_sub] at h1
      · have h1 := H (s - L) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [hper.sub_eq, sub_sub, add_comm L] at h1
        exact h1
    have hjn : j + 1 ≤ n := hj
    have hηj := hηp j hj
    have hoff : ∀ s ∈ Icc (τ j) (τ (j + 1) + η), z s ∈ offFaces v (contactFaces v (c j)) := by
      intro s hs k hk
      rcases le_or_gt s (τ (j + 1)) with hs1 | hs1
      · refine hr.away j hj.le s ⟨hs.1, hs1⟩ _ (hz s ?_).le k hk
        exact ⟨by linarith [hs.1, hτ0 j], by linarith [hτL _ hjn]⟩
      · exact hnear z hz hylip (j + 1) hjn s ⟨by linarith, hs.2⟩
          ⟨by linarith [hτ0 (j + 1)], by linarith [hs.2, hτL _ hjn]⟩ k
    have hgerm : ∀ s ∈ Icc (τ j - η) (τ j), z s = z (τ j) + (s - τ j) • P z j := fun s hs =>
      ((hstart j).2 s ⟨hs.1, by linarith [hs.2]⟩).1
    obtain ⟨N, hN, hNb, hNq⟩ := exists_straight_motion hzr' hlaw (h.mono j).le
      (fun s hs => hoff s ⟨hs.1, by linarith [hs.2]⟩) hη hgerm
    have hNM : N = M j := hzm j (Finset.mem_range.mpr hj) N hN hNb
    refine ⟨hNM ▸ hNb, ?_, fun s hs => ?_⟩
    · rw [← hNM]
      exact hNq _ η hη fun s hs => ((hstart (j + 1)).2 s ⟨hs.1, by linarith [hs.2]⟩).1
    rcases le_or_gt (τ j) s with hjs | hjs
    · have hoffs := hoff s ⟨hjs, hs.2⟩
      refine ⟨?_, hoffs⟩
      obtain ⟨N', hN', hN'b, -⟩ := exists_straight_motion hzr' hlaw hjs
        (fun u hu => hoff u ⟨hu.1, hu.2.trans hs.2⟩) hη hgerm
      obtain ⟨I, U, f, hc⟩ := h.chart j
      rw [← hN'b, fold_motion hv hc (h.center j) hN', fold_inside hv (h.chart j) (h.center j)
        (hz0 s)]
    · have h1 := (hstart j).2 s ⟨hs.1, by linarith⟩
      refine ⟨?_, fun k _ => h1.2 k⟩
      rw [← h1.1, fold_inside hv (h.chart j) (h.center j) (hz0 s)]
  -- the direction is that of `y`
  have hZ : Unfolding v z L n τ (P z) M c :=
    { count := h.count
      zero := h.zero
      mono := h.mono
      time_period := h.time_period
      dir_period := hPper z hper
      motion_period := h.motion_period
      center_period := h.center_period
      chart := h.chart
      center := h.center
      motion := h.motion
      norm := fun j => (hstart j).1
      turn := fun j => (hpieces j).2.1
      join := fun j => (hpieces j).1
      inside := fun j => ((hstart j).2 (τ j) ⟨by linarith, by linarith⟩).2
      piece := fun j s hs =>
        (hpieces j).2.2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      periodic := hper }
  have hdn : d n = d 0 := by simpa using h.dir_period 0
  have hHd : (holonomy M n).linearIsometryEquiv (d 0) = d 0 := by
    conv_lhs => rw [← hdn]
    exact h.holonomy_dir n
  have hP0 : P z 0 = d 0 := by
    have h1 := hZ.holonomy_return
    have h2 := h.holonomy_return
    have h3 := congrArg (fun x => ⟪x, d 0⟫) (motion_sub (holonomy M n) (z 0) (y 0))
    have h4 : ⟪(holonomy M n).linearIsometryEquiv (z 0 - y 0), d 0⟫ = ⟪z 0 - y 0, d 0⟫ := by
      conv_lhs => rw [← hHd]
      exact LinearIsometryEquiv.inner_map_map _ _ _
    simp only [h1, h2] at h3
    rw [h4] at h3
    have h5 : L * ⟪P z 0, d 0⟫ = L * 1 := by
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, h.norm, one_pow] at h3
      linarith
    exact (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (hstart 0).1 (h.norm 0)).mp
      (mul_left_cancel₀ hL.ne' h5)
  have hPd : ∀ j, P z j = d j := by
    intro j
    induction j with
    | zero => exact hP0
    | succ j ih =>
      apply (M j).linearIsometryEquiv.injective
      rw [(hpieces j).2.1, h.turn, ih]
  -- shift to a normal start
  set θ := -⟪z 0 - y 0, d 0⟫ with hθ
  have hθmem (j : ℕ) : τ j + θ ∈ Icc (τ j - η) (τ j + η) :=
    ⟨by linarith [(abs_lt.mp hzθ).1], by linarith [(abs_lt.mp hzθ).2]⟩
  have hshift (j : ℕ) : timeShift z θ (τ j) = z (τ j) + θ • d j := by
    change z (τ j + θ) = _
    rw [((hstart j).2 _ (hθmem j)).1, add_sub_cancel_left, hPd]
  have hwindow (j : ℕ) (s : ℝ) (hs : s ∈ Icc (τ j) (τ (j + 1))) :
      s + θ ∈ Icc (τ j - η) (τ (j + 1) + η) :=
    ⟨by linarith [hs.1, (abs_lt.mp hzθ).1], by linarith [hs.2, (abs_lt.mp hzθ).2]⟩
  have hZ' : Unfolding v (timeShift z θ) L n τ d M c :=
    { count := h.count
      zero := h.zero
      mono := h.mono
      time_period := h.time_period
      dir_period := h.dir_period
      motion_period := h.motion_period
      center_period := h.center_period
      chart := h.chart
      center := h.center
      motion := h.motion
      norm := h.norm
      turn := h.turn
      join := fun j => by
        rw [hshift, hshift, motion_add, map_smul, h.turn, (hpieces j).1, hPd]
        abel
      inside := fun j => ((hstart j).2 _ (hθmem j)).2
      piece := fun j s hs => by
        have h1 := (hpieces j).2.2 _ (hwindow j s hs)
        refine ⟨?_, h1.2⟩
        change z (s + θ) = _
        rw [h1.1, hshift, hPd]
        congr 1
        module
      periodic := fun s => by
        change z (s + L + θ) = z (s + θ)
        rw [add_right_comm, hper] }
  exact hZ'

end HearingTetrahedra.Wave.OrbitCover
