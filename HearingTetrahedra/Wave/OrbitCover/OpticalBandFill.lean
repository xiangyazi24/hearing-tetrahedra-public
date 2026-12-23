import HearingTetrahedra.Wave.OrbitCover.OpticalBandContinuation
import HearingTetrahedra.Wave.OrbitCover.OpticalBandTwoSided
import HearingTetrahedra.Wave.OrbitCover.FaceContact
import HearingTetrahedra.Wave.ImageEvaluation.ImageLawTurns

/-! # The rays near a member of the displaced family

If the rays near an unfolded ray follow the image law, they unfold along the same data, after a
small time shift. The motions are identified by the interior points at the two ends of each
piece, and the direction by the return over one period. -/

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

/-- **The rays near an unfolded ray** which follow the image law unfold along the same data. -/
theorem nearbyRaysUnfold (hv : AffineIndependent ℝ v) {y : Path} {e : Point}
    (h : Unfolding v y L n τ d M c) (he : ‖e‖ = 1) (horth : ⟪e, d 0⟫ = 0)
    (hspan : ∀ w, (holonomy M n).linearIsometryEquiv w = w → ⟪w, d 0⟫ = 0 → ∃ b : ℝ, w = b • e)
    (hopen : ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L → FollowsImageLaw v z) :
    NearbyRaysUnfold v L n τ d M c y e := by
  have hL := h.pos
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.mp hopen
  obtain ⟨σ, hσ, Y, hY, -⟩ := h.exists_displaced hv y.continuous
  have hnorm (b : ℝ) : ‖b • e‖ = |b| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  -- members with a small displacement are in the open set
  have hmem : ∃ r > 0, r ≤ σ ∧ ∀ (b : ℝ), |b| < r →
      (holonomy M n).linearIsometryEquiv (b • e) = b • e → Y (b • e) ∈ W := by
    have hcont : Tendsto (fun b : Ioo (-σ) σ => Y (b.1 • e))
        (comap (Subtype.val) (𝓝 0 ⊓ 𝓟 {b | (holonomy M n).linearIsometryEquiv (b • e) = b • e}))
        (𝓝 y) := by
      rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
      intro K _
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
      have h1 : ∀ᶠ b : ℝ in 𝓝 0 ⊓ 𝓟 {b | (holonomy M n).linearIsometryEquiv (b • e) = b • e},
          |b| < ε ∧ (holonomy M n).linearIsometryEquiv (b • e) = b • e := by
        refine Filter.Eventually.and (mem_inf_of_left ?_) (mem_inf_of_right (mem_principal_self _))
        have h2 := Metric.ball_mem_nhds (0:ℝ) hε
        filter_upwards [h2] with b hb
        rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hb
      filter_upwards [h1.comap Subtype.val] with b hb s _
      have h3 := (hY (b.1 • e) (by rw [hnorm]; exact abs_lt.mpr b.2) hb.2).2.2.2.2 s
      rw [hnorm] at h3
      rw [dist_comm]
      exact h3.trans_lt hb.1
    obtain ⟨t, ht, hsub⟩ := mem_comap.mp (hcont (hWo.mem_nhds hyW))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_inf_principal.mp ht)
    refine ⟨min r σ, lt_min hr hσ, min_le_right _ _, fun b hb hfix => ?_⟩
    have hbσ : b ∈ Ioo (-σ) σ := abs_lt.mp (hb.trans_le (min_le_right _ _))
    refine hsub (a := ⟨b, hbσ⟩) (hball ?_ hfix)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hb.trans_le (min_le_left _ _)
  obtain ⟨r, hr0, hrσ, hrW⟩ := hmem
  refine ⟨r, hr0, fun y' h' b hbr hb0 ε hε => ?_⟩
  have hfixb : (holonomy M n).linearIsometryEquiv (b • e) = b • e := by
    have h1 : b • e = y' 0 - y 0 := by rw [hb0, add_sub_cancel_left]
    rw [h1, ← motion_sub, h'.holonomy_return, h.holonomy_return]
    abel
  have hyY := hY (b • e) (by rw [hnorm]; exact hbr.trans_le hrσ) hfixb
  have hy'Y : (y' : ℝ → Point) = Y (b • e) :=
    unfolding_unique hv h' hyY.2.2.1 (by rw [hyY.2.2.2.1, hb0])
  have hy'eq : y' = Y (b • e) := DFunLike.coe_injective hy'Y
  have hopeny' : ∀ᶠ z : Path in 𝓝 y', z ∈ rays v L → FollowsImageLaw v z := by
    refine eventually_of_mem (hWo.mem_nhds ?_) hW
    rw [hy'eq]
    exact hrW b hbr hfixb

  have hn := h.count
  have hτn : τ n = L := by
    have h1 := h.time_period 0
    rwa [zero_add, h.zero, zero_add] at h1
  have hτmono : StrictMono τ := strictMono_nat_of_lt_succ h.mono
  obtain ⟨ρ, hr⟩ := h'.exists_room y'.continuous
  -- a common margin in time
  obtain ⟨η, hη, hηρ, hηp⟩ : ∃ η > 0, η < ρ ∧ ∀ j < n, η ≤ τ (j + 1) - τ j := by
    have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, η < ρ ∧ ∀ j ∈ Finset.range n, η ≤ τ (j + 1) - τ j := by
      refine Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.radius)) ?_
      refine (Finset.eventually_all _).mpr fun j _ => ?_
      exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (sub_pos.mpr (h.mono j)))
    obtain ⟨η, h2, h3⟩ := (h1.and (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
    exact ⟨η, h3, h2.1, fun j hj => h2.2 j (Finset.mem_range.mpr hj)⟩
  -- times near a start are interior for paths close to `y'`
  have hnear (z : Path) (hz : ∀ s ∈ Icc (-η) (L + η), dist (z s) (y' s) < ρ)
      (hy' : LipschitzWith 1 y') (j : ℕ) (hj : j ≤ n) (s : ℝ) (hs : s ∈ Icc (τ j - η) (τ j + η))
      (hs' : s ∈ Icc (-η) (L + η)) : ∀ k, 0 < bary v k (z s) := by
    refine hr.start j hj _ ?_
    have h1 := hy'.dist_le_mul s (τ j)
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    have h2 : |s - τ j| ≤ η := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    calc dist (z s) (y' (τ j)) ≤ dist (z s) (y' s) + dist (y' s) (y' (τ j)) := dist_triangle _ _ _
      _ < ρ + ρ := add_lt_add_of_lt_of_le (hz s hs') (h1.trans (h2.trans hηρ.le))
      _ = 2 * ρ := by ring
  -- `y'` is a periodic ray with the image law, hence Lipschitz
  have hy'ray : PeriodicRay v L y' ∧ FollowsImageLaw v y' := by
    rw [hy'eq]
    exact ⟨hyY.1, hyY.2.1⟩
  have hy'lip := lipschitz_of_periodicRay hy'ray.1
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
  have hPy' (j : ℕ) (hj : j < n) : P y' j = d j := by
    have h1 := (h'.piece j (τ j + η) ⟨by linarith, by linarith [hηp j hj]⟩).1
    have h2 := hnear y' (fun s _ => by rw [dist_self]; exact hr.radius) hy'lip j hj.le (τ j + η)
      ⟨by linarith, le_rfl⟩ ⟨by linarith [hτ0 j], by linarith [hτL j hj.le]⟩
    -- the fold of an interior point
    have h3 : y' (τ j + η) = y' (τ j) + η • d j := by
      have h4 := hr.start j hj.le (y' (τ j) + η • d j) (by
        rw [dist_self_add_left, norm_smul, h.norm, mul_one, Real.norm_of_nonneg hη.le]
        linarith [hr.radius])
      rw [h1, add_sub_cancel_left, fold_inside hv (h'.chart j) (h'.center j) fun k => (h4 k).le]
    simp only [hP]
    rw [h3, add_sub_cancel_left, inv_smul_smul₀ hη.ne']
  -- the motions of a nearby path are those of `y'`
  have hmot (j : ℕ) (hj : j < n) : ∀ᶠ z : Path in 𝓝 y',
      ∀ N ∈ contactGroup v (contactFaces v (c j)),
        N (z (τ (j + 1))) = z (τ j) + (τ (j + 1) - τ j) • P z j → N = M j := by
    obtain ⟨I, U, f, hc⟩ := h.chart j
    have hfin := finite_contactGroup hc
    have h1 : ∀ᶠ z : Path in 𝓝 y', ∀ N ∈ (contactGroup v (contactFaces v (c j)) : Set _),
        N (z (τ (j + 1))) = z (τ j) + (τ (j + 1) - τ j) • P z j → N = M j := by
      refine (hfin.eventually_all).mpr fun N hN => ?_
      by_cases hNM : N = M j
      · exact Eventually.of_forall fun _ _ => hNM
      have hcont : Continuous fun z : Path =>
          dist (N (z (τ (j + 1)))) (z (τ j) + (τ (j + 1) - τ j) • P z j) :=
        (N.continuous.comp (hev _)).dist ((hev _).add ((hPc j).const_smul (τ (j + 1) - τ j)))
      have h2 : dist (N (y' (τ (j + 1)))) (y' (τ j) + (τ (j + 1) - τ j) • P y' j) ≠ 0 := by
        rw [hPy' j hj, ← h'.join j]
        intro h3
        have h4 := dist_eq_zero.mp h3
        have hx := h'.inside (j + 1)
        have h5 : (M j)⁻¹ * N = 1 := by
          have h6 : ((M j)⁻¹ * N) (y' (τ (j + 1))) = y' (τ (j + 1)) := by
            change (M j).symm (N (y' (τ (j + 1)))) = _
            rw [h4, (M j).symm_apply_apply]
          exact motion_eq_one hv hc (h.center j) (mul_mem (inv_mem (h.motion j)) hN)
            (z := y' (τ (j + 1))) (fun k _ => hx k) (by rw [h6]; exact fun k _ => hx k)
        exact hNM (inv_mul_eq_one.mp h5).symm
      filter_upwards [hcont.continuousAt.eventually_ne h2] with z hz hzeq
      exact absurd (dist_eq_zero.mpr hzeq) hz
    exact h1
  -- the conclusion for the nearby rays
  have hθc : Continuous fun z : Path => -⟪z 0 - y 0, d 0⟫ :=
    (((hev 0).sub continuous_const).inner continuous_const).neg
  have hθ0 : -⟪y' 0 - y 0, d 0⟫ = 0 := by
    rw [hb0, add_sub_cancel_left, real_inner_smul_left, horth, mul_zero, neg_zero]
  have hb'c : Continuous fun z : Path => ⟪z 0 + (-⟪z 0 - y 0, d 0⟫) • d 0 - y 0, e⟫ :=
    (((hev 0).add (hθc.smul continuous_const)).sub continuous_const).inner continuous_const
  have hb'0 : ⟪y' 0 + (-⟪y' 0 - y 0, d 0⟫) • d 0 - y 0, e⟫ = b := by
    rw [hθ0, zero_smul, add_zero, hb0, add_sub_cancel_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hθev : ∀ᶠ z : Path in 𝓝 y', |(-⟪z 0 - y 0, d 0⟫)| < η := by
    have h1 := (hθc.abs.tendsto y')
    rw [hθ0, abs_zero] at h1
    exact (tendsto_order.mp h1).2 η hη
  have hbev : ∀ᶠ z : Path in 𝓝 y',
      |⟪z 0 + (-⟪z 0 - y 0, d 0⟫) • d 0 - y 0, e⟫ - b| < ε := by
    have h1 := (hb'c.tendsto y')
    rw [hb'0] at h1
    have h2 := Metric.tendsto_nhds.mp h1 ε hε
    simpa only [Real.dist_eq] using h2
  have hmotall : ∀ᶠ z : Path in 𝓝 y', ∀ j ∈ Finset.range n,
      ∀ N ∈ contactGroup v (contactFaces v (c j)),
        N (z (τ (j + 1))) = z (τ j) + (τ (j + 1) - τ j) • P z j → N = M j :=
    (Finset.eventually_all _).mpr fun j hj => hmot j (Finset.mem_range.mp hj)
  filter_upwards [eventually_close y' (-η) (L + η) hr.radius, hmotall, hθev, hbev,
    hopeny'] with z hz hzm hzθ hzb hzlaw hzr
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
      hnear z hz hy'lip j hj.le s hs ⟨by linarith [hs.1, hτ0 j], by linarith [hs.2, hτL j hj.le]⟩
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
      · exact hnear z hz hy'lip (j + 1) hjn s ⟨by linarith, hs.2⟩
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
  -- the direction is that of `y'`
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
    have h2 := h'.holonomy_return
    have h3 := congrArg (fun x => ⟪x, d 0⟫) (motion_sub (holonomy M n) (z 0) (y' 0))
    have h4 : ⟪(holonomy M n).linearIsometryEquiv (z 0 - y' 0), d 0⟫ = ⟪z 0 - y' 0, d 0⟫ := by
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
  have h0 : timeShift z θ 0 = z 0 + θ • d 0 := by
    have h1 := hshift 0
    rwa [h.zero] at h1
  -- the start is a displacement along `e`
  have hfix : (holonomy M n).linearIsometryEquiv (timeShift z θ 0 - y 0) =
      timeShift z θ 0 - y 0 := by
    rw [← motion_sub, hZ'.holonomy_return, h.holonomy_return]
    abel
  have hnormal : ⟪timeShift z θ 0 - y 0, d 0⟫ = 0 := by
    rw [h0, add_sub_right_comm, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      h.norm, one_pow, mul_one, hθ, add_neg_cancel]
  obtain ⟨b', hb'⟩ := hspan _ hfix hnormal
  refine ⟨θ, b', ?_, hZ', ?_⟩
  · have h1 : b' = ⟪z 0 + θ • d 0 - y 0, e⟫ := by
      rw [← h0, hb', real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    rw [h1]
    exact hzb
  · rw [← hb']
    abel

/-- **The two sided chart at a member which visits no vertex.** The data of the unfolding come
from `exists_unfolding`; the openness of the image law from `ImageLawTurns`. -/
theorem exists_bandChart_of_followsImageLaw (hv : AffineIndependent ℝ v) (hs : WaveShape v)
    (hL : 0 < L) (hle : (L : WithTop ℝ) ≤ firstActive v) {y : Path} {e : Point}
    (h : Unfolding v y L n τ d M c) (hlaw : FollowsImageLaw v y)
    (hnov : ∀ t, (contactFaces v (y t)).card ≤ 2) (he : ‖e‖ = 1)
    (hfix : (holonomy M n).linearIsometryEquiv e = e) (horth : ⟪e, d 0⟫ = 0)
    (hspan : ∀ w, (holonomy M n).linearIsometryEquiv w = w → ⟪w, d 0⟫ = 0 → ∃ b : ℝ, w = b • e)
    (hprim : ∀ θ : ℝ, (∀ u, y (u + θ) = y u) → ∃ k : ℤ, θ = k * L) :
    ∃ cf, BandChart (rays v L) (Ioo (-1) 1) y cf :=
  exists_twoSided_bandChart hv h he hfix horth hprim
    (nearbyRaysUnfold hv h he horth hspan
      (eventually_followsImageLaw_of_no_vertex hv hs hL hle hlaw hnov))

end HearingTetrahedra.Wave.OrbitCover
