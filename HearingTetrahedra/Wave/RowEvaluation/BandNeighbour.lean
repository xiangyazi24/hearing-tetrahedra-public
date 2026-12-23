import HearingTetrahedra.Wave.RowEvaluation.BandPieceGerm

/-!
# The neighbours of a member in its frames

The frames along a member of a band are carried by its transfer motions. If every gap lies in a
ball with a chart, then at every mark in the interior the second vector of the frame is the
derivative of the family in the transverse parameter.
-/

noncomputable section

open Filter Function Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {m : ℕ} {ι : Type*} {L width : ℝ} {z : ι → ℝ → Path} {i : ι}
  {Y S : ℝ} {E : OrthonormalBasis (Fin 3) ℝ Point} {p : Point}

/-- Near an interior point of a member the neighbours are parallel translates. -/
theorem DirectedBand.straight_after (hv : AffineIndependent ℝ v) (hz : DirectedBand v L width z)
    (hY : Y ∈ Ioo 0 width) (S : ℝ) {a : ℝ} (hin : ∀ k, 0 < bary v k (timeShift (z i Y) S a)) :
    ∃ (n c : Point) (τ r : ℝ), ‖c‖ = 1 ∧ 0 < τ ∧ 0 < r ∧ ∀ β ∈ Ico 0 r, ∀ s ∈ Icc 0 τ,
      timeShift (z i (Y + β)) S (a + s) = timeShift (z i Y) S a + s • c + β • n := by
  obtain ⟨n, c, τ, r, -, hc, -, hτ, hr, h⟩ := hz.straight i Y ⟨hY.1.le, hY.2.le⟩ (a + S)
    ((ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).mpr hin)
  refine ⟨n, c, τ, min r (width - Y), hc, hτ, lt_min hr (by linarith [hY.2]),
    fun β hβ s hs => ?_⟩
  have h1 := hβ.2.trans_le (min_le_left _ _)
  have h2 := hβ.2.trans_le (min_le_right _ _)
  have h3 := h (Y + β) ⟨by linarith [hY.1, hβ.1], by linarith⟩
    (by rw [add_sub_cancel_left, abs_of_nonneg hβ.1]; exact h1.le) (a + S + s)
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [add_sub_cancel_left, add_sub_cancel_left] at h3
  rw [timeShift_apply, timeShift_apply, ← h3]
  congr 1
  ring

/-- Neighbours of a member stay in a ball that contains a compact part of the member. -/
theorem DirectedBand.eventually_mem_ball (hz : DirectedBand v L width z) (hY : Y ∈ Ioo 0 width)
    (S : ℝ) {a T : ℝ} {q : Point} {R : ℝ}
    (h : ∀ s ∈ Icc 0 T, timeShift (z i Y) S (a + s) ∈ Metric.ball q R) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc 0 T,
      timeShift (z i (Y + β)) S (a + s) ∈ Metric.ball q R := by
  have hc : IsCompact ((fun s => timeShift (z i Y) S (a + s)) '' Icc 0 T) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨ε, hε, h2⟩ := hc.exists_cthickening_subset_open Metric.isOpen_ball
    (image_subset_iff.mpr h)
  have h1 : Tendsto (z i) (𝓝[Icc 0 width] Y) (𝓝 (z i Y)) :=
    hz.continuousOn i Y ⟨hY.1.le, hY.2.le⟩
  have h3 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h1
    (Icc (a + S) (a + S + T)) isCompact_Icc
  have h4 := Metric.tendstoUniformlyOn_iff.mp h3 ε hε
  have h5 : Tendsto (fun β : ℝ => Y + β) (𝓝[>] 0) (𝓝[Icc 0 width] Y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun β : ℝ => Y + β := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < width - Y by linarith [hY.2])] with β hβ
      exact ⟨by linarith [hY.1, hβ.1], by linarith [hβ.2]⟩
  filter_upwards [h5.eventually h4] with β h6 s hs
  refine h2 (Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hs) ?_)
  rw [dist_comm]
  have h7 := h6 (a + S + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [timeShift_apply, timeShift_apply, add_right_comm]
  exact h7.le

/-- The neighbours of a member are its translates by `n` at a time shortly after `a`. -/
def TransverseAfter (v : Fin 4 → Point) (y : Path) (x : ℝ → Path) (a T : ℝ) (d n : Point) :
    Prop :=
  ∃ u ∈ Ioo 0 T, (∀ s ∈ Icc 0 u, y (a + s) = y a + s • d) ∧
    (∀ k, 0 < bary v k (y a + u • d)) ∧
    ∀ᶠ β in 𝓝[>] (0 : ℝ), x β (a + u) = y a + u • d + β • n

/-- In a ball with a chart the neighbours of a member are folds of translates of a line. -/
theorem DirectedBand.neighbour_eq_fold (hv : AffineIndependent ℝ v)
    (hz : DirectedBand v L width z) (hY : Y ∈ Ioo 0 width) {a T : ℝ} {d n q : Point} {R : ℝ}
    (hq : ChartBall v q R)
    (hball : ∀ s ∈ Icc 0 T, timeShift (z i Y) S (a + s) ∈ Metric.ball q R) {u : ℝ}
    (hu : 0 ≤ u) (hseg : timeShift (z i Y) S (a + u) = timeShift (z i Y) S a + u • d)
    (hleave : Leaves (timeShift (z i Y) S) (a + u) d)
    (hin : ∀ k, 0 < bary v k (timeShift (z i Y) S a + u • d))
    (hN : ∃ᶠ β in 𝓝[>] (0 : ℝ),
      timeShift (z i (Y + β)) S (a + u) = timeShift (z i Y) S a + u • d + β • n) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc u T, timeShift (z i (Y + β)) S (a + s) =
      fold v q (timeShift (z i Y) S a + s • d + β • n) := by
  obtain ⟨n₁, c, τ, r, hc, hτ, hr, hstr⟩ := hz.straight_after hv hY S (i := i) (a := a + u)
    (by rw [hseg]; exact hin)
  have hcd : c = d := by
    refine Leaves.unique ⟨hc, τ, hτ, fun s hs => ?_⟩ hleave
    have h1 := hstr 0 ⟨le_rfl, hr⟩ s hs
    rwa [add_zero, zero_smul, add_zero] at h1
  subst hcd
  have hsmall : ∀ᶠ β in 𝓝[>] (0 : ℝ), β ∈ Ioo 0 (min r (width - Y)) :=
    Ioo_mem_nhdsGT (lt_min hr (by linarith [hY.2]))
  have hnn : n₁ = n := by
    obtain ⟨β, h1, h2⟩ := (hN.and_eventually hsmall).exists
    have h3 := hstr β ⟨h2.1.le, h2.2.trans_le (min_le_left _ _)⟩ 0 ⟨le_rfl, hτ.le⟩
    rw [add_zero, zero_smul, add_zero, h1, hseg, add_right_inj] at h3
    exact (smul_right_injective Point h2.1.ne' h3).symm
  subst hnn
  filter_upwards [hsmall, hz.eventually_mem_ball hY S hball] with β hβ hmem s hs
  have hβr := hβ.2.trans_le (min_le_left _ _)
  have hβw := hβ.2.trans_le (min_le_right _ _)
  have hYβ : Y + β ∈ Ioo 0 width := ⟨by linarith [hY.1, hβ.1], by linarith⟩
  have hray := (hz.member i (Y + β) hYβ).timeShift S
  have h0 := hstr β ⟨hβ.1.le, hβr⟩ 0 ⟨le_rfl, hτ.le⟩
  rw [add_zero, zero_smul, add_zero, hseg] at h0
  have hd : Leaves (timeShift (z i (Y + β)) S) (a + u) c := by
    refine ⟨hc, τ, hτ, fun s hs => ?_⟩
    rw [hstr β ⟨hβ.1.le, hβr⟩ s hs, h0, hseg]
    module
  have h1 := hray.eq_fold hv (fun t k => PeriodicRay.inside
    (hz.rays_mem i (Y + β) ⟨hYβ.1.le, hYβ.2.le⟩) _ k) hq hd (b := s - u) (by linarith [hs.1])
    fun x hx => by
      rw [add_assoc]
      exact hmem (u + x) ⟨by linarith [hx.1], by linarith [hx.2, hs.2]⟩
  rw [show a + u + (s - u) = a + s by ring, h0] at h1
  rw [h1]
  congr 1
  module

/-- **The transverse vector is carried by the transfer motion of a gap.** -/
theorem DirectedBand.transverse_step (hv : AffineIndependent ℝ v) (hz : DirectedBand v L width z)
    (hY : Y ∈ Ioo 0 width) {a T T' : ℝ} (hT' : 0 < T') {d d' n q : Point}
    {R : ℝ} {M : Point ≃ᵃⁱ[ℝ] Point} (hq : ChartBall v q R)
    (hball : ∀ s ∈ Icc 0 T, timeShift (z i Y) S (a + s) ∈ Metric.ball q R)
    (hM : Transfer v (timeShift (z i Y) S) a d (a + T) d' M)
    (hN : TransverseAfter v (timeShift (z i Y) S) (fun β => timeShift (z i (Y + β)) S) a T d n) :
    TransverseAfter v (timeShift (z i Y) S) (fun β => timeShift (z i (Y + β)) S) (a + T) T' d'
      (M⁻¹.linearIsometryEquiv n) := by
  have hray := (hz.member i Y hY).timeShift S
  obtain ⟨u, hu, hseg, hin, hform⟩ := hN
  have hT : 0 < T := hu.1.trans hu.2
  -- the ray stays in the ball for a short time after the gap
  obtain ⟨ε₁, hε₁, hball₁⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ s ∈ Icc 0 (T + ε), timeShift (z i Y) S (a + s) ∈ Metric.ball q R := by
    have hc : Continuous fun s => timeShift (z i Y) S (a + T + s) := by fun_prop
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), timeShift (z i Y) S (a + T + s) ∈ Metric.ball q R := by
      refine hc.continuousAt.eventually (Metric.isOpen_ball.mem_nhds ?_)
      change timeShift (z i Y) S (a + T + 0) ∈ Metric.ball q R
      rw [add_zero]
      exact hball T ⟨hT.le, le_rfl⟩
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.mp h1
    refine ⟨ε / 2, half_pos hε, fun s hs => ?_⟩
    by_cases h3 : s ≤ T
    · exact hball s ⟨hs.1, h3⟩
    · have h4 := h2 (y := s - T) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [not_le.mp h3])]
        linarith [hs.2])
      rwa [show a + T + (s - T) = a + s by ring] at h4
  have hleave : Leaves (timeShift (z i Y) S) (a + u) d := by
    obtain ⟨n₁, c, τ, r, hc, hτ, hr, hstr⟩ := hz.straight_after hv hY S (i := i) (a := a + u)
      (by rw [hseg u ⟨hu.1.le, le_rfl⟩]; exact hin)
    obtain ⟨d₁, N, h1⟩ := exists_transfer hv hray.lipschitz hray.law hM.start (a + u)
      (by linarith [hu.1])
    have h2 : N ∈ contactGroup v (contactFaces v q) := h1.mem _ fun s hs => hq.faces_mem (by
      have h3 := hball (s - a) ⟨by linarith [hs.1], by linarith [hs.2, hu.2]⟩
      rwa [add_sub_cancel] at h3)
    have h3 := h1.position
    rw [add_sub_cancel_left, ← hseg u ⟨hu.1.le, le_rfl⟩] at h3
    have h4 : N = 1 := by
      refine hq.eq_of_apply_eq hv h2 (one_mem _) (x := timeShift (z i Y) S (a + u)) h3
        fun k _ => ?_
      change 0 < bary v k (timeShift (z i Y) S (a + u))
      rw [hseg u ⟨hu.1.le, le_rfl⟩]
      exact hin k
    have h5 := h1.velocity
    rw [h4] at h5
    have h6 : d₁ = d := h5
    rw [← h6]
    exact h1.stop
  have hfold := hz.neighbour_eq_fold hv hY hq hball₁ hu.1.le (hseg u ⟨hu.1.le, le_rfl⟩) hleave hin
    hform.frequently
  -- a short time after the gap
  obtain ⟨-, ε₃, hε₃, hseg'⟩ := hM.stop
  have hev := (hray.enters_leaves hM.stop).eventually fun k =>
    PeriodicRay.inside (hz.rays_mem i Y ⟨hY.1.le, hY.2.le⟩) _ k
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (min ε₁ (min ε₃ T')) :=
    Ioo_mem_nhdsGT (lt_min hε₁ (lt_min hε₃ hT'))
  obtain ⟨x, hxin, hx⟩ := (hev.and hsmall).exists
  have hx1 := hx.2.trans_le (min_le_left _ _)
  have hx2 := hx.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx3 := hx.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨x, ⟨hx.1, hx3⟩, fun s hs => hseg' s ⟨hs.1, by linarith [hs.2]⟩, hxin, ?_⟩
  have hMq : M ∈ contactGroup v (contactFaces v q) := hM.mem _ fun s hs => hq.faces_mem (by
    have h3 := hball (s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [add_sub_cancel] at h3)
  have hpos : ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ k, 0 < bary v k
      (timeShift (z i Y) S (a + T) + x • d' + β • M⁻¹.linearIsometryEquiv n) := by
    refine eventually_all.mpr fun k => nhdsWithin_le_nhds ?_
    have hc : Continuous fun β : ℝ => bary v k
        (timeShift (z i Y) S (a + T) + x • d' + β • M⁻¹.linearIsometryEquiv n) := by
      have hb : Continuous (bary v k) := by
        unfold bary
        fun_prop
      exact hb.comp (by fun_prop)
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    simpa using hxin k
  filter_upwards [hfold, hpos] with β h1 h2
  have h3 := h1 (T + x) ⟨by linarith [hu.2, hx.1], by linarith⟩
  rw [← add_assoc] at h3
  rw [h3]
  have h4 : M (timeShift (z i Y) S (a + T) + x • d' + β • M⁻¹.linearIsometryEquiv n) =
      timeShift (z i Y) S a + (T + x) • d + β • n := by
    have h5 := hM.position
    rw [add_sub_cancel_left] at h5
    have h6 : M.linearIsometryEquiv (M⁻¹.linearIsometryEquiv n) = n :=
      M.linearIsometryEquiv.apply_symm_apply n
    rw [motion_add, motion_add, h5, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul,
      hM.velocity, h6]
    module
  rw [← h4, hq.fold_motion hv hMq]
  exact hq.fold_eq hv (one_mem _) fun k _ => (h2 k).le

/-- **The second vector of the frame is the derivative of the family.** -/
theorem MemberFrames.neighbour (hv : AffineIndependent ℝ v) (hz : DirectedBand v L width z)
    (hY : Y ∈ Ioo 0 width) {t : Fin (m + 1) → ℝ} (ht : ∀ j, 0 < t j)
    {d : Fin (m + 1) → Point} {M H : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    (hH : MemberFrames v E p S Y t (timeShift (z i Y) S)
      (fun β => timeShift (z i (Y + β)) S) d M H)
    (hgap : ∀ j, ∃ (q : Point) (R : ℝ), ChartBall v q R ∧ ∀ s ∈ Icc 0 (t j),
      timeShift (z i Y) S (markTime t j + s) ∈ Metric.ball q R)
    (j : Fin (m + 1)) (hin : ∀ k, 0 < bary v k (timeShift (z i Y) S (markTime t j))) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), timeShift (z i (Y + β)) S (markTime t j) =
      timeShift (z i Y) S (markTime t j) + β • (H j).linearIsometryEquiv (E 1) := by
  have hall : ∀ j, TransverseAfter v (timeShift (z i Y) S)
      (fun β => timeShift (z i (Y + β)) S) (markTime t j) (t j) (d j)
        ((H j).linearIsometryEquiv (E 1)) := by
    intro j
    induction j using Fin.induction with
    | zero =>
      obtain ⟨u, hu, h1, h2, h3⟩ := hH.across
      refine ⟨u, hu, ?_, ?_, ?_⟩
      · intro s hs
        rw [markTime_zero_eq, zero_add]
        exact h1 s hs
      · rw [markTime_zero_eq]
        exact h2
      · rw [markTime_zero_eq, zero_add]
        exact h3
    | succ j ih =>
      obtain ⟨q, R, hq, hball⟩ := hgap j.castSucc
      have h1 := hH.transfer j.castSucc
      rw [Fin.coeSucc_eq_succ] at h1
      have h2 := hz.transverse_step hv hY (ht j.succ) hq hball h1 ih
      rw [← markTime_succ_eq] at h2
      rw [hH.step]
      exact h2
  obtain ⟨u, hu, hseg, hinu, hform⟩ := hall j
  obtain ⟨q, R, hq, hball⟩ := hgap j
  obtain ⟨n₁, c, τ, r, hc, hτ, hr, hstr⟩ := hz.straight_after hv hY S hin
  have hform₀ : ∀ᶠ β in 𝓝[>] (0 : ℝ), timeShift (z i (Y + β)) S (markTime t j) =
      timeShift (z i Y) S (markTime t j) + β • n₁ := by
    filter_upwards [Ioo_mem_nhdsGT hr] with β hβ
    have h1 := hstr β ⟨hβ.1.le, hβ.2⟩ 0 ⟨le_rfl, hτ.le⟩
    rwa [add_zero, zero_smul, add_zero] at h1
  have hfold := hz.neighbour_eq_fold hv hY hq hball (d := d j) (n := n₁) le_rfl
    (by rw [add_zero, zero_smul, add_zero]) (by rw [add_zero]; exact hH.leaves j)
    (by rw [zero_smul, add_zero]; exact hin)
    (by simpa only [add_zero, zero_smul] using hform₀.frequently)
  have hpos : ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ k, 0 < bary v k
      (timeShift (z i Y) S (markTime t j) + u • d j + β • n₁) := by
    refine eventually_all.mpr fun k => nhdsWithin_le_nhds ?_
    have hc : Continuous fun β : ℝ => bary v k
        (timeShift (z i Y) S (markTime t j) + u • d j + β • n₁) := by
      have hb : Continuous (bary v k) := by
        unfold bary
        fun_prop
      exact hb.comp (by fun_prop)
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    simpa using hinu k
  have hnn : n₁ = (H j).linearIsometryEquiv (E 1) := by
    obtain ⟨β, ⟨⟨h1, h2⟩, h3⟩, h4⟩ :=
      (((hfold.and hform).and hpos).and self_mem_nhdsWithin).exists
    have h5 := h1 u ⟨hu.1.le, hu.2.le⟩
    have h6 : fold v q (timeShift (z i Y) S (markTime t j) + u • d j + β • n₁) =
        timeShift (z i Y) S (markTime t j) + u • d j + β • n₁ :=
      hq.fold_eq hv (one_mem _) fun k _ => (h3 k).le
    rw [h6, h2, add_right_inj] at h5
    exact (smul_right_injective Point (ne_of_gt h4) h5).symm
  rw [← hnn]
  exact hform₀

end HearingTetrahedra.Wave.RowEvaluation
