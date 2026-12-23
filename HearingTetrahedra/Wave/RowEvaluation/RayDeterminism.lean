import HearingTetrahedra.Wave.ImageEvaluation.ImageFold
import HearingTetrahedra.Wave.OrbitCover.OpticalBandContinuation
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctLaw
import HearingTetrahedra.Wave.RowEvaluation.RemainderPartition

/-!
# Determinism of rays with the image law

Two periodic rays that follow the image law, have charts at their points and agree on a time
interval are equal. In particular two such rays that agree at the two ends of a short segment in
the interior are equal.
-/

noncomputable section

open Filter Set
open scoped Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {y y' : Path}

/-- Two rays that agree on an interval agree a little further. -/
private theorem eqOn_extend (hv : AffineIndependent ℝ v) (hy : PeriodicRay v L y)
    (hy' : PeriodicRay v L y') (hlaw : FollowsImageLaw v y) (hlaw' : FollowsImageLaw v y')
    (hchart : ∀ t, HasChart v (y t)) {a c : ℝ} (hac : a < c) (h : ∀ u ∈ Icc a c, y u = y' u) :
    ∃ ε > 0, ∀ u ∈ Icc c (c + ε), y u = y' u := by
  obtain ⟨I, U, e, hch⟩ := hchart c
  set J := contactFaces v (y c) with hJ
  have hin : ∀ k, 0 ≤ bary v k (y c) := PeriodicRay.inside hy c
  have hoff : y c ∈ offFaces v J := fun k hk =>
    lt_of_le_of_ne (hin k) fun h0 => hk (by simp [hJ, contactFaces, ← h0])
  have hc : y' c = y c := (h c ⟨hac.le, le_rfl⟩).symm
  have hopen : IsOpen (offFaces v J) := by
    have he : offFaces v J = ⋂ k ∈ (Finset.univ \ J), {z | 0 < bary v k z} := by
      ext z
      simp [offFaces]
    rw [he]
    exact isOpen_biInter_finset fun k _ => isOpen_lt continuous_const (continuous_bary k)
  have hnear : ∀ᶠ u in 𝓝 c, y u ∈ offFaces v J ∧ y' u ∈ offFaces v J :=
    (y.continuous.continuousAt.eventually_mem (hopen.mem_nhds hoff)).and
      (y'.continuous.continuousAt.eventually_mem (hopen.mem_nhds (hc ▸ hoff)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  set ρ := min (r / 2) ((c - a) / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (half_pos hr) (half_pos (sub_pos.mpr hac))
  have hρr : ρ ≤ r / 2 := min_le_left _ _
  have hρa : ρ ≤ (c - a) / 2 := min_le_right _ _
  set a₁ := c - ρ with ha₁
  obtain ⟨δ, p, -, hδ, -, -, hleft, -⟩ := exists_straight_germs hy a₁
  set η := min δ (a₁ - a) with hη
  have hη0 : 0 < η := lt_min hδ (by linarith)
  have hηδ : η ≤ δ := min_le_left _ _
  have hηa : η ≤ a₁ - a := min_le_right _ _
  have hgerm : ∀ s ∈ Icc (a₁ - η) a₁, y s = y a₁ + (s - a₁) • p := by
    intro s hs
    have h1 := hleft (a₁ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [sub_sub_cancel] at h1
    rw [h1, ← neg_sub a₁ s, neg_smul, sub_eq_add_neg]
  have hagree (s : ℝ) (hs : s ∈ Icc (a₁ - η) a₁) : y s = y' s :=
    h s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hgerm' : ∀ s ∈ Icc (a₁ - η) a₁, y' s = y' a₁ + (s - a₁) • p := by
    intro s hs
    rw [← hagree s hs, ← hagree a₁ ⟨by linarith, le_rfl⟩]
    exact hgerm s hs
  refine ⟨r / 4, by positivity, fun u hu => ?_⟩
  have hmem : ∀ s ∈ Icc a₁ u, y s ∈ offFaces v J ∧ y' s ∈ offFaces v J := by
    intro s hs
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2, hu.2]⟩
  have ha₁u : a₁ ≤ u := by linarith [hu.1]
  obtain ⟨M, hM, hMu, -⟩ := exists_straight_motion hy hlaw ha₁u (fun s hs => (hmem s hs).1) hη0
    hgerm
  obtain ⟨M', hM', hMu', -⟩ := exists_straight_motion hy' hlaw' ha₁u
    (fun s hs => (hmem s hs).2) hη0 hgerm'
  rw [← hagree a₁ ⟨by linarith, le_rfl⟩, ← hMu] at hMu'
  have hmot : M'⁻¹ * M ∈ contactGroup v J := mul_mem (inv_mem hM') hM
  have himg : (M'⁻¹ * M) (y u) = y' u := by
    change M'.symm (M (y u)) = y' u
    rw [← hMu', M'.symm_apply_apply]
  have h1 : y u ∈ closedCone v (y c) := fun k _ => PeriodicRay.inside hy u k
  have h2 : (M'⁻¹ * M) (y u) ∈ closedCone v (y c) := by
    rw [himg]
    exact fun k _ => PeriodicRay.inside hy' u k
  have h3 := motion_eq_self hv hch hin h1 hmot h2
  exact h3.symm.trans himg

/-- **Determinism.** Two periodic rays with the image law and with charts that agree on a time
interval are equal. -/
theorem eq_of_eqOn_Icc (hv : AffineIndependent ℝ v) (hL : 0 < L) (hy : PeriodicRay v L y)
    (hy' : PeriodicRay v L y') (hlaw : FollowsImageLaw v y) (hlaw' : FollowsImageLaw v y')
    (hchart : ∀ t, HasChart v (y t)) {a b : ℝ} (hab : a < b) (h : ∀ u ∈ Icc a b, y u = y' u) :
    y = y' := by
  have hforward : ∀ T, b ≤ T → ∀ u ∈ Icc a T, y u = y' u := by
    intro T hT
    set s : Set ℝ := {t | ∀ u ∈ Icc a t, y u = y' u} with hs
    have hsc : IsClosed s := by
      refine isClosed_of_closure_subset fun t ht u hu => ?_
      rcases hu.2.lt_or_eq with hlt | rfl
      · obtain ⟨t', ht', h1⟩ := mem_closure_iff.mp ht (Ioi u) isOpen_Ioi hlt
        exact h1 u ⟨hu.1, ht'.le⟩
      rcases hu.1.lt_or_eq with hau | rfl
      swap
      · exact h a ⟨le_rfl, hab.le⟩
      have hIco : Ioo a u ⊆ {w | y w = y' w} := by
        intro w hw
        obtain ⟨t', ht', h1⟩ := mem_closure_iff.mp ht (Ioi w) isOpen_Ioi hw.2
        exact h1 w ⟨hw.1.le, ht'.le⟩
      have h2 := closure_minimal hIco (isClosed_eq y.continuous y'.continuous)
      rw [closure_Ioo hau.ne] at h2
      exact h2 ⟨hau.le, le_rfl⟩
    have hsub : Icc b T ⊆ s := by
      refine IsClosed.Icc_subset_of_forall_exists_gt (hsc.inter isClosed_Icc) h
        fun x ⟨hx, hxT⟩ z hz => ?_
      obtain ⟨ε, hε, he⟩ := eqOn_extend hv hy hy' hlaw hlaw' hchart
        (hab.trans_le hxT.1) hx
      set w := min z (x + ε) with hw
      have hxw : x < w := lt_min hz (by linarith)
      refine ⟨w, fun u hu => ?_, hxw, min_le_left _ _⟩
      rcases le_total u x with hux | hxu
      · exact hx u ⟨hu.1, hux⟩
      · exact he u ⟨hxu, hu.2.trans (min_le_right _ _)⟩
    exact hsub ⟨hT, le_rfl⟩
  refine ContinuousMap.ext fun u => ?_
  obtain ⟨n, hn⟩ := Archimedean.arch (a - u) hL
  rw [nsmul_eq_mul] at hn
  have h1 := hforward (max b (u + n * L)) (le_max_left _ _) (u + n * L)
    ⟨by linarith, le_max_right _ _⟩
  rwa [(PeriodicRay.periodic hy).nat_mul n u, (PeriodicRay.periodic hy').nat_mul n u] at h1

/-- A segment of a ray with the image law that stays in the interior is straight. -/
private theorem straight_interior (hy : PeriodicRay v L y) (hlaw : FollowsImageLaw v y) {s h : ℝ}
    (hin : ∀ u ∈ Icc s (s + h), ∀ k, 0 < bary v k (y u)) :
    ∃ p : Point, ∀ u ∈ Icc s (s + h), y u = y s + (u - s) • p := by
  obtain ⟨δ, p, -, hδ, -, -, hleft, -⟩ := exists_straight_germs hy s
  have hgerm : ∀ w ∈ Icc (s - δ) s, y w = y s + (w - s) • p := by
    intro w hw
    have h1 := hleft (s - w) ⟨by linarith [hw.2], by linarith [hw.1]⟩
    rw [sub_sub_cancel] at h1
    rw [h1, ← neg_sub s w, neg_smul, sub_eq_add_neg]
  refine ⟨p, fun u hu => ?_⟩
  obtain ⟨M, hM, hMu, -⟩ := exists_straight_motion (J := ∅) hy hlaw hu.1
    (fun w hw k _ => hin w ⟨hw.1, hw.2.trans hu.2⟩ k) hδ hgerm
  rw [show contactGroup v ∅ = ⊥ by simp [contactGroup], Subgroup.mem_bot] at hM
  rw [hM] at hMu
  exact hMu

/-- **Two nearby interior positions determine the ray.** -/
theorem eq_of_two_positions (hv : AffineIndependent ℝ v) (hL : 0 < L) (hy : PeriodicRay v L y)
    (hy' : PeriodicRay v L y') (hlaw : FollowsImageLaw v y) (hlaw' : FollowsImageLaw v y')
    (hchart : ∀ t, HasChart v (y t)) {s h : ℝ} (h0 : 0 < h)
    (hin : ∀ u ∈ Icc s (s + h), ∀ k, 0 < bary v k (y u))
    (hin' : ∀ u ∈ Icc s (s + h), ∀ k, 0 < bary v k (y' u))
    (h1 : y s = y' s) (h2 : y (s + h) = y' (s + h)) : y = y' := by
  obtain ⟨p, hp⟩ := straight_interior hy hlaw hin
  obtain ⟨p', hp'⟩ := straight_interior hy' hlaw' hin'
  have h3 := hp (s + h) ⟨by linarith, le_rfl⟩
  have h4 := hp' (s + h) ⟨by linarith, le_rfl⟩
  rw [h2, h4, h1, add_sub_cancel_left] at h3
  have h5 : p' = p := smul_right_injective Point h0.ne' (add_left_cancel h3)
  refine eq_of_eqOn_Icc hv hL hy hy' hlaw hlaw' hchart (a := s) (b := s + h) (by linarith)
    fun u hu => ?_
  rw [hp u hu, hp' u hu, h1, h5]

end HearingTetrahedra.Wave.RowEvaluation
