import HearingTetrahedra.Wave.ImageEvaluation.RapidFamilyCell
import HearingTetrahedra.Wave.RowEvaluation.BandOrbit

/-!
# The physical chain of a closed ray

The positions and velocities of a closed ray at the marks, joined by the transfer motions of the
gaps, form a cyclic chain. If motions of the gaps unfold a tuple to a straight closed line, the
folded line is a closed ray, and the motions are those of its physical chain up to motions of the
marks.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {m : ℕ} {p q : Fin (m + 1) → Point} {r R : Fin (m + 1) → ℝ}

/-- A ray with the image law that is in the interior at times right after every time. -/
structure BandRay (v : Fin 4 → Point) (y : Path) : Prop where
  /-- Unit speed. -/
  lipschitz : LipschitzWith 1 y
  /-- The image law. -/
  law : FollowsImageLaw v y
  /-- The contacts do not fill an interval after any time. -/
  enters : ∀ t, ∃ᶠ s in 𝓝[>] (0 : ℝ), ∀ k, 0 < bary v k (y (t + s))

/-- The line that a ray follows after a time enters the tetrahedron. -/
theorem BandRay.enters_leaves {y : Path} (h : BandRay v y) {t : ℝ} {d : Point}
    (hd : Leaves y t d) : Enters v (y t) d := by
  obtain ⟨-, ε, hε, h1⟩ := hd
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Icc 0 ε :=
    mem_of_superset (Ioo_mem_nhdsGT hε) fun s hs => ⟨hs.1.le, hs.2.le⟩
  exact ((h.enters t).and_eventually h2).mono fun s hs k => h1 s hs.2 ▸ hs.1 k

/-- The end of a gap is the next mark, up to a period. -/
theorem gap_end {y : ℝ → Point} {t : Fin (m + 1) → ℝ} (hper : Function.Periodic y (∑ j, t j))
    (j : Fin (m + 1)) (s : ℝ) :
    y (markTime t j + t j + s) = y (markTime t (j + 1) + s) := by
  have h1 := delay_eq_next t j
  split_ifs at h1 with h2
  · have h3 : j + 1 = ⟨j + 1, h2⟩ := by
      apply Fin.ext
      rw [Fin.val_add_one, if_neg]
      intro h
      rw [h, Fin.val_last] at h2
      omega
    rw [h3, h1]
    congr 1
    ring
  · have h3 : j = Fin.last m := by
      apply Fin.ext
      rw [Fin.val_last]
      have := j.isLt
      omega
    have h4 : j + 1 = 0 := by rw [h3, Fin.last_add_one]
    have h5 : markTime t (0 : Fin (m + 1)) = 0 := by
      rw [markTime, show Finset.Iio (0 : Fin (m + 1)) = ∅ from rfl, Finset.sum_empty]
    rw [h4, h5, zero_add, h1, ← hper s]
    congr 1
    ring

/-- The velocity of a path that is the same after two times is the same. -/
theorem Leaves.congr {y : ℝ → Point} {a b : ℝ} {d : Point} (h : Leaves y a d)
    (hab : ∀ s, y (a + s) = y (b + s)) : Leaves y b d := by
  obtain ⟨hd, ε, hε, h1⟩ := h
  refine ⟨hd, ε, hε, fun s hs => ?_⟩
  have h2 := hab 0
  rw [add_zero, add_zero] at h2
  rw [← hab, h1 s hs, h2]

/-- **The physical chain.** -/
theorem BandRay.exists_chain (hv : AffineIndependent ℝ v) {y : Path} (hy : BandRay v y)
    {t : Fin (m + 1) → ℝ} (hper : Function.Periodic y (∑ j, t j)) (ht : ∀ j, 0 ≤ t j)
    (hq : ∀ j, ChartBall v (q j) (R j))
    (hin : ∀ j, ∀ s ∈ Icc 0 (t j), y (markTime t j + s) ∈ Metric.ball (q j) (R j)) :
    ∃ (d : Fin (m + 1) → Point) (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point),
      CyclicChain v q (fun j => y (markTime t j)) d t M ∧
      (∀ j, Leaves y (markTime t j) (d j)) ∧
      ∀ j, Transfer v y (markTime t j) (d j) (markTime t j + t j) (d (j + 1)) (M j) := by
  have hleave (s : ℝ) : ∃ d, Leaves y s d := by
    obtain ⟨-, d, -, -, -, -, h, -⟩ := exists_turn hv hy.lipschitz hy.law s
    exact ⟨d, h⟩
  choose d hd using fun j => hleave (markTime t j)
  have htr (j : Fin (m + 1)) :
      ∃ M, Transfer v y (markTime t j) (d j) (markTime t j + t j) (d (j + 1)) M := by
    obtain ⟨d', M, h⟩ := exists_transfer hv hy.lipschitz hy.law (hd j) (markTime t j + t j)
      (by linarith [ht j])
    have h1 : d' = d (j + 1) := (h.stop.congr (gap_end hper j)).unique (hd (j + 1))
    exact ⟨M, h1 ▸ h⟩
  choose M hM using htr
  refine ⟨d, M, ⟨fun j => (hd j).1, fun j => (hM j).mem _ fun s hs => ?_, fun j => ⟨?_, ?_⟩⟩, hd,
    hM⟩
  · refine (hq j).faces_mem ?_
    have h1 := hin j (s - markTime t j) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [add_sub_cancel] at h1
  · have h1 := (hM j).position
    have h2 := gap_end hper j 0
    rw [add_zero, add_zero] at h2
    rw [h2, add_sub_cancel_left] at h1
    exact h1
  · exact (hM j).velocity

/-- The first mark time after a positive delay is inside the gap ball. -/
theorem segment_mem_ball {a c ν : Point} {ρ η s : ℝ} (ha : a ∈ Metric.ball c ρ) (hν : ‖ν‖ = 1)
    (hs0 : 0 ≤ s) (hs : s ≤ η) : a + s • ν ∈ Metric.ball c (ρ + η) := by
  rw [Metric.mem_ball] at ha ⊢
  have h1 : dist (a + s • ν) a = s := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hs0]
  linarith [dist_triangle (a + s • ν) a c]

/-- **Unfolded tuples come from closed rays.** The motions `N` of the gaps unfold the tuple `z` to
a straight closed line. Then the marks of `z` are images of the marks of a closed ray, and `N` is
the physical chain of this ray up to motions of the marks. -/
theorem exists_ray_and_chain (hv : AffineIndependent ℝ v) (hB : TupleBalls v p r q R) {η : ℝ}
    (hinner : ∀ j, Metric.ball (p j) (r j + η) ⊆ Metric.ball (q j) (R j))
    {N : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    (hN : ∀ j, N j ∈ contactGroup v (contactFaces v (q j))) {z : MarkedPoint m}
    (hz : ∀ j, z.1 j ∈ Metric.ball (p j) (r j)) (ht : ∀ j, 0 < z.2 j ∧ z.2 j < η)
    {ν : Fin (m + 1) → Point} (hu : UnfoldsAlong N ν z) :
    ∃ y : Path, PeriodicRay v (∑ j, z.2 j) y ∧
      (∀ j, ∃ g ∈ contactGroup v (contactFaces v (p j)), g (z.1 j) = y (markTime z.2 j)) ∧
      (∀ j, ∀ s ∈ Icc 0 (z.2 j), y (markTime z.2 j + s) ∈ Metric.ball (q j) (R j)) ∧
      (BandRay v y → ∀ d M, CyclicChain v q (fun j => y (markTime z.2 j)) d z.2 M →
        (∀ j, Leaves y (markTime z.2 j) (d j)) →
        ∃ k : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point,
          (∀ j, k j ∈ contactGroup v (contactFaces v (p j))) ∧
          (∀ j, Carries (k j) (z.1 j) (ν j) (y (markTime z.2 j)) (d j)) ∧
          ∀ j, N j = (k j)⁻¹ * M j * k (j + 1)) := by
  have hroom (j) (s) (hs : s ∈ Icc 0 (z.2 j)) : z.1 j + s • ν j ∈ Metric.ball (q j) (R j) :=
    hinner j (segment_mem_ball (hz j) (hu j).1 hs.1 (hs.2.trans (ht j).2.le))
  obtain ⟨y, hy, hfold⟩ := exists_ray_of_unfoldsAlong hv hB.pos hB.mark hB.gap hB.here hB.next hN
    hz (fun j => (ht j).1) hroom hu
  have hstart (j) : y (markTime z.2 j) = fold v (p j) (z.1 j) := by
    have h1 := hfold j 0 ⟨le_rfl, (ht j).1.le⟩
    rw [add_zero, zero_smul, add_zero] at h1
    rw [h1]
    exact ChartBall.fold_eq_fold hv (hB.pos j) (hB.mark j) (hB.gap j) (hB.here j) (hz j)
  refine ⟨y, hy, fun j => ?_, fun j s hs => ?_, fun hray d M hM hd => ?_⟩
  · rw [hstart]
    exact ((hB.mark j).fold_spec hv (z.1 j)).1
  · rw [hfold j s hs]
    exact (hB.gap j).fold_mem hv (hroom j s hs)
  · have hk (j) : ∃ k ∈ contactGroup v (contactFaces v (p j)),
        Carries k (z.1 j) (ν j) (y (markTime z.2 j)) (d j) := by
      obtain ⟨k, hk, δ, hδ, h1⟩ :=
        exists_fold_side hv (hB.mark j).chart (hB.mark j).inside (z.1 j) (ν j)
      have hc : ∀ᶠ s in 𝓝[>] (0 : ℝ), z.1 j + s • ν j ∈ Metric.ball (p j) (r j) := by
        have hc : Continuous fun s : ℝ => z.1 j + s • ν j := by fun_prop
        refine nhdsWithin_le_nhds
          (hc.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds ?_))
        simpa using hz j
      obtain ⟨ε, hε, h2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hc
      have h0 : k (z.1 j) = y (markTime z.2 j) := by
        have h3 := h1 0 ⟨le_rfl, hδ.le⟩
        rw [zero_smul, add_zero] at h3
        rw [hstart, h3]
      refine ⟨k, hk, h0, ?_⟩
      have hv' : Leaves y (markTime z.2 j) (k.linearIsometryEquiv (ν j)) := by
        have hε' : 0 < ε := hε
        refine ⟨by rw [LinearIsometryEquiv.norm_map, (hu j).1], min δ (min ε (z.2 j)),
          lt_min hδ (lt_min hε' (ht j).1), fun s hs => ?_⟩
        have e1 : s ≤ δ := hs.2.trans (min_le_left _ _)
        have e2 : s ≤ ε := hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))
        have e3 : s ≤ z.2 j := hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hball : z.1 j + s • ν j ∈ Metric.ball (p j) (r j) := by
          rcases hs.1.eq_or_lt with h4 | h4
          · rw [← h4, zero_smul, add_zero]
            exact hz j
          · exact h2 ⟨h4, e2⟩
        rw [hfold j s ⟨hs.1, e3⟩, ChartBall.fold_eq_fold hv (hB.pos j) (hB.mark j) (hB.gap j)
          (hB.here j) hball, h1 s ⟨hs.1, e1⟩, motion_add, map_smul, h0]
      exact hv'.unique (hd j)
    choose k hk hkc using hk
    refine ⟨k, hk, hkc, fun j => ?_⟩
    have hNc : Carries (N j) (z.1 (j + 1)) (ν (j + 1)) (z.1 j + z.2 j • ν j) (ν j) := by
      refine ⟨?_, (hu j).2.2⟩
      rw [← (hu j).2.1, gapVector]
      abel
    have hsub (j) : contactFaces v (p j) ⊆ contactFaces v (q j) :=
      (hB.gap j).faces_subset (hB.pos j) (hB.here j)
    have hsub' (j) : contactFaces v (p (j + 1)) ⊆ contactFaces v (q j) :=
      (hB.gap j).faces_subset (hB.pos (j + 1)) (hB.next j)
    have h1 : Carries ((k j)⁻¹ * M j)⁻¹ (z.1 j + z.2 j • ν j) (ν j)
        (y (markTime z.2 (j + 1))) (d (j + 1)) :=
      ((hM.carries j).trans ((hkc j).shift (z.2 j)).symm).symm
    have h2 : Carries (k (j + 1) * (N j)⁻¹) (z.1 j + z.2 j • ν j) (ν j)
        (y (markTime z.2 (j + 1))) (d (j + 1)) := hNc.symm.trans (hkc (j + 1))
    have h3 := (hB.gap j).eq_of_carries hv
      (inv_mem (mul_mem (inv_mem (contactGroup_mono v (hsub j) (hk j))) (hM.mem j)))
      (mul_mem (contactGroup_mono v (hsub' j) (hk (j + 1))) (inv_mem (hN j))) h1 h2
      (hray.enters_leaves (hd (j + 1)))
    have h4 : (k j)⁻¹ * M j = N j * (k (j + 1))⁻¹ := by
      rw [← inv_inj, h3]
      group
    rw [h4]
    group

end HearingTetrahedra.Wave.RowEvaluation
