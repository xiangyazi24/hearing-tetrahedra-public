import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndBand
import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndRead
import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndMatch
import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndReading
import HearingTetrahedra.Wave.RowEvaluation.CircleRead
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndTriangle

/-!
# The chain at a tied end of an altitude band

At a tied end the end member is the common perpendicular. There are straight windows before its
foot on the active edge, and at every small distance before this foot the chain of the wedge
reads the row. The one input besides the local trace formulas is the integral at the base point,
`TiedBaseValue`.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The chain at a tied end** of an altitude band, from the integral at the base point. -/
theorem altitudeTiedEndChain (value : TiedBaseValue) (forbidden : ForbiddenTrace) :
    AltitudeTiedEndChain := by
  intro v hv hs B L hL hfirst n rows census proper K hK carried x width endRow data b tied
  obtain ⟨hiso, hcomp⟩ := isolatedPeriod_and_isCompact_rays hv hs hL hfirst
  obtain ⟨P, hP⟩ : ∃ P, P = rows (endRow b) := ⟨_, rfl⟩
  rw [← hP] at tied ⊢
  obtain ⟨-, hQ, hp⟩ := tied
  have hw : 0 < width := data.band.width_pos
  have hsbI : endParam width b ∈ Icc 0 width := by
    cases b
    exacts [⟨le_rfl, hw.le⟩, ⟨hw.le, le_rfl⟩]
  obtain ⟨z, hz⟩ : ∃ z, z = x (endParam width b) := ⟨_, rfl⟩
  have hzray : z ∈ rays v L := hz ▸ data.directed.rays_mem 0 _ hsbI
  have hzper : Function.Periodic z L := PeriodicRay.periodic hzray
  obtain ⟨d, e, e', c, x₀, hc, hx₀, hd, hdir, corners, reading⟩ := exists_tiedEndReading P hQ hp
  -- the end member is at the foot on the active edge
  have hzin : ∃ t, z t ∈ tetrahedronInterior v := by
    obtain ⟨n₀, tA₀, ξ, W⟩ := data.incoming b
    obtain ⟨τ, δ, hτ, hδ, f⟩ := W.window ξ ⟨W.pos, le_rfl⟩
    have h := (f _ hsbI (by rw [sub_self, abs_zero]; exact hδ.le) (tA₀ - ξ)
      ⟨le_rfl, by linarith⟩).2
    exact ⟨tA₀ - ξ, hz ▸ h⟩
  obtain ⟨tA, hA, hB⟩ := exists_tied_foot_times P hQ hzray
    (hz ▸ data.retraces _ hsbI) hzin (by rw [hz, hP]; exact data.carries b)
  have shiftRay (c : ℝ) : timeShift z c ∈ rays v L := by
    have h : shiftPath z c ∈ rays v L := periodicRay_shiftPath hzray _
    have h' : shiftPath z c = timeShift z c := by
      refine ContinuousMap.ext fun u => ?_
      rw [shiftPath_apply, timeShift_apply]
    rwa [h'] at h
  have visit (h : ℝ) (y : Path)
      (huniq : ∀ y' ∈ rays v L, y' h = mirrorFoot v P.ρ P.s →
        y' (h + L / 2) = activeFoot v P.ρ P.t → y' = y) : timeShift z (tA - h) = y := by
    refine huniq _ (shiftRay _) ?_ ?_
    · rw [timeShift_apply, add_sub_cancel, hA]
    · rw [timeShift_apply, show h + L / 2 + (tA - h) = tA + L / 2 by ring, hB]
  -- it runs back and forth along the perpendicular
  have hrun : ∀ u ∈ Icc (-(L / 2)) (L / 2), z (tA + u) = mirrorFoot v P.ρ P.s + |u| • d := by
    intro u hu
    obtain ⟨r, W, y, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hy, huniq, -⟩ :=
      reading x₀ hx₀ le_rfl
    have h := hy (u + x₀) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [← visit x₀ y huniq, timeShift_apply, show u + x₀ + (tA - x₀) = tA + u by ring,
      add_sub_cancel_right] at h
    exact h
  obtain ⟨nv, hnv, hnvd, fam, hk, hl⟩ := tied_band_normal hv data b corners hd hdir (hz ▸ hrun)
  rw [← hz] at fam
  have hback (u : ℝ) (hu : u ∈ Icc 0 (L / 2)) : z (tA - u) = mirrorFoot v P.ρ P.s + u • d := by
    rw [sub_eq_add_neg, hrun (-u) ⟨by linarith [hu.2], by linarith [hu.1, hu.2]⟩, abs_neg,
      abs_of_nonneg hu.1]
  have htA : z tA = mirrorFoot v P.ρ P.s := hA
  have hq : (0 : ℝ) < L / 4 := by linarith
  have window : IncomingWindow v x width b 0 nv tA (L / 4) := by
    refine
      { pos := hq
        unit := hnv
        edge := ?_
        line := ⟨-d, by rw [norm_neg, hd], by rw [inner_neg_right, hnvd, neg_zero],
          fun t ht => ?_⟩
        window := fun ξ hξ => ?_ }
    · refine ⟨P.ρ 0, P.ρ 1, P.ρ.injective.ne (by decide), ?_, ?_⟩
      · change bary v (P.ρ 0) (x (endParam width b) tA) = 0
        rw [← hz, htA]
        exact corners.A_i
      · change bary v (P.ρ 1) (x (endParam width b) tA) = 0
        rw [← hz, htA]
        exact corners.A_j
    · change x (endParam width b) t = x (endParam width b) tA + (t - tA) • -d
      rw [← hz, htA]
      have h := hback (tA - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [sub_sub_cancel] at h
      rw [h]
      module
    · obtain ⟨τ, δ, hτ, hδ, f⟩ := fam ξ ⟨hξ.1, by linarith [hξ.2]⟩
      refine ⟨τ, δ, hτ, hδ, fun s hs hsd t ht => ?_⟩
      change x s t = x (endParam width b) t + |s - endParam width b| • nv ∧
        x s t ∈ tetrahedronInterior v
      rw [← hz]
      exact f s hs hsd t ⟨by linarith [ht.1], ht.2⟩
  refine ⟨nv, tA, L / 4, min x₀ (L / 4), window, lt_min hx₀ hq, fun h hh ea hea horth hline => ?_⟩
  rw [← hz] at hline ⊢
  have hhx : h ≤ x₀ := hh.2.trans (min_le_left _ _)
  have hhL : h ≤ L / 4 := hh.2.trans (min_le_right _ _)
  obtain ⟨r, W, y, hW, hopening, hedge, hturn, hout, hin, hsign, hslope, hstart, hreach, hbase,
    hfoot, hframe, hmirror, hacross, hpar, hper, hy, huniq, hsec⟩ := reading h hh.1 hhx
  have hyz : timeShift z (tA - h) = y := visit h y huniq
  rw [hyz] at hline ⊢
  have hea' : ea = -d := by
    have h1 := hline h ⟨by linarith, le_rfl⟩
    have h2 : y h = mirrorFoot v P.ρ P.s := by
      rw [hy h ⟨by linarith, by linarith⟩, sub_self, abs_zero, zero_smul, add_zero]
    rw [h2, ← hbase, hfoot] at h1
    have h3 : h • ea = h • (-d) := by linear_combination (norm := module) -h1
    exact smul_right_injective Point hh.1.ne' h3
  obtain ⟨sm, hsm⟩ := exists_smoothCosineBelow (T := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨ε₀, hε₀, value⟩ := value v L P.row.key.skew c h r W e hv hc hW hedge hsign hslope hpar
    hh.1 (by linarith) hmirror sm (1 / 2) hsm (by norm_num) (by norm_num)
  have hσ := P.row.key.skewPos
  obtain ⟨bc, m, b1, b2, b3, b4, fits, reads⟩ :=
    hsec sm (1 / 2) hsm (by norm_num) (by norm_num) _ (lt_min hε₀ hσ)
  have howner := amplitude_eq_one hQ
  have hφ : |Real.pi / 2 - P.row.key.angle| < Real.pi / 2 := by
    have h1 := (tied_opening P hQ).2
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, Real.pi_pos]
  have hden : P.row.key.den (Real.tan (Real.pi / 2 - P.row.key.angle)) = 0 := by
    rw [← tied_frozen_angle P hQ hp]
    by_contra h0
    have h1 := hp
    rw [P.frozen_computed, areaFrozen, frozenOfAngle, dif_neg h0] at h1
    exact h1
  have hnu : P.row.key.nu = Real.pi / W.opening := by rw [Key.nu, hopening]
  have hsin : Real.sin (Real.pi * P.row.key.nu) ≠ 0 := by
    rw [hnu]
    exact hW.opening_sin
  obtain ⟨δ, hδ, circle⟩ := exists_tied_value_reading howner hQ hp hL hφ hden hsin hc
  have hm : ContDiff ℝ ∞ m := fits.numer_smooth
  have hq' : ContDiff ℝ ∞ (poleHalf W.sign bc) := fits.plane_smooth
  have hcentral : W.central = ![0, 0, 0] := by rw [WedgeEnd.central, hslope]
  have b5 : tsupport bc ⊆ Metric.ball ![0, 0, 0] P.row.key.skew := by
    rw [← hcentral]
    exact b2.trans (Metric.ball_subset_ball (min_le_right _ _))
  have b6 : bc =ᶠ[𝓝 ![0, 0, 0]] 1 := hcentral ▸ b3
  have b7 : ∀ u, poleCoord (-1) u ≠ 0 → m u =
      twoDensity P.row.key.nu (Real.pi / 2 - P.row.key.angle) (Real.pi / 2 - P.row.key.angle)
        bc u * (poleCoord (-1) u : ℂ) := by
    rwa [hsign, hout, hin, ← hnu] at b4
  have hsum (M : ℝ) : endSum L 0 P.row.key.skew c 1 m (poleHalf W.sign bc) M =
      endSum L 0 P.row.key.skew c 1 m (poleHalf (-1) bc) M := by rw [hsign]
  have growth (M : ℝ) : Measurable (endSum L 0 P.row.key.skew c 1 m (poleHalf W.sign bc) M) ∧
      ∃ (A : ℝ) (q : ℕ), ∀ l,
        ‖endSum L 0 P.row.key.skew c 1 m (poleHalf W.sign bc) M l‖ ≤ A * (1 + l ^ 2) ^ q := by
    have hsup : tsupport m ⊆ Metric.ball ![0, 0, 0] (P.row.key.skew / 1) := by
      rw [div_one]
      exact (tsupport_numer hm.continuous b7).trans b5
    obtain ⟨A1, A2⟩ := hc.endFirst_facts hm le_rfl hsup
    have hB := hc.endPlane_facts (bc := bc) (hsign ▸ hq') le_rfl (by rwa [div_one])
      (((M / (2 * Real.pi) : ℝ)) : ℂ)
    rw [hsum]
    exact endSum_growth L
      (A1.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_unit A2))
      (hB.1.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_unit hB.2))
  refine ⟨r, W.endLink sm m (poleHalf W.sign bc),
    fun M => endSum L 0 P.row.key.skew c 1 m (poleHalf W.sign bc) M, ?_, ?_,
    reads forbidden hiso hcomp B, growth, ⟨δ, hδ, fun χ hχ M ρ ε hρ => ?_⟩, fun R₀ hR₀ => ?_⟩
  · change W.base = y 0
    exact hbase
  · change W.frame 0 = ea
    rw [hframe, hea']
  · simp only [hsum]
    exact circle χ hχ bc m hm (hsign ▸ hq') b5 b6 b7 M ρ ε hρ
  obtain ⟨b₀, b₁, rb, size, c1, c2, hrb, hsize, c3, value⟩ := value bc m b1
    (b2.trans (Metric.ball_subset_ball (min_le_left _ _))) b3 b4 fits R₀ hR₀
  refine ⟨b₀, b₁, rb, size, c1, c2, hrb, hsize, c3,
    fun X S inner outer η₀ r₀ r₁ hη₀ E hS => ?_⟩
  obtain ⟨ℓ, hℓ, hℓs, st0, st1, -⟩ := E.step
  have horigin : S.origin = W.base := E.origin.trans hbase.symm
  have hframe0 : S.frame 0 = W.frame 0 := by rw [hS, hea', hframe]
  have hframe1 : S.frame 1 = W.frame 1 ∨ S.frame 1 = -W.frame 1 := by
    rw [E.across]
    exact hacross nv hnv hk hl
  exact value S inner outer E.flat.smooth_step E.flat.smooth_profile E.flat.compact_profile
    E.profile E.small horigin hframe0 hframe1 ⟨ℓ, hℓ, hℓs, st0, st1⟩

end HearingTetrahedra.Wave.RowEvaluation
