import HearingTetrahedra.Wave.RowEvaluation.OpticalRowStatements
import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndTight
import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPolygon

/-!
# The tight end sections of an optical band

On a straight window just before an active edge the band is straight on both sides of the
starting time, and the theorem on tight end sections applies to each of the two directed
families at each end.
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet
open HearingTetrahedra.FirstActive HearingTetrahedra.FourFacePaths
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- The rays of the period outside one carrier form a compact set. -/
private theorem isCompact_rays_outside (hv : AffineIndependent ℝ v) (hs : WaveShape v)
    (hL : 0 < L) (hfirst : (L : WithTop ℝ) ≤ firstActive v) {K : Set Path}
    (hK : K ∈ carriers v L) : IsCompact (rays v L \ K) := by
  obtain ⟨hfin, hdisj, hcomp⟩ := finiteCarriers v hv hs L hL hfirst
  have h : rays v L \ K = ⋃₀ (carriers v L \ {K}) := by
    ext y
    constructor
    · rintro ⟨hy, hyK⟩
      obtain ⟨K', hK', hyK'⟩ := exists_carrier hy
      exact ⟨K', ⟨hK', fun h => hyK (mem_singleton_iff.1 h ▸ hyK')⟩, hyK'⟩
    · rintro ⟨K', ⟨hK', hne⟩, hyK'⟩
      exact ⟨carrier_subset hK' hyK',
        fun hyK => (hdisj hK' hK (fun h => hne h)).le_bot ⟨hyK', hyK⟩⟩
  rw [h]
  exact (hfin.subset sdiff_subset).isCompact_sUnion fun K' hK' => hcomp K' hK'.1

/-- A family of rays which are translates of one of them in a window after an interior time runs
straight, with the same velocity, also shortly before this time. -/
private theorem exists_two_sided_window (hv : AffineIndependent ℝ v) {w : ℝ → Path}
    {t₀ τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) {n : Point} (hn : ‖n‖ = 1)
    (hfam : ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc t₀ (t₀ + τ),
      w s t = w 0 t + s • n ∧ w s t ∈ tetrahedronInterior v)
    (hray : ∀ s ∈ Icc 0 δ, PeriodicRay v L (w s)) :
    ∃ (e : Point) (μ d : ℝ), ‖e‖ = 1 ∧ 0 < μ ∧ 0 < d ∧ d ≤ δ ∧ μ ≤ τ ∧
      ∀ s ∈ Icc 0 d, ∀ t ∈ Icc (t₀ - μ) (t₀ - μ + 2 * μ),
        w s t = w 0 t₀ + (t - t₀) • e + s • n ∧ w s t ∈ tetrahedronInterior v := by
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have ht0 : t₀ ∈ Icc t₀ (t₀ + τ) := left_mem_Icc.2 (by linarith)
  obtain ⟨e, he, hline⟩ := exists_straight_window hv (hray 0 h0) hτ fun t ht => (hfam 0 h0 t ht).2
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (tetrahedronInterior v).isOpen _
    (hfam 0 h0 t₀ ht0).2
  obtain ⟨μ, hμ, hμρ, hμτ⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ ρ / 4 ∧ μ ≤ τ :=
    ⟨min (ρ / 4) τ, lt_min (by linarith) hτ, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨d, hd, hdρ, hdδ⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ ρ / 4 ∧ d ≤ δ :=
    ⟨min (ρ / 4) δ, lt_min (by linarith) hδ, min_le_left _ _, min_le_right _ _⟩
  refine ⟨e, μ, d, he, hμ, hd, hdδ, hμτ, fun s hs t ht => ?_⟩
  have hsδ : s ∈ Icc 0 δ := ⟨hs.1, hs.2.trans hdδ⟩
  have hin : ∀ u ∈ Icc (t₀ - μ) (t₀ - μ + 2 * μ), w s u ∈ tetrahedronInterior v := by
    intro u hu
    refine hball ?_
    have h1 : dist (w s u) (w s t₀) ≤ μ := by
      refine ((lipschitz_of_periodicRay (hray s hsδ)).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
      constructor <;> linarith [hu.1, hu.2]
    have h2 : dist (w s t₀) (w 0 t₀) ≤ d := by
      rw [(hfam s hsδ t₀ ht0).1, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2
    rw [Metric.mem_ball]
    linarith [dist_triangle (w s u) (w s t₀) (w 0 t₀)]
  obtain ⟨e', _, hline'⟩ := exists_straight_window hv (hray s hsδ) (show 0 < 2 * μ by linarith) hin
  -- the velocity is that of the end member
  have hee : e' = e := by
    have m1 : t₀ ∈ Icc (t₀ - μ) (t₀ - μ + 2 * μ) := ⟨by linarith, by linarith⟩
    have m2 : t₀ + μ ∈ Icc (t₀ - μ) (t₀ - μ + 2 * μ) := ⟨by linarith, by linarith⟩
    have m3 : t₀ + μ ∈ Icc t₀ (t₀ + τ) := ⟨by linarith, by linarith⟩
    have a1 := hline' t₀ m1
    have a2 := hline' (t₀ + μ) m2
    have a3 := (hfam s hsδ (t₀ + μ) m3).1
    rw [hline (t₀ + μ) m3, a2] at a3
    rw [(hfam s hsδ t₀ ht0).1] at a1
    have a4 : (t₀ + μ - (t₀ - μ)) • e' - (t₀ - (t₀ - μ)) • e' = (t₀ + μ - t₀) • e := by
      have h := congrArg₂ (· - ·) a3 a1.symm
      have l : w s (t₀ - μ) + (t₀ + μ - (t₀ - μ)) • e' -
          (w s (t₀ - μ) + (t₀ - (t₀ - μ)) • e') =
          (t₀ + μ - (t₀ - μ)) • e' - (t₀ - (t₀ - μ)) • e' := by abel
      rw [l] at h
      rw [h]
      abel
    rw [← sub_smul, show t₀ + μ - (t₀ - μ) - (t₀ - (t₀ - μ)) = μ by ring,
      show t₀ + μ - t₀ = μ by ring] at a4
    exact smul_right_injective Point hμ.ne' a4
  refine ⟨?_, hin t ht⟩
  have m1 : t₀ ∈ Icc (t₀ - μ) (t₀ - μ + 2 * μ) := ⟨by linarith, by linarith⟩
  have a1 := hline' t₀ m1
  rw [(hfam s hsδ t₀ ht0).1, hee] at a1
  rw [hline' t ht, hee]
  have a5 : w s (t₀ - μ) = w 0 t₀ + s • n - (t₀ - (t₀ - μ)) • e := by
    rw [a1, add_sub_cancel_right]
  rw [a5]
  module

/-- **The tight end sections of an optical band exist.** -/
theorem opticalTightSections : OpticalTightSections := by
  intro v hv hs L hL hfirst n rows census proper K hK carried x width endRow data α nv tA ξ₀
    hwin ξ hξ
  obtain ⟨i, b⟩ := α
  have hw : 0 < width := data.band.width_pos
  have hKrays := carrier_subset hK
  obtain ⟨Z, hZc, hZ⟩ : ∃ Z : ℝ → Path, Continuous Z ∧ ∀ s ∈ Icc 0 width, Z s = x s := by
    refine ⟨IccExtend hw.le ((Icc 0 width).domRestrict x), ?_, fun s hs => ?_⟩
    · exact (continuousOn_iff_continuous_domRestrict.1 data.continuous).Icc_extend'
    · rw [IccExtend_of_mem hw.le _ hs]
      rfl
  have hshift (y : Path) (a c : ℝ) : timeShift (timeShift y a) c = timeShift y (c + a) :=
    timeShift_timeShift y a c
  have hzero (y : Path) : timeShift y 0 = y :=
    ContinuousMap.ext fun u => by rw [timeShift_apply, add_zero]
  have hmove {y y' : Path} {c c' : ℝ} (h : timeShift y c = timeShift y' c') :
      y = timeShift y' (-c + c') := by
    have h' := congrArg (fun z => timeShift z (-c)) h
    simp only [hshift] at h'
    rwa [neg_add_cancel, hzero] at h'
  have hrr (y : Path) : reversePath (reversePath y) = y :=
    ContinuousMap.ext fun u => by
      change y (- -u) = y u
      rw [neg_neg]
  have hrs (y : Path) (c : ℝ) : reversePath (timeShift y c) = timeShift (reversePath y) (-c) :=
    ContinuousMap.ext fun u => by
      change y (-u + c) = y (-(u + -c))
      congr 1
      ring
  -- the two directed families, by the distance from the end
  let z : Fin 2 → ℝ → Path := ![Z, fun s => reversePath (Z s)]
  let g : ℝ → ℝ := fun s => if b then width - s else s
  have hg : Continuous g := by
    cases b
    · exact continuous_id
    · exact continuous_const.sub continuous_id
  have hgI (s : ℝ) (hs : s ∈ Icc 0 width) : g s ∈ Icc 0 width := by
    cases b
    · exact hs
    · exact ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  have hgg (s : ℝ) : g (g s) = s := by
    cases b
    · rfl
    · exact sub_sub_cancel _ _
  have hg0 : g 0 = endParam width b := by
    cases b
    · rfl
    · exact sub_zero _
  have hgdist (s : ℝ) (hs : 0 ≤ s) : |g s - endParam width b| = s := by
    cases b
    · change |s - 0| = s
      rw [sub_zero, abs_of_nonneg hs]
    · change |width - s - width| = s
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hs]
  have hzc (j : Fin 2) : Continuous (z j) := by
    fin_cases j
    · exact hZc
    · exact (ContinuousMap.continuous_precomp ⟨fun u : ℝ => -u, continuous_neg⟩).comp hZc
  have hz0 (s : ℝ) (hs : s ∈ Icc 0 width) : z 0 s = x s := hZ s hs
  have hz1 (s : ℝ) (hs : s ∈ Icc 0 width) : z 1 s = reversePath (x s) :=
    congrArg reversePath (hZ s hs)
  have hdir (j : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 width) : directedFamily x j s = z j s := by
    fin_cases j
    · change x s = z 0 s
      rw [hz0 s hs]
    · change reversePath (x s) = z 1 s
      rw [hz1 s hs]
  have hmem (j : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 width) (c : ℝ) : timeShift (z j s) c ∈ K := by
    rw [data.union]
    refine mem_iUnion₂.2 ⟨s, hs, ?_⟩
    fin_cases j
    · exact Or.inl ⟨c, by rw [← hz0 s hs]; rfl⟩
    · exact Or.inr ⟨c, by rw [← hz1 s hs]; rfl⟩
  have hper (j : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 width) : Function.Periodic (z j s) L := by
    have h := PeriodicRay.periodic (hKrays (hmem j s hs 0))
    rwa [hzero] at h
  have hcross (s : ℝ) (hs : s ∈ Icc 0 width) (t : ℝ) (ht : t ∈ Icc 0 width) (c c' : ℝ) :
      timeShift (z 0 s) c ≠ timeShift (z 1 t) c' := by
    intro h
    rw [hz0 s hs, hz1 t ht] at h
    exact data.disjoint s hs t ht ⟨-c' + c, (hmove h.symm).symm⟩
  have hinjz (j : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 width) (t : ℝ) (ht : t ∈ Icc 0 width)
      (h : z j t ∈ range (timeShift (z j s))) : s = t := by
    obtain ⟨c, hc⟩ := h
    fin_cases j
    · change timeShift (z 0 s) c = z 0 t at hc
      rw [hz0 s hs, hz0 t ht] at hc
      exact data.injective s hs t ht ⟨c, hc⟩
    · change timeShift (z 1 s) c = z 1 t at hc
      rw [hz1 s hs, hz1 t ht] at hc
      refine data.injective s hs t ht ⟨-c, ?_⟩
      have h' := congrArg reversePath hc
      rwa [hrs, hrr, hrr] at h'
  have hprimz (j : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 width) (c : ℝ)
      (hc : timeShift (z j s) c = z j s) : ∃ k : ℤ, c = (k : ℝ) * L := by
    fin_cases j
    · change timeShift (z 0 s) c = z 0 s at hc
      rw [hz0 s hs] at hc
      exact data.primitive s hs c hc
    · change timeShift (z 1 s) c = z 1 s at hc
      rw [hz1 s hs] at hc
      have h' := congrArg reversePath hc
      rw [hrs, hrr] at h'
      obtain ⟨k, hk⟩ := data.primitive s hs (-c) h'
      refine ⟨-k, ?_⟩
      push_cast
      linarith
  -- the window on both sides of the starting time
  obtain ⟨τ, δ, hτ, hδ, hfam⟩ := hwin.window ξ hξ
  obtain ⟨δ', hδ', hδδ, hδw⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ d ≤ width :=
    ⟨min δ width, lt_min hδ hw, min_le_left _ _, min_le_right _ _⟩
  have hsw (s : ℝ) (hs : s ∈ Icc 0 δ') : s ∈ Icc 0 width := ⟨hs.1, hs.2.trans hδw⟩
  have hray (s : ℝ) (hs : s ∈ Icc 0 δ') : PeriodicRay v L (z i (g s)) := by
    have h := hKrays (hmem i (g s) (hgI s (hsw s hs)) 0)
    rwa [hzero] at h
  have h0w : (0 : ℝ) ∈ Icc 0 width := ⟨le_rfl, hw.le⟩
  have hfamz : ∀ s ∈ Icc 0 δ', ∀ t ∈ Icc (tA - ξ) (tA - ξ + τ),
      z i (g s) t = z i (g 0) t + s • nv ∧ z i (g s) t ∈ tetrahedronInterior v := by
    intro s hs t ht
    have h := hfam (g s) (hgI s (hsw s hs)) (by rw [hgdist s hs.1]; exact hs.2.trans hδδ) t ht
    rwa [hdir i _ (hgI s (hsw s hs)), ← hg0, hdir i _ (hgI 0 h0w), hg0, hgdist s hs.1,
      ← hg0] at h
  obtain ⟨e, μ, d, he, hμ, hd, hdδ, _, hboth⟩ :=
    exists_two_sided_window (w := fun s => z i (g s)) hv hτ hδ' hwin.unit hfamz hray
  obtain ⟨t₀, ht₀⟩ : ∃ t : ℝ, t = tA - ξ := ⟨_, rfl⟩
  rw [← ht₀] at hboth
  have h0d : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have hend (t : ℝ) (ht : t ∈ Icc (t₀ - μ) (t₀ - μ + 2 * μ)) :
      z i (g 0) t = z i (g 0) t₀ + (t - t₀) • e := by
    have h := (hboth 0 h0d t ht).1
    rwa [zero_smul, add_zero] at h
  -- the velocity is orthogonal to the normal
  have horth : ⟪nv, e⟫ = 0 := by
    obtain ⟨e₁, _, ho, hline⟩ := hwin.line
    obtain ⟨σ, hσ, hσμ, hσξ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ μ ∧ σ ≤ ξ :=
      ⟨min μ ξ, lt_min hμ hξ.1, min_le_left _ _, min_le_right _ _⟩
    have key (t : ℝ) (ht : t ∈ Icc (tA - ξ₀) tA) :
        z i (g 0) t = z i (g 0) tA + (t - tA) • e₁ := by
      have h := hline t ht
      rwa [← hg0, hdir i _ (hgI 0 h0w)] at h
    have m1 := key t₀ ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
    have m2 := key (t₀ + σ) ⟨by linarith [hξ.2], by linarith⟩
    have m3 := hend (t₀ + σ) ⟨by linarith, by linarith⟩
    rw [m2, m1, add_sub_cancel_left] at m3
    have m4 : σ • e = σ • e₁ := by
      have h := congrArg (fun u => u - (z i (g 0) tA + (t₀ - tA) • e₁)) m3
      simp only [add_sub_cancel_left] at h
      rw [← h, show t₀ + σ - tA = (t₀ - tA) + σ by ring, add_smul]
      abel
    rw [smul_right_injective Point hσ.ne' m4]
    exact ho
  have E : BandEnd v (fun s => z i (g s)) width d (t₀ - μ) (2 * μ) e nv :=
    { strip_pos := hd
      strip_le := hdδ.trans hδw
      window_pos := by linarith
      unit_along := he
      unit_across := hwin.unit
      orthogonal := horth
      straight := fun s hs t ht => by
        rw [(hboth s hs t ht).1, hend (t₀ - μ) ⟨le_rfl, by linarith⟩]
        module
      inside := fun s hs t ht => (hboth s hs t ht).2 }
  -- the other rays
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij (s : ℝ) (hs : s ∈ Icc 0 width) (t : ℝ) (ht : t ∈ Icc 0 width) (c c' : ℝ) :
      timeShift (z i s) c ≠ timeShift (z j t) c' := by
    fin_cases i
    · exact hcross s hs t ht c c'
    · exact (hcross t ht s hs c' c).symm
  have hboth' (i' : Fin 2) : i' = i ∨ i' = j := by
    fin_cases i <;> fin_cases i' <;> simp [j]
  let F : Set Path := (fun p : ℝ × ℝ => timeShift (z j p.1) p.2) '' (Icc 0 width ×ˢ Icc 0 L)
  have hFc : IsCompact F :=
    (isCompact_Icc.prod isCompact_Icc).image (continuous_altitudePhaseFamily (hzc j))
  have hrest := isCompact_rays_outside hv hs hL hfirst.symm.le hK
  have hRrays : F ∪ (rays v L \ K) ⊆ rays v L := by
    rintro y (⟨⟨s, c⟩, ⟨hs, _⟩, rfl⟩ | hy)
    · exact hKrays (hmem j s hs c)
    · exact hy.1
  have hcover : ∀ y ∈ rays v L, y ∈ F ∪ (rays v L \ K) ∨
      ∃ s ∈ Icc 0 width, ∃ c, y = timeShift (z i (g s)) c := by
    intro y hy
    by_cases hyK : y ∈ K
    swap
    · exact Or.inl (Or.inr ⟨hy, hyK⟩)
    obtain ⟨i', s, hs, c, rfl⟩ : ∃ i' : Fin 2, ∃ s ∈ Icc 0 width, ∃ c,
        y = timeShift (z i' s) c := by
      rw [data.union] at hyK
      obtain ⟨s, hs, h⟩ := mem_iUnion₂.1 hyK
      rcases h with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨0, s, hs, c, by rw [hz0 s hs]⟩
      · exact ⟨1, s, hs, c, by rw [hz1 s hs]⟩
    rcases hboth' i' with h | h
    · subst i'
      exact Or.inr ⟨g s, hgI s hs, c, by rw [hgg]⟩
    · subst i'
      obtain ⟨c', hc', he''⟩ := timeShift_eq_compact_phase hL (hper j s hs) c
      exact Or.inl (Or.inl ⟨(s, c'), ⟨hs, hc'⟩, he''⟩)
  have hdisj : ∀ y ∈ F ∪ (rays v L \ K), ∀ s ∈ Icc 0 width, ∀ c,
      y ≠ timeShift (z i (g s)) c := by
    rintro y (⟨⟨t, c'⟩, ⟨ht, _⟩, rfl⟩ | hy) s hs c h
    · exact hij (g s) (hgI s hs) t ht c c' h.symm
    · exact hy.2 (h ▸ hmem i (g s) (hgI s hs) c)
  obtain ⟨r₀, hr₀, hsec⟩ := exists_tight_endSection (z := fun s => z i (g s))
    ((hzc i).comp hg) E hL (R := F ∪ (rays v L \ K)) (hFc.union hrest) hRrays hcover hdisj
    (fun s hs c => hKrays (hmem i (g s) (hgI s hs) c))
    (fun s hs t ht h => by
      have h' := congrArg g (hinjz i (g s) (hgI s hs) (g t) (hgI t ht) h)
      rwa [hgg, hgg] at h')
    (fun s hs c hc => hprimz i (g s) (hgI s hs) c hc)
  refine ⟨r₀, hr₀, fun r hr r₁ size hr₁ hsize => ?_⟩
  obtain ⟨ℓ, hℓ, hℓs, hℓμ⟩ : ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < size ∧ 2 * ℓ ≤ μ := by
    refine ⟨min (size / 2) (μ / 2), lt_min (by linarith) (by linarith),
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    linarith [min_le_right (size / 2) (μ / 2)]
  obtain ⟨X, P, inner, outer, η₀, hP, ho, _, hPo, hP0, hP1, hs0, hs1, _, hη₀, hflat⟩ :=
    hsec r₁ hr₁ ℓ hℓ
  obtain ⟨hf, htight⟩ := hflat η₀ ⟨hη₀, le_rfl⟩
  have hbase : t₀ - μ + 2 * μ / 2 = t₀ := by ring
  rw [hbase] at hPo htight
  have hy : endRay x width (i, b) (tA - ξ) = timeShift (z i (g 0)) t₀ := by
    change timeShift (directedFamily x i (endParam width b)) (tA - ξ) = _
    rw [← hg0, hdir i _ (hgI 0 h0w), ht₀]
  have hy0 : timeShift (z i (g 0)) t₀ 0 = z i (g 0) t₀ := by rw [timeShift_apply, zero_add]
  rw [hy]
  refine ⟨X, P, inner, outer, η₀, hη₀,
    { flat := hf
      profile := hP
      small := ho.trans hℓs
      origin := hPo.trans hy0.symm
      across := hP1
      step := ⟨ℓ, hℓ, hℓs, fun s h => hs0 s (by linarith), hs1, fun s h => ?_⟩
      tight := ⟨htight.near, fun y' hy' hc =>
        htight.full y' hy' fun t ht => (hc t ht).trans hr.2⟩ }⟩
  rw [timeShift_apply, hPo, hP0]
  rw [hend (s + t₀) ⟨by linarith [h.1], by linarith [h.2]⟩, add_sub_cancel_right]

end HearingTetrahedra.Wave.RowEvaluation
