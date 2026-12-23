import HearingTetrahedra.Wave.OrbitCover.StraightArcEndChart

/-!
# The straight windows before the active edges of an optical band

Near an end of the band the members are, after one common time shift, the members of the
straight family at the edge, and the parameter is the displacement. The family is made of
translates of the end ray on the segment before the edge and on the segment after it, which
gives the straight windows for both directions.
-/

noncomputable section

open Set Filter Metric
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

/-- Translates of a ray along a unit vector are interior in a window inside the interior, for all
small displacements. -/
theorem exists_window_displacement {y : Path} {cf : ℝ → Path} {S ε : ℝ} {m : Point} {lo hi c : ℝ}
    (hS : 0 < S) (hε : 0 < ε) (hc : 0 < c) (hm : ‖m‖ = 1)
    (inside : ∀ u ∈ Icc lo hi, y u ∈ tetrahedronInterior v) (away : ∀ u ∈ Icc lo hi, c ≤ |u|)
    (move : ∀ s ∈ Ico 0 S, ∀ u ∈ Icc lo hi, s < ε * |u| → cf s u = y u + s • m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ δ → ∀ u ∈ Icc lo hi,
      cf s u = y u + s • m ∧ cf s u ∈ tetrahedronInterior v := by
  have compact : IsCompact (y '' Icc lo hi) := isCompact_Icc.image y.continuous
  have sub : y '' Icc lo hi ⊆ (tetrahedronInterior v : Set Point) := by
    rintro _ ⟨u, hu, rfl⟩
    exact inside u hu
  obtain ⟨ρ, hρ, thick⟩ := compact.exists_thickening_subset_open
    (tetrahedronInterior v).isOpen sub
  refine ⟨min (min (S / 2) (ε * c / 2)) (ρ / 2),
    lt_min (lt_min (half_pos hS) (half_pos (mul_pos hε hc))) (half_pos hρ), fun s s0 hs u hu => ?_⟩
  have h1 : s ≤ S / 2 := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : s ≤ ε * c / 2 := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : s ≤ ρ / 2 := hs.trans (min_le_right _ _)
  have h4 : ε * c ≤ ε * |u| := mul_le_mul_of_nonneg_left (away u hu) hε.le
  have value := move s ⟨s0, by linarith⟩ u hu (by linarith [mul_pos hε hc])
  refine ⟨value, value ▸ thick ?_⟩
  refine mem_thickening_iff.mpr ⟨y u, mem_image_of_mem y hu, ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hm, mul_one, Real.norm_eq_abs,
    abs_of_nonneg s0]
  linarith

/-- **The windows at the first end of a straight band.** -/
theorem incomingWindow_zero {hv : AffineIndependent ℝ v} {hL : 0 < L} (hs : WaveShape v)
    (clock : firstActive v = (L : WithTop ℝ)) (row : PhysicalRow v hv L hL)
    (hi : OpticalTwoMirror row.row) {z : ℝ → Path} {width : ℝ} (hw : 0 < width)
    (hz : ContinuousOn z (Icc 0 width)) (hrays : ∀ s ∈ Icc 0 width, z s ∈ rays v L)
    (cart : ∀ t₀ : ℝ, z 0 t₀ ∈ tetrahedronInterior v →
      ∃ (m d : Point) (τ δ : ℝ), ‖m‖ = 1 ∧ ‖d‖ = 1 ∧ ⟪m, d⟫ = 0 ∧ 0 < τ ∧ 0 < δ ∧
        ∀ s ∈ Icc 0 width, |s - 0| ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
          z s t = z 0 t₀ + (t - t₀) • d + (s - 0) • m)
    (hcar : Carries v L (range (timeShift (z 0))) row.contact) (d : Fin 2) :
    ∃ (m : Point) (tA ξ₀ : ℝ), IncomingWindow v z width false d m tA ξ₀ := by
  have h0I : (0 : ℝ) ∈ Icc 0 width := ⟨le_rfl, hw.le⟩
  obtain ⟨a, S, cf, m, e, t₁, t₂, F⟩ := exists_endStraight_of_carries row hi (hrays 0 h0I) hcar
  set y := timeShift (z 0) a with hy
  have prim := exists_int_of_period hv hs hL clock.ge
    (periodicRay_shiftPath (hrays 0 h0I) a)
  have shiftc : Continuous fun w : Path => timeShift w a :=
    continuous_timeShift_pair.comp (continuous_id.prodMk continuous_const)
  have tend : Tendsto (fun s => timeShift (z s) a) (𝓝[Icc 0 width] 0) (𝓝 y) :=
    shiftc.continuousAt.comp_continuousWithinAt (hz 0 h0I)
  have claim := F.eventually_eq hL prim tend hrays S ⟨F.length, le_rfl⟩
  set τ₀ := (t₁ + t₂) / 2 with hτ₀
  have w0 : τ₀ ∈ Icc t₁ t₂ := ⟨by linarith [F.window], by linarith [F.window]⟩
  have zero0 : (0 : ℝ) ∈ Ico 0 S := ⟨le_rfl, F.length⟩
  -- the parameter is the displacement
  have int : z 0 (τ₀ + a) ∈ tetrahedronInterior v := by
    have h1 := (F.translate 0 zero0 τ₀ w0).2
    rwa [F.zero] at h1
  obtain ⟨n', d', τ, δ, hn', hd', hnd', hτ, hδ, chart⟩ := cart (τ₀ + a) int
  have same : d' = e := by
    set k := min τ ((t₂ - t₁) / 2) with hk
    have k0 : 0 < k := lt_min hτ (half_pos (sub_pos.mpr F.window))
    have k1 : k ≤ τ := min_le_left _ _
    have k2 : k ≤ (t₂ - t₁) / 2 := min_le_right _ _
    have h1 := chart 0 h0I (by rw [sub_zero, abs_zero]; exact hδ.le) (τ₀ + a + k)
      ⟨by linarith, by linarith⟩
    have w1 : τ₀ + k ∈ Icc t₁ t₂ := ⟨by linarith [w0.1], by linarith⟩
    have h2 : z 0 (τ₀ + a + k) = y (τ₀ + k) := by
      change z 0 (τ₀ + a + k) = z 0 (τ₀ + k + a)
      rw [add_right_comm]
    have h3 : z 0 (τ₀ + a) = y τ₀ := rfl
    rw [h2, h3, F.line _ w1, F.line _ w0, sub_self, zero_smul, add_zero,
      add_sub_cancel_left] at h1
    refine smul_right_injective Point k0.ne' (add_left_cancel (a := y t₁ + (τ₀ - t₁) • e) ?_)
    change y t₁ + (τ₀ - t₁) • e + k • d' = y t₁ + (τ₀ - t₁) • e + k • e
    rw [← h1]
    module
  subst d'
  have small : ∀ᶠ s in 𝓝[Icc 0 width] 0, s ∈ Ico 0 S ∧ ∀ u, z s (u + a) = cf s u := by
    set A' : ℝ → ℝ := fun s => ⟪z s (τ₀ + a) - y τ₀, e⟫ with hA
    set B : ℝ → ℝ := fun s => ⟪z s (τ₀ + a) - y τ₀, m⟫ with hB
    have at0 : z 0 (τ₀ + a) - y τ₀ = 0 := sub_eq_zero.mpr rfl
    have evals : ContinuousWithinAt (fun s => z s (τ₀ + a)) (Icc 0 width) 0 :=
      (continuous_eval_const (τ₀ + a)).continuousAt.comp_continuousWithinAt (hz 0 h0I)
    have Ac : Tendsto A' (𝓝[Icc 0 width] 0) (𝓝 0) := by
      have h1 : Tendsto (fun s => ⟪z s (τ₀ + a) - y τ₀, e⟫) (𝓝[Icc 0 width] 0)
          (𝓝 ⟪z 0 (τ₀ + a) - y τ₀, e⟫) := (evals.sub_const (y τ₀)).inner tendsto_const_nhds
      rwa [at0, inner_zero_left] at h1
    have Bc : Tendsto B (𝓝[Icc 0 width] 0) (𝓝 0) := by
      have h1 : Tendsto (fun s => ⟪z s (τ₀ + a) - y τ₀, m⟫) (𝓝[Icc 0 width] 0)
          (𝓝 ⟪z 0 (τ₀ + a) - y τ₀, m⟫) := (evals.sub_const (y τ₀)).inner tendsto_const_nhds
      rwa [at0, inner_zero_left] at h1
    have nearA : ∀ᶠ s in 𝓝[Icc 0 width] 0, |A' s| < min τ ((t₂ - t₁) / 2) := by
      filter_upwards [Ac (ball_mem_nhds 0 (lt_min hτ (half_pos (sub_pos.mpr F.window))))]
        with s hs'
      rwa [mem_preimage, mem_ball, Real.dist_eq, sub_zero] at hs'
    have nears : ∀ᶠ s in 𝓝[Icc 0 width] (0 : ℝ), |s - 0| < δ :=
      mem_nhdsWithin_of_mem_nhds (by
        filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with s hs'
        rwa [mem_ball, Real.dist_eq] at hs')
    filter_upwards [claim, nearA, nears, self_mem_nhdsWithin] with s hc ha hsδ hsI
    obtain ⟨Bs, val⟩ := hc
    change B s ∈ Ico 0 S at Bs
    change ∀ u, z s (u + (a - A' s)) = cf (B s) u at val
    have le := abs_lt.mp ha
    have m1 := min_le_left τ ((t₂ - t₁) / 2)
    have m2 := min_le_right τ ((t₂ - t₁) / 2)
    have w1 : τ₀ + A' s ∈ Icc t₁ t₂ := ⟨by linarith [le.1], by linarith [le.2]⟩
    have h1 : z s (τ₀ + a) = y τ₀ + A' s • e + B s • m := by
      have h2 := val (τ₀ + A' s)
      rw [show τ₀ + A' s + (a - A' s) = τ₀ + a by ring] at h2
      rw [h2, (F.translate _ Bs _ w1).1, F.line _ w1, F.line _ w0]
      module
    have h2 := chart s hsI hsδ.le (τ₀ + a) ⟨by linarith, by linarith⟩
    rw [sub_self, zero_smul, add_zero, sub_zero, h1] at h2
    have h3 : z 0 (τ₀ + a) = y τ₀ := rfl
    rw [h3, add_assoc] at h2
    have key : A' s • e + B s • m = s • n' := add_left_cancel h2
    have A0 : A' s = 0 := by
      have h4 := congrArg (fun x => ⟪x, e⟫) key
      simp only [inner_add_left, real_inner_smul_left] at h4
      rw [F.orth, hnd', real_inner_self_eq_norm_sq, F.norm_dir] at h4
      linarith
    have B0 : B s = s := by
      rw [A0, zero_smul, zero_add] at key
      have h4 := congrArg norm key
      rwa [norm_smul, norm_smul, F.norm_band, hn', mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg Bs.1, abs_of_nonneg hsI.1] at h4
    rw [B0] at Bs val
    rw [A0, sub_zero] at val
    exact ⟨Bs, val⟩
  obtain ⟨δ₀, hδ₀, good⟩ := Metric.mem_nhdsWithin_iff.mp small
  have member (s : ℝ) (hsI : s ∈ Icc 0 width) (hsd : s ≤ δ₀ / 2) :
      s ∈ Ico 0 S ∧ ∀ u, z s (u + a) = cf s u := by
    refine good ⟨?_, hsI⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hsI.1]
    linarith
  -- the two segments at the edge
  obtain ⟨p, g, r, ε, np, ng, gp, r0, ε0, inner, back, forth, before, after⟩ := F.corner
  obtain ⟨i, j, ij, bi, bj⟩ := F.edge
  have h00 : (0 : ℝ) ∈ Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  -- windows for the two directions
  have window (lo hi' c : ℝ) (n : Point) (hn : ‖n‖ = 1) (hc : 0 < c)
      (sub : ∀ u ∈ Icc lo hi', |u| ≤ r) (away : ∀ u ∈ Icc lo hi', c ≤ |u|)
      (move : ∀ s ∈ Ico 0 S, ∀ u ∈ Icc lo hi', s < ε * |u| → cf s u = y u + s • n) :
      ∃ δ' : ℝ, 0 < δ' ∧ ∀ s ∈ Icc 0 width, s ≤ δ' → ∀ u ∈ Icc lo hi',
        z s (u + a) = z 0 (u + a) + s • n ∧ z s (u + a) ∈ tetrahedronInterior v := by
    obtain ⟨δ', hδ', key⟩ := exists_window_displacement (v := v) (y := y) F.length ε0 hc hn
      (fun u hu => inner u (sub u hu) (abs_pos.mp (hc.trans_le (away u hu)))) away move
    refine ⟨min δ' (δ₀ / 2), lt_min hδ' (half_pos hδ₀), fun s hsI hsle u hu => ?_⟩
    obtain ⟨-, val⟩ := member s hsI (hsle.trans (min_le_right _ _))
    rw [val]
    exact key s hsI.1 (hsle.trans (min_le_left _ _)) u hu
  by_cases hd : d = 0
  · have fam (s : ℝ) : directedFamily z d s = z s := if_pos hd
    refine ⟨g, a, r,
      { pos := r0
        unit := ng
        edge := ⟨i, j, ij, ?_, ?_⟩
        line := ⟨p, np, gp, fun t ht => ?_⟩
        window := fun ξ hξ => ?_ }⟩
    · rw [fam]
      change bary v i (z 0 a) = 0
      rwa [show y 0 = z 0 a from congrArg (z 0) (zero_add a)] at bi
    · rw [fam]
      change bary v j (z 0 a) = 0
      rwa [show y 0 = z 0 a from congrArg (z 0) (zero_add a)] at bj
    · rw [fam]
      change z 0 t = z 0 a + (t - a) • p
      have h1 := back (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      change z 0 (t - a + a) = z 0 (0 + a) + (t - a) • p at h1
      rwa [sub_add_cancel, zero_add] at h1
    have abs_eq (u : ℝ) (hu : u ∈ Icc (-ξ) (-ξ + ξ / 2)) : |u| = -u :=
      abs_of_nonpos (by linarith [hu.2, hξ.1])
    obtain ⟨δ', hδ', key⟩ := window (-ξ) (-ξ + ξ / 2) (ξ / 2) g ng (half_pos hξ.1)
      (fun u hu => by rw [abs_eq u hu]; linarith [hu.1, hξ.2])
      (fun u hu => by rw [abs_eq u hu]; linarith [hu.2])
      (fun s hs u hu hsε => by
        rw [abs_eq u hu] at hsε
        exact before s hs u ⟨by linarith [hu.1, hξ.2], by linarith [hu.2, hξ.1]⟩ hsε)
    refine ⟨ξ / 2, δ', half_pos hξ.1, hδ', fun s hsI hsd t ht => ?_⟩
    change |s - 0| ≤ δ' at hsd
    rw [sub_zero, abs_of_nonneg hsI.1] at hsd
    have h1 := key s hsI hsd (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [sub_add_cancel] at h1
    change directedFamily z d s t = directedFamily z d 0 t + |s - 0| • g ∧ _
    rw [fam, fam, sub_zero, abs_of_nonneg hsI.1]
    exact h1
  · have fam (s t : ℝ) : directedFamily z d s t = z s (-t) := by
      rw [directedFamily, if_neg hd]
      rfl
    have atA : directedFamily z d 0 (-a) = y 0 := by
      rw [fam, neg_neg]
      exact (congrArg (z 0) (zero_add a)).symm
    refine ⟨m, -a, r,
      { pos := r0
        unit := F.norm_band
        edge := ⟨i, j, ij, ?_, ?_⟩
        line := ⟨-e, by rw [norm_neg, F.norm_dir], by rw [inner_neg_right, F.orth, neg_zero],
          fun t ht => ?_⟩
        window := fun ξ hξ => ?_ }⟩
    · change bary v i (directedFamily z d 0 (-a)) = 0
      rw [atA]
      exact bi
    · change bary v j (directedFamily z d 0 (-a)) = 0
      rw [atA]
      exact bj
    · change directedFamily z d 0 t = directedFamily z d 0 (-a) + (t - -a) • -e
      rw [atA, fam]
      have h1 := forth (-t - a) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      change z 0 (-t - a + a) = y 0 + (-t - a) • e at h1
      rw [sub_add_cancel] at h1
      rw [h1]
      module
    have abs_eq (u : ℝ) (hu : u ∈ Icc (ξ - ξ / 2) ξ) : |u| = u :=
      abs_of_nonneg (by linarith [hu.1, hξ.1])
    obtain ⟨δ', hδ', key⟩ := window (ξ - ξ / 2) ξ (ξ / 2) m F.norm_band (half_pos hξ.1)
      (fun u hu => by rw [abs_eq u hu]; linarith [hu.2, hξ.2])
      (fun u hu => by rw [abs_eq u hu]; linarith [hu.1])
      (fun s hs u hu hsε => by
        rw [abs_eq u hu] at hsε
        exact after s hs u ⟨by linarith [hu.1, hξ.1], by linarith [hu.2, hξ.2]⟩ hsε)
    refine ⟨ξ / 2, δ', half_pos hξ.1, hδ', fun s hsI hsd t ht => ?_⟩
    change |s - 0| ≤ δ' at hsd
    rw [sub_zero, abs_of_nonneg hsI.1] at hsd
    have h1 := key s hsI hsd (-t - a) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [sub_add_cancel] at h1
    change directedFamily z d s t = directedFamily z d 0 t + |s - 0| • m ∧ _
    rw [fam, fam, sub_zero, abs_of_nonneg hsI.1]
    exact h1

/-- **The straight windows before the active edges of an optical band.** -/
theorem opticalIncomingWindows : OpticalIncomingWindows := by
  intro v hv hs L hL clock n rows census proper z width band hz hrays law cart i b hi hcar d
  have hw := band.width_pos
  cases b
  · exact incomingWindow_zero hs clock (rows i) hi hw hz hrays
      (cart 0 ⟨le_rfl, hw.le⟩) hcar d
  -- the last end is the first end of the reflected band
  set z' : ℝ → Path := fun s => z (width - s) with hz'
  have mem (s : ℝ) (h : s ∈ Icc 0 width) : width - s ∈ Icc 0 width :=
    ⟨by linarith [h.2], by linarith [h.1]⟩
  have cont : ContinuousOn z' (Icc 0 width) :=
    hz.comp (continuousOn_const.sub continuousOn_id) mem
  have cart' (t₀ : ℝ) (int : z' 0 t₀ ∈ tetrahedronInterior v) :
      ∃ (m c : Point) (τ δ : ℝ), ‖m‖ = 1 ∧ ‖c‖ = 1 ∧ ⟪m, c⟫ = 0 ∧ 0 < τ ∧ 0 < δ ∧
        ∀ s ∈ Icc 0 width, |s - 0| ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
          z' s t = z' 0 t₀ + (t - t₀) • c + (s - 0) • m := by
    have e0 : z' 0 = z width := by simp only [hz', sub_zero]
    rw [e0] at int
    obtain ⟨m, c, τ, δ, hm, hc, hmc, hτ, hδ, h⟩ := cart width ⟨hw.le, le_rfl⟩ t₀ int
    refine ⟨-m, c, τ, δ, by rwa [norm_neg], hc, by rw [inner_neg_left, hmc, neg_zero], hτ, hδ,
      fun s hsI hsd t ht => ?_⟩
    have close : |width - s - width| ≤ δ := by
      rwa [show width - s - width = -(s - 0) by ring, abs_neg]
    have h1 := h (width - s) (mem s hsI) close t ht
    rw [e0]
    change z (width - s) t = _
    rw [h1]
    module
  have hcar' : Carries v L (range (timeShift (z' 0))) (rows i).contact := by
    simp only [hz', sub_zero]
    exact hcar
  obtain ⟨m, tA, ξ₀, W⟩ := incomingWindow_zero hs clock (rows i) hi hw cont
    (fun s h => hrays _ (mem s h)) cart' hcar' d
  have fam (s : ℝ) : directedFamily z' d s = directedFamily z d (width - s) := rfl
  have end0 : directedFamily z' d (endParam width false) =
      directedFamily z d (endParam width true) := by
    rw [fam]
    exact congrArg (directedFamily z d) (sub_zero width)
  refine ⟨m, tA, ξ₀,
    { pos := W.pos
      unit := W.unit
      edge := by rw [← end0]; exact W.edge
      line := by rw [← end0]; exact W.line
      window := fun ξ hξ => ?_ }⟩
  obtain ⟨τ, δ, hτ, hδ, h⟩ := W.window ξ hξ
  refine ⟨τ, δ, hτ, hδ, fun s hsI hsd t ht => ?_⟩
  have dist_eq : |width - s - endParam width false| = |s - endParam width true| := by
    change |width - s - 0| = |s - width|
    rw [sub_zero, abs_sub_comm]
  have h1 := h (width - s) (mem s hsI) (dist_eq ▸ hsd) t ht
  rw [end0, dist_eq, fam, sub_sub_cancel] at h1
  exact h1

end HearingTetrahedra.Wave.OrbitCover
