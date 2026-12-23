import HearingTetrahedra.Wave.RowEvaluation.BandPieceRays
import HearingTetrahedra.Wave.RowEvaluation.RemainderTrace

/-!
# The chain of a piece of a band

The rays of one piece have physical chains that agree up to motions of the marks. The neighbours
of a ray give a parallel transverse field along its chain. The trace of the piece is, up to rapid
decay, minus the free chain of any one of its rays, and it decays rapidly if there is no ray.
-/

noncomputable section

open Filter Function MeasureTheory Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {m : ℕ} {ι : Type*} {L width σ : ℝ} {z : ι → ℝ → Path}
  {Φ : MarkedPoint m → ℝ} {η δ d₀ ρ : ℝ}

/-- A time shift of a band ray is a band ray. -/
theorem BandRay.timeShift {y : Path} (h : BandRay v y) (c : ℝ) : BandRay v (timeShift y c) := by
  refine ⟨?_, fun t => ?_, fun t => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have h1 := h.lipschitz.dist_le_mul (a + c) (b + c)
    rwa [dist_add_right] at h1
  · obtain ⟨M, hM, δ, hδ, h1⟩ := h.law (t + c)
    refine ⟨M, hM, δ, hδ, fun s hs u hu => ?_⟩
    have h2 := h1 (s + c) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (u + c)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rwa [add_sub_add_right_eq_sub] at h2
  · refine (h.enters (t + c)).mono fun s hs => ?_
    rw [timeShift_apply, add_right_comm]
    exact hs

/-- A ray of a piece with its physical chain. The ray has the parameter `s` and the phase `φ` in
the directed family of the piece, and it visits the tuple `ζ`. -/
structure PieceRay {P : RemainderPiece v m (bandCore width σ z) Φ η δ d₀} (C : PieceCenter P ρ)
    (L : ℝ) (ζ : MarkedPoint m) (s φ : ℝ) (d : Fin (m + 1) → Point)
    (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) : Prop where
  /-- The total delay. -/
  length : ∑ j, ζ.2 j = L
  /-- The delays are positive. -/
  delay_pos : ∀ j, 0 < ζ.2 j
  /-- The parameter is in the core. -/
  s_mem : s ∈ Icc σ (width - σ)
  /-- The positions. -/
  visits : PeriodicTrace.Visits (timeShift (z C.i s) φ) ζ
  /-- The ray follows the image law. -/
  ray : BandRay v (timeShift (z C.i s) φ)
  /-- The delays are near those of the base ray. -/
  near_delay : ∑ j, |ζ.2 j - P.delays j| ≤ P.κ
  /-- The position at the mark in the interior is near that of the base ray. -/
  near_mark : ‖ζ.1 C.a - P.base (markTime P.delays C.a)‖ ≤ P.κ
  /-- The parameter is near that of the base ray. -/
  near_s : |s - C.s| ≤ P.κ
  /-- The phase is near that of the base ray. -/
  near_φ : |φ - C.φ + (markTime ζ.2 C.a - markTime P.delays C.a)| ≤ P.κ
  /-- The position at the mark in the interior. -/
  mark : ζ.1 C.a = P.base (markTime P.delays C.a) +
    (φ - C.φ + (markTime ζ.2 C.a - markTime P.delays C.a)) • C.c + (s - C.s) • C.n
  /-- The physical chain. -/
  chain : CyclicChain v P.q ζ.1 d ζ.2 M
  /-- The velocities of the chain are those of the ray. -/
  leaves : ∀ j, Leaves (timeShift (z C.i s) φ) (markTime ζ.2 j) (d j)
  /-- The velocity at the mark in the interior. -/
  velocity : d C.a = C.c
  /-- The sign. -/
  sign : ∏ j, motionDet (M j) = -1
  /-- The gaps stay in their balls. -/
  ball : ∀ j, ∀ u ∈ Icc 0 (ζ.2 j),
    timeShift (z C.i s) φ (markTime ζ.2 j + u) ∈ Metric.ball (P.q j) (P.R j)
  /-- The positions stay well inside the balls of the marks. -/
  position : ∀ j, ζ.1 j ∈ Metric.closedBall (P.p j) (3 * P.r j / 4)

/-- **Every visiting ray of a piece has a physical chain.** -/
theorem PieceCenter.exists_pieceRay (hv : AffineIndependent ℝ v) (hσ : 0 < σ)
    (hz : DirectedBand v L width z) (hB : BandScale v L width z d₀ δ ρ) (hη : 0 < η)
    {P : RemainderPiece v m (bandCore width σ z) Φ η δ d₀} (C : PieceCenter P ρ)
    (hΦ : SeesBand v L δ (bandCore width σ z) (tsupport P.u))
    {ζ : MarkedPoint m} (hζ : ζ ∈ tsupport P.u) {y : Path} (hy : PeriodicRay v (∑ j, ζ.2 j) y)
    (hvis : PeriodicTrace.Visits y ζ) :
    ∃ s φ d M, y = timeShift (z C.i s) φ ∧ PieceRay C L ζ s φ d M := by
  obtain ⟨hL, s, hs, φ, rfl, h1, h2, h3⟩ := C.exists_parameters hσ.le hz hB hΦ hζ hy hvis
  have hs0 : s ∈ Ioo 0 width := ⟨hσ.trans_le hs.1, by linarith [hs.2]⟩
  have hray := (hz.member C.i s hs0).timeShift φ
  have hT := P.tupleBalls hη
  have hpos (j) := (P.delay_mem ζ hζ j).1
  have hball (j) (u) (hu : u ∈ Icc 0 (ζ.2 j)) :
      timeShift (z C.i s) φ (markTime ζ.2 j + u) ∈ Metric.ball (P.q j) (P.R j) := by
    refine P.inner j (Metric.mem_ball.mpr ?_)
    have h4 := hray.lipschitz.dist_le_mul (markTime ζ.2 j + u) (markTime ζ.2 j)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hu.1] at h4
    have h5 := Metric.mem_closedBall.mp (P.mem_closedBall hζ j)
    rw [hvis j] at h5
    linarith [dist_triangle (timeShift (z C.i s) φ (markTime ζ.2 j + u))
      (timeShift (z C.i s) φ (markTime ζ.2 j)) (P.p j), hu.2, (P.delay_mem ζ hζ j).2,
      P.radius_pos j]
  obtain ⟨d, M, hM, hd, -⟩ := hray.exists_chain hv (PeriodicRay.periodic hy)
    (fun j => (hpos j).le) hT.gap hball
  have hvis' : (fun j => timeShift (z C.i s) φ (markTime ζ.2 j)) = ζ.1 :=
    funext fun j => (hvis j).symm
  have hρ := hB.pos
  have h30 := h3 0 (by rw [abs_zero]; positivity)
  rw [add_zero, add_zero] at h30
  have hmark := (hvis C.a).trans h30
  refine ⟨s, φ, d, M, rfl,
    { length := hL
      delay_pos := hpos
      s_mem := hs
      visits := hvis
      ray := hray
      near_delay := P.delay_near ζ hζ
      near_mark := P.deep_near ζ hζ C.a C.deep
      near_s := h1
      near_φ := h2
      mark := hmark
      chain := hvis' ▸ hM
      leaves := hd
      velocity := (hd C.a).unique ⟨C.norm_c, ρ / 4, by positivity, fun u hu => ?_⟩
      sign := hz.prod_motionDet hv hs0 hL hpos hT.gap hray hball hM hd
      ball := hball
      position := P.mem_closedBall hζ }⟩
  rw [h3 u (by rw [abs_of_nonneg hu.1]; exact hu.2), h30]
  module

/-- The difference of the times of two tuples of one length grows by the difference of the
delays, also after the last mark. -/
theorem markTime_sub_add_one {t t' : Fin (m + 1) → ℝ} (h : ∑ j, t j = ∑ j, t' j)
    (j : Fin (m + 1)) : markTime t' (j + 1) - markTime t (j + 1) =
      markTime t' j - markTime t j + (t' j - t j) := by
  induction j using Fin.lastCases with
  | last =>
    have h1 := delay_eq_next t (Fin.last m)
    have h2 := delay_eq_next t' (Fin.last m)
    rw [dif_neg (by simp)] at h1 h2
    have h3 (s : Fin (m + 1) → ℝ) : markTime s (0 : Fin (m + 1)) = 0 := by
      rw [markTime, show Finset.Iio (0 : Fin (m + 1)) = ∅ from rfl, Finset.sum_empty]
    rw [Fin.last_add_one, h3, h3]
    linarith
  | cast j =>
    rw [Fin.coeSucc_eq_succ, markTime_succ, markTime_succ]
    ring

variable {P : RemainderPiece v m (bandCore width σ z) Φ η δ d₀} {C : PieceCenter P ρ}
  {ζ ζ' : MarkedPoint m} {s s' φ φ' : ℝ} {d d' : Fin (m + 1) → Point}
  {M M' : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}

/-- Small displacements of the marks of a ray of a piece stay in the balls. -/
theorem PieceRay.room (h : PieceRay C L ζ s φ d M) (j : Fin (m + 1)) (w : Point)
    (hw : ‖w‖ ≤ 4 * P.κ) : ζ.1 j + w ∈ Metric.ball (P.p j) (P.r j) := by
  have h1 := Metric.mem_closedBall.mp (h.position j)
  rw [Metric.mem_ball]
  have h2 : dist (ζ.1 j + w) (ζ.1 j) ≤ 4 * P.κ := by
    rwa [dist_eq_norm, add_sub_cancel_left]
  linarith [dist_triangle (ζ.1 j + w) (ζ.1 j) (P.p j), P.scale_le j, P.radius_pos j]

/-- There is no mirror at the mark in the interior. -/
theorem PieceCenter.faces (C : PieceCenter P ρ) : contactFaces v (P.p C.a) = ∅ := by
  rw [P.faces_mark, P.deep_free C.a C.deep]

/-- The neighbours of a ray in its family are its translates in the unfolded picture. -/
theorem PieceRay.eventually_neighbour (hv : AffineIndependent ℝ v) (hσ : 0 < σ)
    (hz : DirectedBand v L width z) (hB : BandScale v L width z d₀ δ ρ) (hη : 0 < η)
    (h : PieceRay C L ζ s φ d M) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), ∃ w : Fin (m + 1) → Point, w C.a = β • C.n ∧
      (∀ j, (M j).linearIsometryEquiv (w (j + 1)) = w j) ∧
      ∀ j, ∀ u ∈ Icc 0 (ζ.2 j), timeShift (z C.i (s + β)) φ (markTime ζ.2 j + u) =
        fold v (P.q j) (ζ.1 j + w j + u • d j) := by
  have hT := P.tupleBalls hη
  have hρ := hB.pos
  have hκρ : P.κ ≤ ρ / 4 := by
    linarith [P.scale_le C.a, P.radius_le C.a, P.scale_pos, hB.fine]
  have hs0 : s ∈ Ioo 0 width := ⟨hσ.trans_le h.s_mem.1, by linarith [h.s_mem.2]⟩
  -- room in the balls of the gaps, uniformly along the ray
  have hroom : ∃ ε : ℝ, 0 < ε ∧ ∀ j, ∀ u ∈ Icc 0 (ζ.2 j), ∀ x : Point,
      dist x (timeShift (z C.i s) φ (markTime ζ.2 j + u)) ≤ ε →
        x ∈ Metric.ball (P.q j) (P.R j) := by
    have h1 (j : Fin (m + 1)) : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc 0 (ζ.2 j), ∀ x : Point,
        dist x (timeShift (z C.i s) φ (markTime ζ.2 j + u)) ≤ ε →
          x ∈ Metric.ball (P.q j) (P.R j) := by
      have hc : IsCompact ((fun u => timeShift (z C.i s) φ (markTime ζ.2 j + u)) ''
          Icc 0 (ζ.2 j)) := isCompact_Icc.image (by fun_prop)
      obtain ⟨ε, hε, h2⟩ := hc.exists_cthickening_subset_open Metric.isOpen_ball
        (image_subset_iff.mpr (h.ball j))
      refine ⟨ε, hε, fun u hu x hx => h2 ?_⟩
      exact Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hu) hx
    choose ε hε h2 using h1
    obtain ⟨j₀, -, h3⟩ := Finset.univ.exists_min_image ε Finset.univ_nonempty
    exact ⟨ε j₀, hε j₀, fun j u hu x hx => h2 j u hu x (hx.trans (h3 j (Finset.mem_univ _)))⟩
  obtain ⟨ε, hε, hroom⟩ := hroom
  have hsize : ∀ᶠ β in 𝓝[>] (0 : ℝ), β ∈ Ioo 0 (min (min (ρ / 4) (4 * P.κ)) (width - s)) :=
    Ioo_mem_nhdsGT (lt_min (lt_min (by positivity) (by linarith [P.scale_pos]))
      (by linarith [hs0.2]))
  have hclose : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∀ u ∈ Icc 0 L, dist (z C.i (s + β) (φ + u)) (z C.i s (φ + u)) ≤ ε := by
    have h1 : Tendsto (z C.i) (𝓝[Icc 0 width] s) (𝓝 (z C.i s)) :=
      hz.continuousOn C.i s ⟨hs0.1.le, hs0.2.le⟩
    have h2 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h1
      (Icc φ (φ + L)) isCompact_Icc
    have h3 := Metric.tendstoUniformlyOn_iff.mp h2 ε hε
    have h4 : Tendsto (fun β : ℝ => s + β) (𝓝[>] 0) (𝓝[Icc 0 width] s) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous fun β : ℝ => s + β := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [hsize] with β hβ
        have := hβ.2.trans_le (min_le_right _ _)
        exact ⟨by linarith [hs0.1, hβ.1], by linarith⟩
    filter_upwards [h4.eventually h3] with β h5 u hu
    rw [dist_comm]
    exact (h5 (φ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).le
  filter_upwards [hsize, hclose] with β hβs hβ
  have hβ0 := hβs.1
  have hβρ : β ≤ ρ / 4 := hβs.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hβκ : β ≤ 4 * P.κ := hβs.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsβ : s + β ∈ Ioo 0 width :=
    ⟨by linarith [hs0.1], by linarith [hβs.2.trans_le (min_le_right _ _)]⟩
  have hray := (hz.member C.i (s + β) hsβ).timeShift φ
  have hrays := hz.rays_mem C.i _ ⟨hsβ.1.le, hsβ.2.le⟩
  have hper : Function.Periodic (timeShift (z C.i (s + β)) φ) (∑ j, ζ.2 j) := fun u => by
    rw [timeShift_apply, timeShift_apply, h.length, add_right_comm]
    exact PeriodicRay.periodic hrays _
  have hball (j) (u) (hu : u ∈ Icc 0 (ζ.2 j)) :
      timeShift (z C.i (s + β)) φ (markTime ζ.2 j + u) ∈ Metric.ball (P.q j) (P.R j) := by
    refine hroom j u hu _ ?_
    rw [timeShift_apply, timeShift_apply, add_comm _ φ]
    refine hβ _ ⟨?_, ?_⟩
    · linarith [(markTime_bounds h.delay_pos j).1, hu.1]
    · have h1 := delay_eq_next ζ.2 j
      split_ifs at h1 with h2
      · linarith [(markTime_bounds h.delay_pos ⟨j + 1, h2⟩).2, hu.2, h.length]
      · linarith [hu.2, h.length]
  obtain ⟨e, N, hN, he, -⟩ := hray.exists_chain hv hper (fun j => (h.delay_pos j).le) hT.gap hball
  -- the neighbour at the mark in the interior
  have hCs : |s + β - C.s| ≤ ρ := by
    have h1 := abs_add_le (s - C.s) β
    rw [abs_of_pos hβ0] at h1
    rw [show s + β - C.s = s - C.s + β by ring]
    linarith [h.near_s]
  have hform (u : ℝ) (hu : |u| ≤ ρ / 4) :
      timeShift (z C.i (s + β)) φ (markTime ζ.2 C.a + u) = ζ.1 C.a + β • C.n + u • C.c := by
    have h1 := C.chart (s + β) ⟨hsβ.1.le, hsβ.2.le⟩ hCs
      (φ - C.φ + (markTime ζ.2 C.a - markTime P.delays C.a) + u)
      ((abs_add_le _ _).trans (by linarith [h.near_φ]))
    rw [timeShift_apply, show markTime ζ.2 C.a + u + φ = C.φ + markTime P.delays C.a +
      (φ - C.φ + (markTime ζ.2 C.a - markTime P.delays C.a) + u) by ring, h1, h.mark]
    module
  have hform0 : timeShift (z C.i (s + β)) φ (markTime ζ.2 C.a) = ζ.1 C.a + β • C.n := by
    have h1 := hform 0 (by rw [abs_zero]; positivity)
    rwa [add_zero, zero_smul, add_zero] at h1
  have hvel : e C.a = d C.a := by
    rw [h.velocity]
    refine (he C.a).unique ⟨C.norm_c, ρ / 4, by positivity, fun u hu => ?_⟩
    rw [hform u (by rw [abs_of_nonneg hu.1]; exact hu.2), hform0]
  obtain ⟨g, w, hwa, -, hg, -, hgc, hw⟩ := h.chain.exists_compare hv hT hN
    (fun j => hray.enters_leaves (he j)) C.faces hvel (κ := 4 * P.κ) (by
      beta_reduce
      rw [hform0, add_sub_cancel_left, norm_smul, C.norm_n, mul_one, Real.norm_eq_abs,
        abs_of_pos hβ0]
      simpa using hβκ) h.room
  beta_reduce at hwa
  rw [hform0, add_sub_cancel_left] at hwa
  refine ⟨w, hwa, fun j => by rw [(hw j).2, sub_self, zero_smul, add_zero], fun j u hu => ?_⟩
  rw [hray.eq_fold hv (fun t k => PeriodicRay.inside hrays _ k) (hT.gap j) (he j) hu.1
    fun r hr => hball j r ⟨hr.1, hr.2.trans hu.2⟩, ← (hgc j).apply]
  exact (hT.gap j).fold_motion hv (contactGroup_mono v
    ((hT.gap j).faces_subset (hT.pos j) (hT.here j)) (hg j)) _

/-- **The parallel transverse field of a ray.** Near an interior point of the ray it is the
derivative of the family in the transverse parameter. -/
theorem PieceRay.exists_parallel (hv : AffineIndependent ℝ v) (hσ : 0 < σ)
    (hz : DirectedBand v L width z) (hB : BandScale v L width z d₀ δ ρ) (hη : 0 < η)
    (h : PieceRay C L ζ s φ d M) :
    ∃ n : Fin (m + 1) → Point, n C.a = C.n ∧ (∀ j, ‖n j‖ = 1) ∧ (∀ j, ⟪n j, d j⟫ = 0) ∧
      (∀ j, (M j).linearIsometryEquiv (n (j + 1)) = n j) ∧
      ∀ j, ∀ u ∈ Icc 0 (ζ.2 j), (∀ k, 0 < bary v k (ζ.1 j + u • d j)) →
        ∀ᶠ β in 𝓝[>] (0 : ℝ), timeShift (z C.i (s + β)) φ (markTime ζ.2 j + u) =
          ζ.1 j + u • d j + β • n j := by
  have hall := h.eventually_neighbour hv hσ hz hB hη
  obtain ⟨β, ⟨w, hwa, hw', -⟩, hβ⟩ := (hall.and self_mem_nhdsWithin).exists
  have hβ0 : 0 < β := hβ
  have hnorm (j) : ‖w j‖ = β := by
    refine cyclic_induction (P := fun j => ‖w j‖ = β) C.a ?_ (fun j hj => ?_) j
    · rw [hwa, norm_smul, C.norm_n, mul_one, Real.norm_eq_abs, abs_of_pos hβ0]
    · rw [← hj, ← hw' j, LinearIsometryEquiv.norm_map]
  have horth (j) : ⟪w j, d j⟫ = 0 := by
    refine cyclic_induction (P := fun j => ⟪w j, d j⟫ = 0) C.a ?_ (fun j hj => ?_) j
    · rw [hwa, h.velocity, real_inner_smul_left, C.orth, mul_zero]
    · rw [← hj, ← hw' j]
      conv_rhs => rw [← (h.chain.carries j).2]
      rw [LinearIsometryEquiv.inner_map_map]
  have hna : β⁻¹ • w C.a = C.n := by rw [hwa, inv_smul_smul₀ hβ0.ne']
  have hnM (j) : (M j).linearIsometryEquiv (β⁻¹ • w (j + 1)) = β⁻¹ • w j := by
    rw [map_smul, hw']
  refine ⟨fun j => β⁻¹ • w j, hna, fun j => ?_, fun j => ?_, hnM, fun j u hu hin => ?_⟩
  · rw [norm_smul, hnorm, norm_inv, Real.norm_eq_abs, abs_of_pos hβ0, inv_mul_cancel₀ hβ0.ne']
  · rw [real_inner_smul_left, horth, mul_zero]
  · have hc : Continuous fun β' : ℝ => ζ.1 j + u • d j + β' • β⁻¹ • w j := by fun_prop
    have hpos : ∀ᶠ β' in 𝓝[>] (0 : ℝ),
        ∀ k, 0 < bary v k (ζ.1 j + u • d j + β' • β⁻¹ • w j) := by
      refine eventually_all.mpr fun k => nhdsWithin_le_nhds ?_
      have hck : Continuous fun β' : ℝ => bary v k (ζ.1 j + u • d j + β' • β⁻¹ • w j) := by
        have hb : Continuous (bary v k) := by
          unfold bary
          fun_prop
        exact hb.comp hc
      refine hck.continuousAt.eventually (lt_mem_nhds ?_)
      simpa using hin k
    filter_upwards [hall, hpos] with β' h1 h2
    obtain ⟨w', hwa', hw'', h3⟩ := h1
    have h4 (j) : w' j = β' • β⁻¹ • w j := by
      refine cyclic_induction (P := fun j => w' j = β' • β⁻¹ • w j) C.a ?_ (fun j hj => ?_) j
      · rw [hna, hwa']
      · apply (M j).linearIsometryEquiv.injective
        rw [hw'', hj, map_smul, hnM]
    rw [h3 j u hu, h4 j, add_right_comm]
    exact ((P.tupleBalls hη).gap j).fold_eq hv (one_mem _) fun k _ => (h2 k).le

/-- **Two rays of one piece.** Up to motions of the marks the second ray is the translate of the
first ray by the differences of the phases and of the parameters, and its chain is the chain of
the first ray. -/
theorem PieceRay.exists_compare (hv : AffineIndependent ℝ v) (hη : 0 < η)
    (h : PieceRay C L ζ s φ d M) (h' : PieceRay C L ζ' s' φ' d' M') {n : Fin (m + 1) → Point}
    (hna : n C.a = C.n) (hnM : ∀ j, (M j).linearIsometryEquiv (n (j + 1)) = n j) :
    ∃ g : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point, (∀ j, g j ∈ contactGroup v (P.K j)) ∧
      (∀ j, Carries (g j) (ζ.1 j + ((φ' - φ + (markTime ζ'.2 j - markTime ζ.2 j)) • d j +
        (s' - s) • n j)) (d j) (ζ'.1 j) (d' j)) ∧
      ∀ j, M' j = g j * M j * (g (j + 1))⁻¹ := by
  obtain ⟨g, w, hwa, -, hg, -, hc, hw⟩ := h.chain.exists_compare hv (P.tupleBalls hη) h'.chain
    (fun j => by
      have h1 := h'.ray.enters_leaves (h'.leaves j)
      rwa [← h'.visits j] at h1) C.faces (h'.velocity.trans h.velocity.symm)
    (κ := 4 * P.κ) (by
      have h1 : ‖ζ'.1 C.a - ζ.1 C.a‖ ≤ 2 * P.κ := by
        rw [show ζ'.1 C.a - ζ.1 C.a = (ζ'.1 C.a - P.base (markTime P.delays C.a)) -
          (ζ.1 C.a - P.base (markTime P.delays C.a)) by abel]
        linarith [norm_sub_le (ζ'.1 C.a - P.base (markTime P.delays C.a))
          (ζ.1 C.a - P.base (markTime P.delays C.a)), h.near_mark, h'.near_mark]
      have h2 : ∑ j, |ζ'.2 j - ζ.2 j| ≤ 2 * P.κ := by
        have h3 : ∑ j, |ζ'.2 j - ζ.2 j| ≤
            ∑ j, (|ζ'.2 j - P.delays j| + |ζ.2 j - P.delays j|) :=
          Finset.sum_le_sum fun j _ => by
            rw [show ζ'.2 j - ζ.2 j = (ζ'.2 j - P.delays j) - (ζ.2 j - P.delays j) by ring]
            exact abs_sub _ _
        rw [Finset.sum_add_distrib] at h3
        linarith [h.near_delay, h'.near_delay]
      linarith) h.room
  have hwj (j) : w j = (φ' - φ + (markTime ζ'.2 j - markTime ζ.2 j)) • d j +
      (s' - s) • n j := by
    refine cyclic_induction (P := fun j => w j =
      (φ' - φ + (markTime ζ'.2 j - markTime ζ.2 j)) • d j + (s' - s) • n j) C.a ?_
        (fun j hj => ?_) j
    · rw [hwa, h.mark, h'.mark, h.velocity, hna]
      module
    · apply (M j).linearIsometryEquiv.injective
      rw [(hw j).2, hj, map_add, map_smul, map_smul, (h.chain.carries j).2, hnM,
        markTime_sub_add_one (h.length.trans h'.length.symm)]
      module
  refine ⟨g, fun j => by rw [← P.faces_mark]; exact hg j, fun j => ?_, fun j => (hw j).1⟩
  rw [← hwj]
  exact hc j

/-- **The trace of a piece.** Either no closed ray visits a tuple in the support of the piece and
the trace decays rapidly, or the trace is, up to rapid decay, minus the free chain of a ray of the
piece. -/
theorem PieceCenter.exists_chain (hv : AffineIndependent ℝ v) (hσ : 0 < σ)
    (hz : DirectedBand v L width z) (hB : BandScale v L width z d₀ δ ρ) (hη : 0 < η)
    (hΦ : SeesBand v L δ (bandCore width σ z) (tsupport P.u)) (C : PieceCenter P ρ) :
    ((∀ ζ ∈ tsupport P.u, ∀ y : Path, PeriodicRay v (∑ j, ζ.2 j) y → ¬ PeriodicTrace.Visits y ζ) ∧
      RapidDecay (chainTrace (fun j => placedGap (P.H j) (P.e j))
        fun ζ => ((P.u ζ : ℝ) : ℂ))) ∨
    ∃ ζ s φ d M, PieceRay C L ζ s φ d M ∧ ζ ∈ tsupport P.u ∧
      RapidDecay fun k => chainTrace (fun j => placedGap (P.H j) (P.e j))
        (fun ζ => ((P.u ζ : ℝ) : ℂ)) k + freeChain M (fun ζ => ((P.u ζ : ℝ) : ℂ)) k := by
  classical
  have hT := P.tupleBalls hη
  have hR (j) : 0 < P.R j := Metric.pos_of_mem_ball (hT.here j (Metric.mem_ball_self (hT.pos j)))
  have hq (j) : contactFaces v (P.q j) = P.J j := (P.gapBall j).faces_eq (hR j)
  have hK0 (j) : P.K j ⊆ P.J j := by
    rw [← P.faces_mark, ← hq]
    exact (hT.gap j).faces_subset (hT.pos j) (hT.here j)
  have hK1 (j) : P.K (j + 1) ⊆ P.J j := by
    rw [← P.faces_mark, ← hq]
    exact (hT.gap j).faces_subset (hT.pos (j + 1)) (hT.next j)
  have hinv (l) (g) (hg : g ∈ contactGroup v (P.K l)) (ζ : MarkedPoint m) :
      ((P.u (update ζ.1 l (g (ζ.1 l)), ζ.2) : ℝ) : ℂ) = ((P.u ζ : ℝ) : ℂ) :=
    congrArg Complex.ofReal (P.invariant l g hg ζ.1 ζ.2)
  have hmean := groupTrace_eq_sum_freeChain_of_invariant P.e P.f P.p P.q P.r P.R P.J P.K
    P.gapBall P.markBall hT.here P.next hK0 hK1 P.jointTest (fun ζ hζ l => by
      have h1 : P.u ζ ≠ 0 := fun h => hζ (by rw [h, Complex.ofReal_zero])
      exact Metric.closedBall_subset_ball (by linarith [P.radius_pos l]) (P.support ζ h1 l)) hinv
  -- a choice of images that unfolds a tuple comes from a ray of the piece
  have hgood (γ : ∀ j, (P.H j).Element) (ζ : MarkedPoint m) (hζ : ζ ∈ tsupport P.u)
      (ν : Fin (m + 1) → Point) (hu : UnfoldsAlong (chainMotion P.H P.e γ) ν ζ) :
      ∃ ζ' ∈ tsupport P.u, ∃ s φ d M, PieceRay C L ζ' s φ d M ∧
        PeriodicRay v (∑ j, ζ'.2 j) (timeShift (z C.i s) φ) ∧
        ∃ k : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point, (∀ j, k j ∈ contactGroup v (P.K j)) ∧
          ∀ j, chainMotion P.H P.e γ j = (k j)⁻¹ * M j * k (j + 1) := by
    obtain ⟨y, hy, h1, -, h2⟩ := exists_ray_and_chain hv hT P.inner
      (fun j => by rw [hq]; exact ((P.gapBall j).motions _).mpr ⟨γ j, rfl⟩)
      (fun j => Metric.closedBall_subset_ball (by linarith [P.radius_pos j])
        (P.mem_closedBall hζ j)) (P.delay_mem ζ hζ) hu
    choose g hg hgz using h1
    have hg' (j) : g j ∈ contactGroup v (P.K j) := by
      rw [← P.faces_mark]
      exact hg j
    have h3 := P.motion_mem_tsupport hg' hζ
    obtain ⟨s, φ, d, M, rfl, h4⟩ := C.exists_pieceRay hv hσ hz hB hη hΦ h3 hy hgz
    have hvis : (fun j => timeShift (z C.i s) φ (markTime ζ.2 j)) =
      fun j => g j (ζ.1 j) := funext fun j => (hgz j).symm
    obtain ⟨k, hk, -, h5⟩ := h2 h4.ray d M (hvis ▸ h4.chain) h4.leaves
    exact ⟨_, h3, s, φ, d, M, h4, hy, k, fun j => by rw [← P.faces_mark]; exact hk j, h5⟩
  have hsupp : tsupport (fun ζ => ((P.u ζ : ℝ) : ℂ)) = tsupport P.u := by
    rw [tsupport, tsupport]
    congr 1
    ext ζ
    simp
  by_cases hex : ∃ ζ ∈ tsupport P.u, ∃ y : Path, PeriodicRay v (∑ j, ζ.2 j) y ∧ PeriodicTrace.Visits y ζ
  · obtain ⟨ζ, hζ, y, hy, hvis⟩ := hex
    obtain ⟨s, φ, d, M, -, h⟩ := C.exists_pieceRay hv hσ hz hB hη hΦ hζ hy hvis
    refine Or.inr ⟨ζ, s, φ, d, M, h, hζ, ?_⟩
    obtain ⟨n, hna, -, -, hnM, -⟩ := h.exists_parallel hv hσ hz hB hη
    have h1 := rapidDecay_mean_sub_chain P.gapBall P.markBall hK0 hK1 hinv
      (P.deep_free C.a C.deep) (M := M) (fun j => by rw [← hq]; exact h.chain.mem j)
      fun γ hγ => rapidDecay_freeChain _ P.jointTest fun ζ' hζ' ν hu => hγ ?_
    · refine (congrArg RapidDecay (funext fun k => ?_)).mp h1
      rw [hmean k, h.sign]
      push_cast
      ring
    · rw [hsupp] at hζ'
      obtain ⟨ζ₁, -, s₁, φ₁, d₁, M₁, h2, -, k, hk, h3⟩ := hgood γ ζ' hζ' ν hu
      obtain ⟨g, hg, -, h4⟩ := h.exists_compare hv hη h2 hna hnM
      refine ⟨fun j => (k j)⁻¹ * g j, fun j => mul_mem (inv_mem (hk j)) (hg j), fun j => ?_⟩
      rw [h3, h4]
      group
  · push Not at hex
    refine Or.inl ⟨hex, ?_⟩
    have h1 : RapidDecay fun k => (∏ l, (Fintype.card (P.I l).Element : ℂ))⁻¹ *
        ∑ γ : ∀ j, (P.H j).Element, chainSign P.H γ *
          freeChain (chainMotion P.H P.e γ) (fun ζ => ((P.u ζ : ℝ) : ℂ)) k := by
      refine rapidDecay_const_mul _ (RapidDecay.sum _ fun γ _ => rapidDecay_const_mul _
        (rapidDecay_freeChain _ P.jointTest fun ζ' hζ' ν hu => ?_))
      rw [hsupp] at hζ'
      obtain ⟨ζ₁, h2, s₁, φ₁, d₁, M₁, h3, h4, -⟩ := hgood γ ζ' hζ' ν hu
      exact hex ζ₁ h2 _ h4 h3.visits
    exact (congrArg RapidDecay (funext fun k => hmean k)).mpr h1

end HearingTetrahedra.Wave.RowEvaluation
