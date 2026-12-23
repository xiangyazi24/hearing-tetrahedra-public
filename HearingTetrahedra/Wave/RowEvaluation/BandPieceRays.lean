import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedCompressed
import HearingTetrahedra.Wave.RowEvaluation.BandOddChain
import HearingTetrahedra.Wave.RowEvaluation.RemainderPieces

/-!
# The rays of one piece

All closed rays that visit a tuple in the support of one piece belong to one directed family of
the band, and near one mark in the interior they are given in one system of Cartesian coordinates.
-/

noncomputable section

open Filter Function Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {m : ℕ} {ι : Type*} {L width σ : ℝ} {z : ι → ℝ → Path}

/-- The rays of the band whose parameters keep the distance `σ` from the ends. -/
def bandCore (width σ : ℝ) (z : ι → ℝ → Path) : Set Path :=
  {y | ∃ i, ∃ s ∈ Icc σ (width - σ), ∃ φ : ℝ, y = timeShift (z i s) φ}

/-- The scales of the pieces. At points of depth `d` the Cartesian coordinates hold in windows of
size `ρ`, and rays that are closer than `5 * δ` have parameters closer than `ρ / 4`. -/
structure BandScale (v : Fin 4 → Point) (L width : ℝ) (z : ι → ℝ → Path) (d δ ρ : ℝ) : Prop where
  /-- The window is positive. -/
  pos : 0 < ρ
  /-- The window is short against the length. -/
  short : 8 * ρ ≤ L
  /-- The balls are small against the window. -/
  fine : δ ≤ ρ / 4
  /-- The Cartesian coordinates. -/
  chart : ∀ i, ∀ s ∈ Icc 0 width, ∀ φ : ℝ, Deep v d (z i s φ) →
    ∃ n c : Point, ‖n‖ = 1 ∧ ‖c‖ = 1 ∧ ⟪n, c⟫ = 0 ∧
      ∀ s' ∈ Icc 0 width, |s' - s| ≤ ρ → ∀ t : ℝ, |t| ≤ ρ →
        z i s' (φ + t) = z i s φ + t • c + (s' - s) • n
  /-- Close rays have close parameters. -/
  separated : ∀ i j, ∀ s ∈ Icc 0 width, ∀ s' ∈ Icc 0 width, ∀ φ φ' : ℝ,
    (∀ t ∈ Icc 0 L, dist (z i s (φ + t)) (z j s' (φ' + t)) ≤ 5 * δ) →
      i = j ∧ |s - s'| ≤ ρ / 4 ∧ ∃ k : ℤ, |φ - φ' - k * L| ≤ ρ / 4

/-- For every depth the scales exist. -/
theorem exists_bandScale (hL : 0 < L) (hsep : SeparatedParameters L width z)
    (hstr : UniformStraight v width z) {d : ℝ} (hd : 0 < d) :
    ∃ ρ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≤ δ₀, BandScale v L width z d δ ρ := by
  obtain ⟨ρ₀, hρ₀, h1⟩ := hstr d hd
  set ρ := min ρ₀ (L / 8) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ (by positivity)
  obtain ⟨δ₁, hδ₁, h2⟩ := hsep (ρ / 4) (by positivity)
  refine ⟨ρ, min (ρ / 4) (δ₁ / 5), lt_min (by positivity) (by positivity), fun δ hδ => ?_⟩
  refine ⟨hρ0, by linarith [min_le_right ρ₀ (L / 8)], hδ.trans (min_le_left _ _),
    fun i s hs φ hφ => ?_, fun i j s hs s' hs' φ φ' h => ?_⟩
  · obtain ⟨n, c, hn, hc, hnc, h3⟩ := h1 i s hs φ hφ
    exact ⟨n, c, hn, hc, hnc, fun s' hs' h4 t ht =>
      h3 s' hs' (h4.trans (min_le_left _ _)) t (ht.trans (min_le_left _ _))⟩
  · refine h2 i j s hs s' hs' φ φ' fun t ht => (h t ht).trans ?_
    linarith [min_le_right (ρ / 4) (δ₁ / 5)]

/-- A ball of a group with a chart at its centre. -/
theorem GroupBall.toChartBall {q : Point} {R : ℝ} {J : Finset (Fin 4)} {I : ImageGroup}
    {e : Point ≃ᵃⁱ[ℝ] Point} (h : GroupBall v q R J I e) (hR : 0 < R)
    (hc : HasChart v q ∧ ∀ k, 0 ≤ bary v k q) : ChartBall v q R :=
  ⟨hc.1, hc.2, fun k hk => h.clear k (h.faces_eq hR ▸ hk)⟩

/-- Every time up to the total delay lies in a gap. -/
theorem exists_gap_of_mem {t : Fin (m + 1) → ℝ} {u : ℝ} (hu : u ∈ Icc 0 (∑ j, t j)) :
    ∃ j, u ∈ Icc (markTime t j) (markTime t j + t j) := by
  have key (j : Fin (m + 1)) : u ≤ markTime t j →
      ∃ j, u ∈ Icc (markTime t j) (markTime t j + t j) := by
    induction j using Fin.induction with
    | zero =>
      intro h
      have h1 : markTime t (0 : Fin (m + 1)) = 0 := by
        rw [markTime, show Finset.Iio (0 : Fin (m + 1)) = ∅ from rfl, Finset.sum_empty]
      rw [h1] at h
      have h2 : u = 0 := le_antisymm h hu.1
      subst h2
      by_cases ht : 0 ≤ t 0
      · exact ⟨0, by rw [h1], by rw [h1]; linarith⟩
      · -- a nonpositive first delay is passed at once
        by_contra hcon
        push Not at hcon
        have h3 (j : Fin (m + 1)) : markTime t j + t j < 0 := by
          induction j using Fin.induction with
          | zero => rw [h1]; linarith
          | succ j ih =>
            have h4 := markTime_succ t j
            by_contra h5
            exact hcon j.succ ⟨by rw [h4]; exact ih.le, not_lt.mp h5⟩
        have h4 := delay_eq_next t (Fin.last m)
        rw [dif_neg (by simp)] at h4
        linarith [h3 (Fin.last m), hu.2]
    | succ j ih =>
      intro h
      rcases le_total (markTime t j.castSucc) u with h1 | h1
      · exact ⟨j.castSucc, h1, by rwa [← markTime_succ]⟩
      · exact ih h1
  rcases le_total (markTime t (Fin.last m)) u with h1 | h1
  · refine ⟨Fin.last m, h1, ?_⟩
    have h4 := delay_eq_next t (Fin.last m)
    rw [dif_neg (by simp)] at h4
    linarith [hu.2]
  · exact key _ h1

/-- Mark times differ by at most the sum of the differences of the delays. -/
theorem abs_markTime_sub_le (t t' : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    |markTime t j - markTime t' j| ≤ ∑ l, |t l - t' l| := by
  rw [markTime, markTime, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _)

variable {Φ : MarkedPoint m → ℝ} {η δ d ρ : ℝ}

/-- The weight sees only rays of the core of the band, and its delays are small: a closed ray that
visits a tuple of the set `S`, the support of the weight, has length `L` and belongs to the
core. -/
structure SeesBand (v : Fin 4 → Point) (L δ : ℝ) (K₀ : Set Path) (S : Set (MarkedPoint m)) :
    Prop where
  /-- The visiting rays. -/
  ray : ∀ ζ ∈ S, ∀ y : Path, PeriodicRay v (∑ j, ζ.2 j) y →
    PeriodicTrace.Visits y ζ → ∑ j, ζ.2 j = L ∧ y ∈ K₀
  /-- The delays. -/
  delay : ∀ ζ ∈ S, ∀ j, ζ.2 j ≤ δ

namespace RemainderPiece

variable {K₀ : Set Path} (P : RemainderPiece v m K₀ Φ η δ d)

/-- The balls of a piece. -/
theorem tupleBalls (hη : 0 < η) : TupleBalls v P.p P.r P.q P.R := by
  have h1 (j) : Metric.ball (P.p j) (P.r j) ⊆ Metric.ball (P.q j) (P.R j) :=
    (Metric.ball_subset_ball (by linarith)).trans (P.inner j)
  have h2 (j) : 0 < P.R j := Metric.pos_of_mem_ball (h1 j (Metric.mem_ball_self (P.radius_pos j)))
  exact ⟨P.radius_pos, fun j => (P.markBall j).toChartBall (P.radius_pos j) (P.markChart j),
    fun j => (P.gapBall j).toChartBall (h2 j) (P.gapChart j), h1, P.next⟩

/-- The faces of a mark. -/
theorem faces_mark (j : Fin (m + 1)) : contactFaces v (P.p j) = P.K j :=
  (P.markBall j).faces_eq (P.radius_pos j)

/-- The positions of the support stay well inside the balls. -/
theorem mem_closedBall {ζ : MarkedPoint m} (h : ζ ∈ tsupport P.u) (j : Fin (m + 1)) :
    ζ.1 j ∈ Metric.closedBall (P.p j) (3 * P.r j / 4) := by
  have h1 : tsupport P.u ⊆ {ζ | ζ.1 j ∈ Metric.closedBall (P.p j) (3 * P.r j / 4)} := by
    refine closure_minimal (fun ζ hζ => P.support ζ hζ j) (Metric.isClosed_closedBall.preimage ?_)
    fun_prop
  exact h1 h

/-- The weight is invariant under motions of all marks. -/
theorem weight_motion {g : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    (hg : ∀ j, g j ∈ contactGroup v (P.K j)) (ζ : MarkedPoint m) :
    P.u (fun l => g l (ζ.1 l), ζ.2) = P.u ζ :=
  weight_all_marks (K := P.K) (fun l g hg ζ => P.invariant l g hg ζ.1 ζ.2) hg ζ

/-- The support is invariant under motions of all marks. -/
theorem motion_mem_tsupport {g : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    (hg : ∀ j, g j ∈ contactGroup v (P.K j)) {ζ : MarkedPoint m} (hζ : ζ ∈ tsupport P.u) :
    ((fun l => g l (ζ.1 l), ζ.2) : MarkedPoint m) ∈ tsupport P.u := by
  by_contra h
  rw [notMem_tsupport_iff_eventuallyEq] at h
  have hc : Continuous fun ζ : MarkedPoint m =>
      ((fun l => g l (ζ.1 l), ζ.2) : MarkedPoint m) := by
    refine Continuous.prodMk (continuous_pi fun l => (g l).continuous.comp ?_) continuous_snd
    fun_prop
  have h1 := hc.continuousAt.eventually h
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hζ
  filter_upwards [h1] with ζ' h2
  rw [← P.weight_motion hg ζ']
  exact h2

/-- On the support of a piece the large weight does not vanish identically. -/
theorem not_zero {ζ : MarkedPoint m} (hζ : ζ ∈ tsupport P.u) : ¬ Φ =ᶠ[𝓝 ζ] 0 := fun h =>
  notMem_tsupport_iff_eventuallyEq.mpr (P.zero ζ h) hζ

end RemainderPiece

/-- The coordinates of a piece: the parameters of its base ray and the Cartesian coordinates at a
mark in the interior. -/
structure PieceCenter (P : RemainderPiece v m (bandCore width σ z) Φ η δ d) (ρ : ℝ) where
  /-- The directed family. -/
  i : ι
  /-- The parameter of the base ray. -/
  s : ℝ
  /-- The phase of the base ray. -/
  φ : ℝ
  /-- The mark in the interior. -/
  a : Fin (m + 1)
  /-- The transverse vector at this mark. -/
  n : Point
  /-- The velocity at this mark. -/
  c : Point
  /-- The parameter is in the core. -/
  s_mem : s ∈ Icc σ (width - σ)
  /-- The base ray. -/
  base_eq : P.base = timeShift (z i s) φ
  /-- The mark is deep. -/
  deep : Deep v d (P.base (markTime P.delays a))
  /-- The transverse vector is a unit vector. -/
  norm_n : ‖n‖ = 1
  /-- The velocity is a unit vector. -/
  norm_c : ‖c‖ = 1
  /-- The two vectors are orthogonal. -/
  orth : ⟪n, c⟫ = 0
  /-- The Cartesian coordinates. -/
  chart : ∀ s' ∈ Icc 0 width, |s' - s| ≤ ρ → ∀ t : ℝ, |t| ≤ ρ →
    z i s' (φ + markTime P.delays a + t) = P.base (markTime P.delays a) + t • c + (s' - s) • n

/-- Every piece has coordinates. -/
theorem exists_pieceCenter (hσ : 0 ≤ σ) (hB : BandScale v L width z d δ ρ)
    (P : RemainderPiece v m (bandCore width σ z) Φ η δ d) : Nonempty (PieceCenter P ρ) := by
  obtain ⟨i, s, hs, φ, hbase⟩ := P.base_mem
  obtain ⟨a, ha⟩ := P.deep_exists
  have h1 : P.base (markTime P.delays a) = z i s (φ + markTime P.delays a) := by
    rw [hbase, timeShift_apply, add_comm]
  obtain ⟨n, c, hn, hc, hnc, h2⟩ := hB.chart i s ⟨hσ.trans hs.1, by linarith [hs.2]⟩
    (φ + markTime P.delays a) (h1 ▸ ha)
  exact ⟨⟨i, s, φ, a, n, c, hs, hbase, ha, hn, hc, hnc, fun s' hs' h3 t ht => by
    rw [h2 s' hs' h3 t ht, h1]⟩⟩

/-- Coordinates with respect to two orthogonal unit vectors are bounded by the norm. -/
theorem abs_coordinates_le {n c : Point} (hn : ‖n‖ = 1) (hc : ‖c‖ = 1) (h : ⟪n, c⟫ = 0)
    (a b : ℝ) : |a| ≤ ‖a • c + b • n‖ ∧ |b| ≤ ‖a • c + b • n‖ := by
  constructor
  · have h1 := abs_real_inner_le_norm (a • c + b • n) c
    rwa [inner_add_left, real_inner_smul_left, real_inner_smul_left, h, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, hc, one_pow, mul_one, mul_one] at h1
  · have h1 := abs_real_inner_le_norm (a • c + b • n) n
    rwa [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm, h, mul_zero,
      zero_add, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, mul_one] at h1

/-- **The rays of one piece.** A closed ray that visits a tuple in the support of a piece is a
member of the directed family of the piece, with parameter and phase near those of the base ray,
and it is given in the Cartesian coordinates of the piece near the mark in the interior. -/
theorem PieceCenter.exists_parameters (hσ : 0 ≤ σ) (hz : DirectedBand v L width z)
    (hB : BandScale v L width z d δ ρ)
    {P : RemainderPiece v m (bandCore width σ z) Φ η δ d} (C : PieceCenter P ρ)
    (hΦ : SeesBand v L δ (bandCore width σ z) (tsupport P.u))
    {ζ : MarkedPoint m} (hζ : ζ ∈ tsupport P.u) {y : Path} (hy : PeriodicRay v (∑ j, ζ.2 j) y)
    (hvis : PeriodicTrace.Visits y ζ) :
    ∑ j, ζ.2 j = L ∧ ∃ s ∈ Icc σ (width - σ), ∃ φ : ℝ, y = timeShift (z C.i s) φ ∧
      |s - C.s| ≤ P.κ ∧ |φ - C.φ + (markTime ζ.2 C.a - markTime P.delays C.a)| ≤ P.κ ∧
      ∀ u : ℝ, |u| ≤ ρ / 4 → y (markTime ζ.2 C.a + u) = P.base (markTime P.delays C.a) +
        (φ - C.φ + (markTime ζ.2 C.a - markTime P.delays C.a) + u) • C.c + (s - C.s) • C.n := by
  obtain ⟨hL, i, s, hs, φ, hyeq⟩ := hΦ.ray ζ hζ y hy hvis
  have hdelay := hΦ.delay ζ hζ
  have hpos (j) := (P.delay_mem ζ hζ j).1
  have hκ : P.κ ≤ δ := by
    linarith [P.scale_le C.a, P.radius_le C.a, P.scale_pos]
  have hCs : C.s ∈ Icc 0 width := ⟨hσ.trans C.s_mem.1, by linarith [C.s_mem.2]⟩
  have hs' : s ∈ Icc 0 width := ⟨hσ.trans hs.1, by linarith [hs.2]⟩
  have hbaseray : PeriodicRay v L P.base := by
    rw [C.base_eq]
    exact periodicRay_shiftPath (hz.rays_mem _ _ hCs) _
  have hlip := lipschitz_of_periodicRay hy
  have hlipb := lipschitz_of_periodicRay hbaseray
  have hmark (j) := abs_markTime_sub_le P.delays ζ.2 j
  have hnear : ∑ l, |P.delays l - ζ.2 l| ≤ P.κ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => abs_sub_comm _ _))
      (P.delay_near ζ hζ)
  -- the ray is close to the base ray
  have hclose (t : ℝ) (ht : t ∈ Icc 0 L) :
      dist (z i s (φ + t)) (z C.i C.s (C.φ + t)) ≤ 5 * δ := by
    obtain ⟨j, hj⟩ := exists_gap_of_mem (hL ▸ ht)
    have h1 : dist (y t) (y (markTime ζ.2 j)) ≤ δ := by
      have h2 := hlip.dist_le_mul t (markTime ζ.2 j)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (by linarith [hj.1])] at h2
      linarith [hj.2, hdelay j]
    have h2 : dist (y (markTime ζ.2 j)) (P.p j) ≤ δ := by
      have h3 := Metric.mem_closedBall.mp (P.mem_closedBall hζ j)
      rw [hvis j] at h3
      linarith [P.radius_le j, P.radius_pos j]
    have h3 : dist (P.p j) (P.base (markTime P.delays j)) ≤ δ := by
      rw [dist_eq_norm]
      exact P.base_near j
    have h4 : dist (P.base (markTime P.delays j)) (P.base t) ≤ 2 * δ := by
      have h5 := hlipb.dist_le_mul (markTime P.delays j) t
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at h5
      have h6 := abs_le.mp ((hmark j).trans hnear)
      have h7 : |markTime P.delays j - t| ≤ 2 * δ :=
        abs_le.mpr ⟨by linarith [hj.2, hdelay j, h6.1], by linarith [hj.1, h6.2, hpos j]⟩
      exact h5.trans h7
    have h5 : z i s (φ + t) = y t := by rw [hyeq, timeShift_apply, add_comm]
    have h6 : z C.i C.s (C.φ + t) = P.base t := by rw [C.base_eq, timeShift_apply, add_comm]
    rw [h5, h6]
    linarith [dist_triangle (y t) (y (markTime ζ.2 j)) (P.base t),
      dist_triangle (y (markTime ζ.2 j)) (P.p j) (P.base t),
      dist_triangle (P.p j) (P.base (markTime P.delays j)) (P.base t)]
  obtain ⟨hi, hs1, k, hk⟩ := hB.separated i C.i s hs' C.s hCs φ C.φ hclose
  subst hi
  have hyeq' : y = timeShift (z C.i s) (φ - k * L) := by
    ext1 u
    rw [hyeq, timeShift_apply, timeShift_apply]
    have h1 := (PeriodicRay.periodic (hz.rays_mem C.i s hs')).int_mul k (u + (φ - k * L))
    rw [← h1]
    congr 1
    ring
  refine ⟨hL, s, hs, φ - k * L, hyeq', ?_⟩
  set e : ℝ := φ - k * L - C.φ + (markTime ζ.2 C.a - markTime P.delays C.a) with he
  have hem : |markTime ζ.2 C.a - markTime P.delays C.a| ≤ P.κ := by
    rw [abs_sub_comm]
    exact (hmark C.a).trans hnear
  have hρ := hB.pos
  have hfine := hB.fine
  have he' : |e| ≤ ρ / 2 := by
    have h1 : |φ - k * L - C.φ| ≤ ρ / 4 := by
      rwa [show φ - k * L - C.φ = φ - C.φ - k * L by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hform (u : ℝ) (hu : |u| ≤ ρ / 4) : y (markTime ζ.2 C.a + u) =
      P.base (markTime P.delays C.a) + (e + u) • C.c + (s - C.s) • C.n := by
    rw [← C.chart s hs' (hs1.trans (by linarith)) (e + u)
      ((abs_add_le _ _).trans (by linarith)), hyeq', timeShift_apply]
    congr 1
    rw [he]
    ring
  have h0 : ‖e • C.c + (s - C.s) • C.n‖ ≤ P.κ := by
    have h1 := hform 0 (by rw [abs_zero]; positivity)
    rw [add_zero, add_zero] at h1
    have h2 := P.deep_near ζ hζ C.a C.deep
    rw [hvis C.a, h1] at h2
    rwa [show P.base (markTime P.delays C.a) + e • C.c + (s - C.s) • C.n -
      P.base (markTime P.delays C.a) = e • C.c + (s - C.s) • C.n by abel] at h2
  obtain ⟨h1, h2⟩ := abs_coordinates_le C.norm_n C.norm_c C.orth e (s - C.s)
  exact ⟨h2.trans h0, h1.trans h0, hform⟩

end HearingTetrahedra.Wave.RowEvaluation
