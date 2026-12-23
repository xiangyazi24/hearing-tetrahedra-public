import HearingTetrahedra.Wave.ImageEvaluation.RapidFamilyMirror
import HearingTetrahedra.Wave.ImageEvaluation.RayCharts
import HearingTetrahedra.Wave.RowEvaluation.RemainderBalls
import HearingTetrahedra.Wave.RowEvaluation.RemainderPartition

/-!
# The pieces of the remainder of a band

A smooth function of the marks that does not depend on the positions near the faces is, near the
closed tuples of a compact family of rays without vertex and active edge, a finite sum of
weights with image models. Every weight is invariant in each position under the mirrors of the
faces at the centre of its ball, has arbitrarily small support, and comes with a closed tuple of
the family.
-/

noncomputable section

open Filter Set Function
open scoped ContDiff Topology BigOperators
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {m : ℕ}

/-- One piece of the remainder: a small ball with an image model for each mark, a larger ball with
an image model for each gap, the weight and a closed tuple of the family near its support. -/
structure RemainderPiece (v : Fin 4 → Point) (m : ℕ) (K₀ : Set Path) (Φ : MarkedPoint m → ℝ)
    (η δ d : ℝ) where
  /-- The centres of the balls of the marks. -/
  p : Fin (m + 1) → Point
  /-- Their radii. -/
  r : Fin (m + 1) → ℝ
  /-- The faces through the centres. -/
  K : Fin (m + 1) → Finset (Fin 4)
  /-- The image groups of the marks. -/
  I : Fin (m + 1) → ImageGroup
  /-- Their placements. -/
  f : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point
  /-- The centres of the balls of the gaps. -/
  q : Fin (m + 1) → Point
  /-- Their radii. -/
  R : Fin (m + 1) → ℝ
  /-- The faces of the gap balls. -/
  J : Fin (m + 1) → Finset (Fin 4)
  /-- The image groups of the gaps. -/
  H : Fin (m + 1) → ImageGroup
  /-- Their placements. -/
  e : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point
  /-- The weight. -/
  u : MarkedPoint m → ℝ
  /-- The ray of the base tuple. -/
  base : Path
  /-- The delays of the base tuple. -/
  delays : Fin (m + 1) → ℝ
  /-- The balls of the marks. -/
  markBall : ∀ j, GroupBall v (p j) (r j) (K j) (I j) (f j)
  /-- The balls of the gaps. -/
  gapBall : ∀ j, GroupBall v (q j) (R j) (J j) (H j) (e j)
  /-- There are charts at the centres of the marks. -/
  markChart : ∀ j, HasChart v (p j) ∧ ∀ k, 0 ≤ bary v k (p j)
  /-- There are charts at the centres of the gaps. -/
  gapChart : ∀ j, HasChart v (q j) ∧ ∀ k, 0 ≤ bary v k (q j)
  /-- The small scale of the piece. -/
  κ : ℝ
  /-- The scale is positive. -/
  scale_pos : 0 < κ
  /-- The scale is small against the balls of the marks. -/
  scale_le : ∀ j, 32 * κ ≤ r j
  /-- The radii of the marks are positive. -/
  radius_pos : ∀ j, 0 < r j
  /-- The radii of the marks are small. -/
  radius_le : ∀ j, r j ≤ δ
  /-- The waves of a gap stay in the gap ball. -/
  inner : ∀ j, Metric.ball (p j) (r j + η) ⊆ Metric.ball (q j) (R j)
  /-- The next mark stays in the gap ball. -/
  next : ∀ j, Metric.ball (p (j + 1)) (r (j + 1)) ⊆ Metric.ball (q j) (R j)
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ u
  /-- Compact support. -/
  compact : HasCompactSupport u
  /-- The weight vanishes near the points near which `Φ` vanishes. -/
  zero : ∀ z, Φ =ᶠ[𝓝 z] 0 → u =ᶠ[𝓝 z] 0
  /-- The positions lie inside the balls of the marks. -/
  support : ∀ z, u z ≠ 0 → ∀ j, z.1 j ∈ Metric.closedBall (p j) (3 * r j / 4)
  /-- The delays are positive and small. -/
  delay_mem : ∀ z ∈ tsupport u, ∀ j, 0 < z.2 j ∧ z.2 j < η
  /-- The delays are near those of the base tuple. -/
  delay_near : ∀ z ∈ tsupport u, ∑ j, |z.2 j - delays j| ≤ κ
  /-- At the marks where the base tuple is deep, the positions are near those of the base
  tuple. -/
  deep_near : ∀ z ∈ tsupport u, ∀ j, Deep v d (base (markTime delays j)) →
    ‖z.1 j - base (markTime delays j)‖ ≤ κ
  /-- At the marks where the base tuple is deep there is no mirror. -/
  deep_free : ∀ j, Deep v d (base (markTime delays j)) → K j = ∅
  /-- Some mark of the base tuple is deep. -/
  deep_exists : ∃ j, Deep v d (base (markTime delays j))
  /-- The ray of the base tuple belongs to the family. -/
  base_mem : base ∈ K₀
  /-- The base tuple is near the centres. -/
  base_near : ∀ j, ‖p j - base (markTime delays j)‖ ≤ δ
  /-- The weight is invariant in each position under the mirrors at the centre. -/
  invariant : ∀ (j : Fin (m + 1)), ∀ g ∈ contactGroup v (K j), ∀ (x : Fin (m + 1) → Point)
    (t : Fin (m + 1) → ℝ), u (update x j (g (x j)), t) = u (x, t)

/-- A mirror group of faces through a point fixes the point. -/
theorem contactGroup_apply_self (hv : AffineIndependent ℝ v) {J : Finset (Fin 4)} {p : Point}
    (hp : ∀ k ∈ J, bary v k p = 0) {g : Point ≃ᵃⁱ[ℝ] Point} (hg : g ∈ contactGroup v J) :
    g p = p := by
  refine Subgroup.closure_induction (p := fun g _ => g p = p) ?_ rfl ?_ ?_ hg
  · rintro _ ⟨k, hk, rfl⟩
    exact faceReflect_of_bary_eq_zero hv k (hp k hk)
  · intro a b _ _ ha hb
    change a (b p) = p
    rw [hb, ha]
  · intro a _ ha
    exact a.injective ((a.apply_symm_apply p).trans ha.symm)

/-- The time of the next mark. -/
theorem markTime_succ (s : Fin (m + 1) → ℝ) (i : Fin m) :
    markTime s i.succ = markTime s i.castSucc + s i.castSucc := by
  have h : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.val_succ, Fin.val_castSucc,
      Fin.ext_iff]
    omega
  unfold markTime
  rw [h, Finset.sum_insert (by simp), add_comm]

/-- Along a ray of period equal to the total delay, the next mark, taken cyclically, is reached
within the delay of the gap. -/
theorem norm_next_mark_sub {y : Path} (hy : PeriodicRay v L y) {s : Fin (m + 1) → ℝ}
    (hs : ∀ j, 0 < s j) (hsum : ∑ j, s j = L) (j : Fin (m + 1)) :
    ‖y (markTime s (j + 1)) - y (markTime s j)‖ ≤ s j := by
  have hlip := lipschitz_of_periodicRay hy
  have key : ∃ t, y t = y (markTime s (j + 1)) ∧ t - markTime s j = s j := by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · refine ⟨markTime s i.succ, ?_, ?_⟩
      · rw [Fin.coeSucc_eq_succ]
      · rw [markTime_succ]
        ring
    · refine ⟨L, ?_, ?_⟩
      · rw [Fin.last_add_one]
        have h0 : markTime s 0 = 0 := by
          have h : Finset.Iio (0 : Fin (m + 1)) = ∅ := by
            ext i
            simp
          simp [markTime, h]
        rw [h0]
        have := PeriodicRay.periodic hy 0
        rwa [zero_add] at this
      · have h : Finset.Iio (Fin.last m) ∪ {Fin.last m} = Finset.univ := by
          ext i
          simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton, Finset.mem_univ,
            iff_true]
          exact (Fin.le_last i).lt_or_eq
        rw [← hsum, ← h, Finset.sum_union (by simp), Finset.sum_singleton]
        unfold markTime
        ring
  obtain ⟨t, ht, he⟩ := key
  rw [← ht]
  have h := hlip.dist_le_mul t (markTime s j)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, he, Real.norm_of_nonneg (hs j).le] at h
  exact h

/-- **The pieces of the remainder.** Let `K₀` be a compact family of periodic rays whose points have
image models, whose rays meet the interior and are determined by two nearby deep positions, and
let `Φ` not depend on a position near a face. Then for every size `δ` there is a mesh `η` such
that for delays below the mesh `Φ` is, near the closed tuples, the sum of the weights of finitely
many pieces. -/
theorem exists_remainder_pieces (hv : AffineIndependent ℝ v) (hL : 0 < L) {K₀ : Set Path}
    (hK : IsCompact K₀) (hrays : K₀ ⊆ rays v L)
    (hballs : ∀ y ∈ K₀, ∀ t, ∃ (R : ℝ) (J : Finset (Fin 4)) (H : ImageGroup)
      (e : Point ≃ᵃⁱ[ℝ] Point), 0 < R ∧ GroupBall v (y t) R J H e)
    (hin : ∀ y ∈ K₀, ∃ s, y s ∈ tetrahedronInterior v)
    (hcharts : ∀ y ∈ K₀, ∀ t, HasChart v (y t))
    (hdet : ∀ d : ℝ, 0 < d → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ y ∈ K₀, ∀ y' ∈ K₀, ∀ s h : ℝ, 0 < h → h < η₀ →
      Deep v d (y s) → Deep v d (y (s + h)) → y s = y' s → y (s + h) = y' (s + h) → y = y')
    {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ (m : ℕ) (Φ : MarkedPoint m → ℝ), ContDiff ℝ ∞ Φ →
      (∀ (j : Fin (m + 1)) (x : Fin (m + 1) → Point) (t : Fin (m + 1) → ℝ) (a : Point),
        (∃ k, |bary v k a| < d₀) → (∃ k, |bary v k (x j)| < d₀) →
          Φ (update x j a, t) = Φ (x, t)) →
      ∀ T : Set (Fin (m + 1) → ℝ), IsCompact T →
        (∀ s ∈ T, (∀ j, 0 < s j ∧ s j < η) ∧ ∑ j, s j = L) →
        ∃ (N : ℕ) (P : Fin N → RemainderPiece v m K₀ Φ η δ d) (χ : MarkedPoint m → ℝ),
          (∀ z, ∑ i, (P i).u z = χ z * Φ z) ∧
            ∀ y ∈ K₀, ∀ s ∈ T, χ =ᶠ[𝓝 (fun j => y (markTime s j), s)] 1 := by
  classical
  -- the constants
  obtain ⟨d₁, ℓ, hd₁, hℓ, hdeep⟩ := exists_deep_interval hv hL hK hrays hin
  set d : ℝ := min d₁ d₀ with hddef
  have hd : 0 < d := lt_min hd₁ hd₀
  refine ⟨d, hd, fun δ hδ => ?_⟩
  set G : ℝ := 1 + ∑ k, ‖grad v k‖ with hG
  have hG0 : 0 < G := by positivity
  have hbary (k : Fin 4) (a b : Point) : |bary v k a - bary v k b| ≤ G * ‖a - b‖ := by
    have h1 : ‖grad v k‖ ≤ G := by
      have h2 := Finset.single_le_sum (f := fun k => ‖grad v k‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ k)
      linarith
    rw [bary_sub]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  obtain ⟨hg, hg0, hgap⟩ := exists_uniform_groupBall hL hK hrays hballs one_pos
  set rmax : ℝ := min δ (min (hg / 8) (d / (4 * G))) with hrmax
  have hrmax0 : 0 < rmax := lt_min hδ (lt_min (by positivity) (by positivity))
  obtain ⟨hm, hm0, hmark⟩ := exists_uniform_groupBall hL hK hrays hballs hrmax0
  obtain ⟨η₀, hη₀, hdet'⟩ := hdet d hd
  set η : ℝ := min (ℓ / 4) (min (hg / 4) (min (hm / 8) η₀)) with hηdef
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) hη₀))
  refine ⟨η, hη, fun m Φ hΦ hind T hT hTs => ?_⟩
  have hηℓ : 3 * η < ℓ := by
    have h : η ≤ ℓ / 4 := min_le_left _ _
    linarith
  have hηg : η ≤ hg / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηm : η ≤ hm / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηη₀ : η ≤ η₀ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrmaxg : rmax ≤ hg / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hrmaxd : rmax ≤ d / (4 * G) := (min_le_right _ _).trans (min_le_right _ _)
  have hGd : G * (d / (4 * G)) = d / 4 := by field_simp
  -- the closed tuples
  let Z : Path × (Fin (m + 1) → ℝ) → MarkedPoint m := fun a =>
    (fun j => a.1 (markTime a.2 j), a.2)
  have hZ : Continuous Z := by
    refine Continuous.prodMk (continuous_pi fun j => ?_) continuous_snd
    have h1 : Continuous fun a : Path × (Fin (m + 1) → ℝ) => markTime a.2 j := by
      unfold markTime
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd
    exact continuous_eval.comp (continuous_fst.prodMk h1)
  set C : Set (MarkedPoint m) := Z '' (K₀ ×ˢ T) with hC
  have hCc : IsCompact C := (hK.prod hT).image hZ
  have hCmem : ∀ c : C, ∃ y ∈ K₀, ∃ s ∈ T, Z (y, s) = c := fun c => by
    obtain ⟨⟨y, s⟩, ⟨hy, hs⟩, he⟩ := c.2
    exact ⟨y, hy, s, hs, he⟩
  choose Y hY S hS hZc using hCmem
  -- the balls of a closed tuple
  have hmb (c : C) (j : Fin (m + 1)) := hmark (Y c) (hY c) (markTime (S c) j)
  choose p r K I₀ f hball hpray hrle h2r hsub using hmb
  have hgb (c : C) (j : Fin (m + 1)) := hgap (Y c) (hY c) (markTime (S c) j)
  choose q R J H e gball hqray _ h2R gsub using hgb
  have hr0 (c : C) (j) : 0 < r c j := by linarith [h2r c j]
  have hchart (x : Point) (hx : ∃ y' ∈ K₀, ∃ t', x = y' t') :
      HasChart v x ∧ ∀ k, 0 ≤ bary v k x := by
    obtain ⟨y', hy', t', rfl⟩ := hx
    exact ⟨hcharts y' hy' t', PeriodicRay.inside (hrays hy') t'⟩
  have hpos (c : C) (j : Fin (m + 1)) : (c : MarkedPoint m).1 j = Y c (markTime (S c) j) := by
    rw [← hZc c]
  have hdel (c : C) : (c : MarkedPoint m).2 = S c := by
    rw [← hZc c]
  have hnear (c : C) (j) : ‖(c : MarkedPoint m).1 j - p c j‖ < r c j / 2 := by
    rw [hpos, ← dist_eq_norm]
    exact Metric.mem_ball.mp (hsub c j (Metric.mem_ball_self hm0))
  -- the deep marks determine the closed tuple
  let D (c : C) : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun j => Deep v d ((c : MarkedPoint m).1 j)
  have huniq (c : C) : ∀ z ∈ C, z.2 = S c → (∀ j ∈ D c, z.1 j = (c : MarkedPoint m).1 j) →
      z = c := by
    rintro _ ⟨⟨y', s'⟩, ⟨hy', _⟩, rfl⟩ h2 h1
    have hs' : s' = S c := h2
    subst hs'
    obtain ⟨a, ha0, haL, hdp⟩ := hdeep (Y c) (hY c)
    obtain ⟨i, hi1, hi2⟩ := exists_consecutive_marks (hTs _ (hS c)).1 (hTs _ (hS c)).2 ha0 haL
      (show 3 * η < a + ℓ - a by linarith)
    have hsi := (hTs _ (hS c)).1 i.castSucc
    have hmono : markTime (S c) i.castSucc ≤ markTime (S c) i.succ := by
      rw [markTime_succ]
      linarith
    have hD (j : Fin (m + 1)) (h3 : markTime (S c) j ∈ Icc a (a + ℓ)) :
        Deep v d (Y c (markTime (S c) j)) ∧
          Y c (markTime (S c) j) = y' (markTime (S c) j) := by
      have h4 : Deep v d (Y c (markTime (S c) j)) := fun k =>
        (min_le_left _ _).trans (hdp _ h3 k)
      refine ⟨h4, ?_⟩
      have h5 := h1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hpos]⟩)
      rw [hpos] at h5
      exact h5.symm
    have h6 := hD i.castSucc ⟨hi1, hmono.trans hi2⟩
    have h7 := hD i.succ ⟨hi1.trans hmono, hi2⟩
    rw [markTime_succ] at h7
    have h8 := hdet' (Y c) (hY c) y' hy' _ _ hsi.1 (hsi.2.trans_le hηη₀) h6.1 h7.1 h6.2 h7.2
    rw [← h8]
    exact hZc c
  have hsep (c : C) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ C, ‖z.2 - S c‖ ≤ ρ →
      (∀ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ ≤ ρ) →
        ‖z.1 - (c : MarkedPoint m).1‖ < hm / 4 := by
    set F : Set (MarkedPoint m) := C ∩ {z | hm / 4 ≤ ‖z.1 - (c : MarkedPoint m).1‖} with hF
    have hFc : IsCompact F :=
      hCc.inter_right (isClosed_le continuous_const (by fun_prop))
    let φ : MarkedPoint m → ℝ := fun z =>
      ‖z.2 - S c‖ + ∑ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖
    have hφ : Continuous φ := by
      refine Continuous.add (by fun_prop) (continuous_finsetSum _ fun j _ => ?_)
      exact (((continuous_apply j).comp continuous_fst).sub continuous_const).norm
    have hφpos : ∀ z ∈ F, 0 < φ z := by
      intro z hz
      have h0 : 0 ≤ ∑ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      refine lt_of_le_of_ne (add_nonneg (norm_nonneg _) h0) fun h => ?_
      have h1 := (add_eq_zero_iff_of_nonneg (norm_nonneg _) h0).mp h.symm
      have h2 : z.2 = S c := sub_eq_zero.mp (norm_eq_zero.mp h1.1)
      have h3 : ∀ j ∈ D c, z.1 j = (c : MarkedPoint m).1 j := fun j hj =>
        sub_eq_zero.mp (norm_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).mp h1.2 j hj))
      have h4 := huniq c z hz.1 h2 h3
      have h5 : hm / 4 ≤ ‖z.1 - (c : MarkedPoint m).1‖ := hz.2
      rw [h4, sub_self, norm_zero] at h5
      linarith
    obtain ⟨a, ha, hmin⟩ : ∃ a : ℝ, 0 < a ∧ ∀ z ∈ F, a ≤ φ z := by
      rcases F.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      obtain ⟨z₀, hz₀, hmin⟩ := hFc.exists_isMinOn h hφ.continuousOn
      exact ⟨φ z₀, hφpos z₀ hz₀, fun z hz => hmin hz⟩
    have hn : (0 : ℝ) < (D c).card + 2 := by positivity
    refine ⟨a / ((D c).card + 2), div_pos ha hn, fun z hz h2 h1 => ?_⟩
    by_contra h
    have h3 := hmin z ⟨hz, not_lt.mp h⟩
    have h4 : ∑ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ ≤
        (D c).card * (a / ((D c).card + 2)) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ h1
    have h5 : ((D c).card : ℝ) * (a / ((D c).card + 2)) + a / ((D c).card + 2) <
        a := by
      have h6 : ((D c).card : ℝ) * (a / ((D c).card + 2)) + a / ((D c).card + 2) =
          a * (((D c).card + 1) / ((D c).card + 2)) := by ring
      rw [h6]
      exact mul_lt_of_lt_one_right ha ((div_lt_one hn).mpr (by linarith))
    exact absurd h3 (not_le.mpr ((add_le_add h2 h4).trans_lt (by linarith)))
  choose ρ hρ hρsep using hsep
  -- the radius of the localization of a closed tuple
  have hrad (c : C) : ∃ a : ℝ, 0 < a ∧ a ≤ ρ c ∧ a ≤ hm / 4 ∧ a ≤ d / (4 * G) ∧
      (∀ j, a ≤ r c j / (32 * (m + 1))) ∧ ∀ j, a ≤ S c j / 2 ∧ a ≤ (η - S c j) / 2 := by
    set b : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin (m + 1) => min (min (S c j / 2) ((η - S c j) / 2)) (r c j / (32 * (m + 1))))
      with hb
    have hb0 : 0 < b := (Finset.lt_inf'_iff _).mpr fun j _ => by
      have h := (hTs _ (hS c)).1 j
      exact lt_min (lt_min (half_pos h.1) (half_pos (sub_pos.mpr h.2)))
        (div_pos (hr0 c j) (by positivity))
    have h (j : Fin (m + 1)) : min (ρ c) (min (hm / 4) (min (d / (4 * G)) b)) ≤
        min (min (S c j / 2) ((η - S c j) / 2)) (r c j / (32 * (m + 1))) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_univ j))))
    refine ⟨min (ρ c) (min (hm / 4) (min (d / (4 * G)) b)),
      lt_min (hρ c) (lt_min (by positivity) (lt_min (by positivity) hb0)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      fun j => (h j).trans (min_le_right _ _), fun j => ?_⟩
    have h1 := (h j).trans (min_le_left _ _)
    exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _)⟩
  choose a ha haρ ham had har haS using hrad
  have hscale (c : C) (j : Fin (m + 1)) : 32 * (((m : ℝ) + 1) * a c) ≤ r c j := by
    have h := (le_div_iff₀ (by positivity)).mp (har c j)
    linarith
  have haκ (c : C) : a c ≤ ((m : ℝ) + 1) * a c :=
    le_mul_of_one_le_left (ha c).le (by simp)
  -- the cutoffs
  let β (c : C) : ContDiffBump (0 : Point) := ⟨a c / 2, a c, half_pos (ha c), half_lt_self (ha c)⟩
  let τ (c : C) : ContDiffBump (S c) := ⟨a c / 2, a c, half_pos (ha c), half_lt_self (ha c)⟩
  -- the cutoffs of the balls are radial
  let χ (c : C) (j : Fin (m + 1)) (x : Point) : ℝ := Real.smoothTransition
    (((3 * r c j / 4) ^ 2 - ‖x - p c j‖ ^ 2) / ((3 * r c j / 4) ^ 2 - (5 * r c j / 8) ^ 2))
  have hgap2 (c : C) (j) : 0 < (3 * r c j / 4) ^ 2 - (5 * r c j / 8) ^ 2 := by
    have h := mul_pos (hr0 c j) (hr0 c j)
    nlinarith
  have hχs (c : C) (j) : ContDiff ℝ ∞ (χ c j) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)
  have hχ1 (c : C) (j) (x : Point) (h : ‖x - p c j‖ ≤ 5 * r c j / 8) : χ c j x = 1 := by
    refine Real.smoothTransition.one_of_one_le ((one_le_div (hgap2 c j)).mpr ?_)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith
  have hχ0 (c : C) (j) (x : Point) (h : 3 * r c j / 4 ≤ ‖x - p c j‖) : χ c j x = 0 := by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_
      (hgap2 c j).le)
    have h2 := pow_le_pow_left₀ (by linarith [hr0 c j]) h 2
    linarith
  let κ (c : C) (z : MarkedPoint m) : ℝ :=
    (∏ j ∈ D c, β c (z.1 j - (c : MarkedPoint m).1 j)) * τ c z.2
  let X (c : C) (z : MarkedPoint m) : ℝ := ∏ j, χ c j (z.1 j)
  have hκs (c : C) : ContDiff ℝ ∞ (κ c) := by
    refine ContDiff.mul (contDiff_prod fun j _ => ?_) ((τ c).contDiff.comp contDiff_snd)
    exact (β c).contDiff.comp (((contDiff_apply ℝ Point j).comp contDiff_fst).sub contDiff_const)
  have hXs (c : C) : ContDiff ℝ ∞ (X c) :=
    contDiff_prod fun j _ => (hχs c j).comp ((contDiff_apply ℝ Point j).comp contDiff_fst)
  have hκne (c : C) (z : MarkedPoint m) (h : κ c z ≠ 0) :
      (∀ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ < a c) ∧ ‖z.2 - S c‖ < a c := by
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
    refine ⟨fun j hj => ?_, ?_⟩
    · have h3 := Finset.prod_ne_zero_iff.mp h1 j hj
      have h4 : z.1 j - (c : MarkedPoint m).1 j ∈ Function.support (β c) := h3
      rw [(β c).support_eq, mem_ball_zero_iff] at h4
      exact h4
    · have h4 : z.2 ∈ Function.support (τ c) := h2
      rwa [(τ c).support_eq, Metric.mem_ball, dist_eq_norm] at h4
  have hκt (c : C) : ∀ z ∈ tsupport (κ c),
      (∀ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ ≤ a c) ∧ ‖z.2 - S c‖ ≤ a c := by
    have hcl : IsClosed {z : MarkedPoint m |
        (∀ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ ≤ a c) ∧ ‖z.2 - S c‖ ≤ a c} := by
      refine IsClosed.and ?_ (isClosed_le (by fun_prop) continuous_const)
      have h : {z : MarkedPoint m | ∀ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ ≤ a c} =
          ⋂ j ∈ D c, {z : MarkedPoint m | ‖z.1 j - (c : MarkedPoint m).1 j‖ ≤ a c} := by
        ext z
        simp
      rw [h]
      exact isClosed_biInter fun j _ => isClosed_le
        ((((continuous_apply j).comp continuous_fst).sub continuous_const).norm) continuous_const
    exact closure_minimal (fun z hz => ⟨fun j hj => ((hκne c z hz).1 j hj).le,
      (hκne c z hz).2.le⟩) hcl
  have hXne (c : C) (z : MarkedPoint m) (h : X c z ≠ 0) (j) :
      z.1 j ∈ Metric.ball (p c j) (3 * r c j / 4) := by
    have h1 := Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ j)
    rw [Metric.mem_ball, dist_eq_norm]
    by_contra h2
    exact h1 (hχ0 c j _ (not_lt.mp h2))
  -- the finite subfamily
  let O (c : C) : Set (MarkedPoint m) :=
    {z | ‖z.2 - S c‖ < a c / 2 ∧ ∀ j ∈ D c, ‖z.1 j - (c : MarkedPoint m).1 j‖ < a c / 2}
  have hO (c : C) : IsOpen (O c) := by
    have h : O c = {z | ‖z.2 - S c‖ < a c / 2} ∩
        ⋂ j ∈ D c, {z : MarkedPoint m | ‖z.1 j - (c : MarkedPoint m).1 j‖ < a c / 2} := by
      ext z
      simp [O]
    rw [h]
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_biInter_finset fun j _ =>
      isOpen_lt ((((continuous_apply j).comp continuous_fst).sub continuous_const).norm)
        continuous_const)
  have hOself (c : C) : (c : MarkedPoint m) ∈ O c :=
    ⟨by simpa [hdel] using half_pos (ha c), fun j _ => by simpa using half_pos (ha c)⟩
  obtain ⟨F, hF⟩ := hCc.elim_finite_subcover O hO
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hOself ⟨z, hz⟩⟩)
  have hone (c : C) (z : MarkedPoint m) (hz : z ∈ O c) : κ c =ᶠ[𝓝 z] 1 := by
    filter_upwards [(hO c).mem_nhds hz] with w hw
    have h1 : ∀ j ∈ D c, β c (w.1 j - (c : MarkedPoint m).1 j) = 1 := fun j hj =>
      (β c).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (hw.2 j hj).le)
    have h2 : τ c w.2 = 1 := (τ c).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hw.1.le)
    simp only [κ, Finset.prod_eq_one h1, h2, one_mul, Pi.one_apply]
  -- the pieces
  let Idx : Finset (Finset C) := F.powerset.erase ∅
  have hI (i : Idx) : (i : Finset C).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp i.2).1
  let c₀ (i : Idx) : C := (hI i).choose
  have hc₀ (i : Idx) : c₀ i ∈ (i : Finset C) := (hI i).choose_spec
  let Pn (i : Idx) (z : MarkedPoint m) : ℝ := ∏ c ∈ (i : Finset C), -κ c z
  let u (i : Idx) (z : MarkedPoint m) : ℝ := -Pn i z * X (c₀ i) z * Φ z
  have hune (i : Idx) (z : MarkedPoint m) (h : u i z ≠ 0) :
      κ (c₀ i) z ≠ 0 ∧ X (c₀ i) z ≠ 0 := by
    have h1 := left_ne_zero_of_mul h
    refine ⟨fun h0 => left_ne_zero_of_mul h1 (neg_eq_zero.mpr ?_), right_ne_zero_of_mul h1⟩
    exact Finset.prod_eq_zero (hc₀ i) (by rw [h0, neg_zero])
  have hut (i : Idx) : tsupport (u i) ⊆ tsupport (κ (c₀ i)) :=
    closure_mono fun z hz => (hune i z hz).1
  have hus (i : Idx) : ContDiff ℝ ∞ (u i) :=
    (((contDiff_prod fun c _ => (hκs c).neg).neg).mul (hXs _)).mul hΦ
  have huc (i : Idx) : HasCompactSupport (u i) := by
    have h : IsCompact (Set.pi univ (fun j => Metric.closedBall (p (c₀ i) j) (r (c₀ i) j)) ×ˢ
        Metric.closedBall (S (c₀ i)) (a (c₀ i))) :=
      (isCompact_univ_pi fun j => isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    refine HasCompactSupport.intro h fun z hz => ?_
    by_contra hne
    obtain ⟨h1, h2⟩ := hune i z hne
    refine hz ⟨fun j _ => ?_, ?_⟩
    · have h3 := hXne _ z h2 j
      exact Metric.closedBall_subset_closedBall (by linarith [hr0 (c₀ i) j])
        (Metric.ball_subset_closedBall h3)
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hκne _ z h1).2.le
  have hdelay (i : Idx) (z : MarkedPoint m) (hz : z ∈ tsupport (u i)) (j : Fin (m + 1)) :
      |z.2 j - S (c₀ i) j| ≤ a (c₀ i) :=
    (norm_le_pi_norm (z.2 - S (c₀ i)) j).trans ((hκt _ z (hut i hz)).2)
  -- invariance
  have hinv (i : Idx) (j : Fin (m + 1)) (g : Point ≃ᵃⁱ[ℝ] Point)
      (hg' : g ∈ contactGroup v (K (c₀ i) j)) (x : Fin (m + 1) → Point)
      (t : Fin (m + 1) → ℝ) : u i (update x j (g (x j)), t) = u i (x, t) := by
    set c := c₀ i with hc
    rcases (K c j).eq_empty_or_nonempty with h0 | ⟨k, hk⟩
    · have h1 : g = 1 := by
        rw [h0, show contactGroup v ∅ = ⊥ by simp [contactGroup], Subgroup.mem_bot] at hg'
        exact hg'
      rw [h1, show (1 : Point ≃ᵃⁱ[ℝ] Point) (x j) = x j from rfl, update_eq_self]
    have hfix := contactGroup_apply_self hv (hball c j).centre hg'
    have hdist : ‖g (x j) - p c j‖ = ‖x j - p c j‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      conv_lhs => rw [← hfix]
      exact g.dist_map _ _
    by_cases hx : ‖x j - p c j‖ < r c j
    swap
    · have h1 (w : Point) (hw : ‖w - p c j‖ = ‖x j - p c j‖) : χ c j w = 0 := by
        refine hχ0 c j w ?_
        rw [hw]
        linarith [not_lt.mp hx, hr0 c j]
      have h2 (x' : Fin (m + 1) → Point) (hx' : ‖x' j - p c j‖ = ‖x j - p c j‖) :
          X c (x', t) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (h1 _ hx')
      simp only [u, ← hc]
      rw [h2 (update x j (g (x j))) (by rw [update_self, hdist]), h2 x rfl]
      simp
    -- both positions are near a face
    have hface (w : Point) (hw : ‖w - p c j‖ < r c j) : |bary v k w| ≤ d / 4 := by
      have h1 := hbary k w (p c j)
      rw [(hball c j).centre k hk, sub_zero] at h1
      refine h1.trans ?_
      rw [← hGd]
      exact mul_le_mul_of_nonneg_left (hw.le.trans ((hrle c j).trans hrmaxd)) hG0.le
    have hx' : ‖g (x j) - p c j‖ < r c j := by rwa [hdist]
    have hκ (c' : C) : κ c' (update x j (g (x j)), t) = κ c' (x, t) := by
      refine congrArg (· * τ c' t) (Finset.prod_congr rfl fun l hl => ?_)
      rcases eq_or_ne l j with rfl | hlj
      swap
      · simp only [update_of_ne hlj]
      have hzero (w : Point) (hw : ‖w - p c l‖ < r c l) :
          β c' (w - (c' : MarkedPoint m).1 l) = 0 := by
        refine (β c').zero_of_le_dist ?_
        rw [dist_zero_right]
        change a c' ≤ _
        by_contra h
        rw [not_le] at h
        have h1 := hbary k w ((c' : MarkedPoint m).1 l)
        have h2 : Deep v d ((c' : MarkedPoint m).1 l) := (Finset.mem_filter.mp hl).2
        have h3 : G * ‖w - (c' : MarkedPoint m).1 l‖ ≤ d / 4 := by
          rw [← hGd]
          exact mul_le_mul_of_nonneg_left (h.le.trans (had c')) hG0.le
        have h4 := (abs_le.mp (h1.trans h3)).1
        have h5 := (abs_le.mp (hface w hw)).2
        linarith [h2 k]
      simp only [update_self]
      rw [hzero _ hx', hzero _ hx]
    have hXeq : X c (update x j (g (x j)), t) = X c (x, t) := by
      refine Finset.prod_congr rfl fun l _ => ?_
      rcases eq_or_ne l j with rfl | hlj
      swap
      · simp only [update_of_ne hlj]
      simp only [update_self]
      simp only [χ, hdist]
    have hΦeq : Φ (update x j (g (x j)), t) = Φ (x, t) := by
      have h1 : d / 4 < d₀ := by
        have h2 : d ≤ d₀ := min_le_right _ _
        linarith
      exact hind j x t _ ⟨k, (hface _ hx').trans_lt h1⟩ ⟨k, (hface _ hx).trans_lt h1⟩
    simp only [u, Pn, ← hc, hκ, hXeq, hΦeq]
  -- assemble the pieces
  let P (i : Idx) : RemainderPiece v m K₀ Φ η δ d :=
    { p := p (c₀ i)
      r := r (c₀ i)
      K := K (c₀ i)
      I := I₀ (c₀ i)
      f := f (c₀ i)
      q := q (c₀ i)
      R := R (c₀ i)
      J := J (c₀ i)
      H := H (c₀ i)
      e := e (c₀ i)
      u := u i
      base := Y (c₀ i)
      delays := S (c₀ i)
      markChart := fun j => hchart _ (hpray _ j)
      gapChart := fun j => hchart _ (hqray _ j)
      κ := ((m : ℝ) + 1) * a (c₀ i)
      scale_pos := mul_pos (by positivity) (ha _)
      scale_le := hscale _
      markBall := hball _
      gapBall := gball _
      radius_pos := hr0 _
      radius_le := fun j => (hrle _ j).trans (min_le_left _ _)
      inner := fun j z hz => by
        set c := c₀ i
        have h1 := Metric.mem_ball.mp (hsub c j (Metric.mem_ball_self hm0))
        have h2 : r c j ≤ hg / 8 := (hrle c j).trans hrmaxg
        refine Metric.ball_subset_ball (by linarith [h2R c j, hg0]) (gsub c j ?_)
        rw [Metric.mem_ball] at hz ⊢
        have h3 := dist_triangle z (p c j) (Y c (markTime (S c) j))
        rw [dist_comm (p c j)] at h3
        linarith
      next := fun j z hz => by
        set c := c₀ i
        have h1 := Metric.mem_ball.mp (hsub c (j + 1) (Metric.mem_ball_self hm0))
        have h2 : r c (j + 1) ≤ hg / 8 := (hrle c (j + 1)).trans hrmaxg
        refine Metric.ball_subset_ball (by linarith [h2R c j, hg0]) (gsub c j ?_)
        rw [Metric.mem_ball] at hz ⊢
        have h3 := norm_next_mark_sub (hrays (hY c)) (fun l => ((hTs _ (hS c)).1 l).1)
          (hTs _ (hS c)).2 j
        rw [← dist_eq_norm] at h3
        have h4 := dist_triangle4 z (p c (j + 1)) (Y c (markTime (S c) (j + 1)))
          (Y c (markTime (S c) j))
        rw [dist_comm (p c (j + 1))] at h4
        have h5 := ((hTs _ (hS c)).1 j).2
        linarith
      smooth := hus i
      compact := huc i
      zero := fun z hz => by
        filter_upwards [hz] with w hw
        simp only [u, hw, Pi.zero_apply, mul_zero]
      support := fun z hz j =>
        Metric.ball_subset_closedBall (hXne _ z (hune i z hz).2 j)
      delay_mem := fun z hz j => by
        have h1 := abs_le.mp (hdelay i z hz j)
        have h2 := haS (c₀ i) j
        have h3 := (hTs _ (hS (c₀ i))).1 j
        exact ⟨by linarith [h3.1, h2.1], by linarith [h3.2, h2.2]⟩
      delay_near := fun z hz => by
        have h1 := Finset.sum_le_card_nsmul Finset.univ (fun j => |z.2 j - S (c₀ i) j|) _
          fun j _ => hdelay i z hz j
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        exact_mod_cast h1
      deep_near := fun z hz j hj => by
        have h1 : j ∈ D (c₀ i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hpos]⟩
        have h2 := (hκt _ z (hut i hz)).1 j h1
        rw [hpos] at h2
        exact h2.trans (haκ _)
      deep_free := fun j hj => by
        refine Finset.eq_empty_of_forall_notMem fun k hk => ?_
        set c := c₀ i
        have h1 := hbary k (Y c (markTime (S c) j)) (p c j)
        rw [(hball c j).centre k hk, sub_zero] at h1
        have h2 := hnear c j
        rw [hpos] at h2
        have h3 : G * ‖Y c (markTime (S c) j) - p c j‖ ≤ d / 4 := by
          rw [← hGd]
          exact mul_le_mul_of_nonneg_left (by
            linarith [hr0 c j, (hrle c j).trans hrmaxd]) hG0.le
        have h4 := (abs_le.mp (h1.trans h3)).2
        linarith [hj k]
      deep_exists := by
        set c := c₀ i
        obtain ⟨a', ha0, haL, hdp⟩ := hdeep (Y c) (hY c)
        obtain ⟨l, hl1, hl2⟩ := exists_consecutive_marks (hTs _ (hS c)).1 (hTs _ (hS c)).2 ha0
          haL (show 3 * η < a' + ℓ - a' by linarith)
        have hmono : markTime (S c) l.castSucc ≤ markTime (S c) l.succ := by
          rw [markTime_succ]
          linarith [((hTs _ (hS c)).1 l.castSucc).1]
        exact ⟨l.castSucc, fun k => (min_le_left _ _).trans (hdp _ ⟨hl1, hmono.trans hl2⟩ k)⟩
      base_mem := hY _
      base_near := fun j => by
        have h1 := Metric.mem_ball.mp (hsub (c₀ i) j (Metric.mem_ball_self hm0))
        rw [dist_comm, dist_eq_norm] at h1
        have h2 : r (c₀ i) j ≤ δ := (hrle _ j).trans (min_le_left _ _)
        linarith [hr0 (c₀ i) j]
      invariant := fun j g hg' x t => hinv i j g hg' x t }
  -- the sum
  let χP : MarkedPoint m → ℝ := fun z => ∑ i : Idx, -Pn i z * X (c₀ i) z
  let E := Fintype.equivFin Idx
  refine ⟨Fintype.card Idx, fun n => P (E.symm n), χP, fun z => ?_, fun y hy s hs => ?_⟩
  · rw [Finset.sum_mul]
    exact E.symm.sum_comp (fun i => u i z)
  set z : MarkedPoint m := (fun j => y (markTime s j), s) with hz
  have hzC : z ∈ C := ⟨(y, s), ⟨hy, hs⟩, rfl⟩
  obtain ⟨c, hcF, hzc⟩ := mem_iUnion₂.mp (hF hzC)
  -- in every term either the cutoffs vanish or the ball cutoff is one
  have hterm : ∀ i : Idx, ∀ᶠ w in 𝓝 z, -Pn i w * X (c₀ i) w = -Pn i w := by
    intro i
    by_cases h : z ∈ tsupport (κ (c₀ i))
    swap
    · have h1 := notMem_tsupport_iff_eventuallyEq.mp h
      filter_upwards [h1] with w hw
      have h2 : Pn i w = 0 := Finset.prod_eq_zero (hc₀ i) (by rw [hw]; simp)
      rw [h2, neg_zero, zero_mul]
    set c' := c₀ i
    have h1 := hκt c' z h
    have h2 := hρsep c' z hzC (h1.2.trans (haρ c')) fun j hj => (h1.1 j hj).trans (haρ c')
    have h3 : ∀ j, z.1 j ∈ Metric.ball (p c' j) (5 * r c' j / 8) := by
      intro j
      have h4 := (norm_le_pi_norm (z.1 - (c' : MarkedPoint m).1) j).trans_lt h2
      rw [Pi.sub_apply] at h4
      have h5 := hnear c' j
      have h6 := norm_sub_le_norm_sub_add_norm_sub (z.1 j) ((c' : MarkedPoint m).1 j) (p c' j)
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [h2r c' j]
    have h7 : ∀ᶠ w in 𝓝 z, ∀ j, w.1 j ∈ Metric.ball (p c' j) (5 * r c' j / 8) := by
      refine eventually_all.mpr fun j => ?_
      exact (((continuous_apply j).comp continuous_fst).continuousAt
        (x := z)).eventually_mem (Metric.isOpen_ball.mem_nhds (h3 j))
    filter_upwards [h7] with w hw
    have h8 : X c' w = 1 := Finset.prod_eq_one fun j _ => hχ1 c' j _ (by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp (hw j)).le)
    rw [h8, mul_one]
  filter_upwards [eventually_all.mpr hterm, hone c z hzc] with w hw hw1
  have h1 : χP w = ∑ i : Idx, -Pn i w := Finset.sum_congr rfl fun i _ => hw i
  have h2 : ∑ i : Idx, -Pn i w = -∑ t ∈ Idx, ∏ c ∈ t, -κ c w := by
    rw [Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_coe_sort Idx fun t => ∏ c ∈ t, -κ c w)
  have h3 : ∏ c ∈ F, (1 + -κ c w) = 0 :=
    Finset.prod_eq_zero hcF (by rw [hw1]; simp)
  rw [Finset.prod_one_add, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset F),
    Finset.prod_empty] at h3
  rw [h1, h2]
  change -∑ t ∈ F.powerset.erase ∅, ∏ c ∈ t, -κ c w = 1
  linarith

end HearingTetrahedra.Wave.RowEvaluation
