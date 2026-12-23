import HearingTetrahedra.Wave.OrbitCover.OpticalEndJoin
import HearingTetrahedra.Wave.OrbitCover.OpticalEndPiece

/-!
# The glide band at the ray of an optical row

The ray of an optical two-mirror row is the end of a family of periodic rays of the same length.
Near the active edge a member is a line folded into the wedge, and at the two mirrors it is a
line folded in the plane of a face.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {i j k l : Face} {D : EdgeWedge v (edgeRegion v i j)} {p q g g' : Point}
  {ψ φ χ ρ h h' σ L d c : ℝ} {m : ℤ} {y : Path}

/-- The line with displacement `s` along `w` and direction `u`, folded in the plane of a face. -/
def mirrorPiece (v : Tet) (n : Face) (A w u : Point) (s t : ℝ) : Point :=
  planeFold v n (A + s • w + t • u)

/-- The piece at a mirror is continuous. -/
theorem continuous_mirrorPiece (n : Face) (A w u : Point) :
    Continuous fun z : ℝ × ℝ => mirrorPiece v n A w u z.1 z.2 := by
  have h1 := continuous_planeFold (v := v) n
  unfold mirrorPiece
  fun_prop

/-- **The glide band.** The times near zero, near the first mirror and near the second mirror
cover a period, and on them the members of the family are the three folded lines. -/
structure EndBand (D : EdgeWedge v (edgeRegion v i j)) (k l : Face) (p q g g' : Point)
    (χ h L δ η b S : ℝ) (y : Path) (c : ℝ → Path) : Prop where
  /-- The half width of the edge window. -/
  δ_pos : 0 < δ
  /-- The half width of the overlap between the mirrors. -/
  η_pos : 0 < η
  /-- The width of the band. -/
  S_pos : 0 < S
  /-- The edge window meets only the first mirror window. -/
  left : 2 * δ < b - η
  /-- The edge window meets only the second mirror window in the next period. -/
  right : b + η < L - 2 * δ
  /-- The passage around the edge. -/
  at_edge : ∀ s ∈ Ico 0 S, ∀ t ∈ Ioo (-(2 * δ)) (2 * δ), c s t = edgePiece D p g χ s t
  /-- The passage at the first mirror. -/
  at_first : ∀ s ∈ Ico 0 S, ∀ t ∈ Ioo (δ / 2) (b + η), c s t = mirrorPiece v k D.foot g' q s t
  /-- The passage at the second mirror. -/
  at_second : ∀ s ∈ Ico 0 S, ∀ t ∈ Ioo (b - η) (L - δ / 2),
    c s t = mirrorPiece v l D.foot g p s (t - L)
  /-- The members are periodic rays. -/
  ray : ∀ s ∈ Ico 0 S, c s ∈ rays v L
  /-- The family starts at the ray of the row. -/
  zero : c 0 = y
  /-- Away from the edge window the members are farther from the edge than their lines. -/
  apart : ∀ s ∈ Ico 0 S, ∀ t, t ∈ Ioo (δ / 2) (b + η) ∨ t ∈ Ioo (b - η) (L - δ / 2) →
    (s * h) ^ 2 < D.distSq (c s t)

/-- A positive continuous function stays positive near a compact set of times. -/
theorem eventually_pos_of_compact {K : Set ℝ} (hK : IsCompact K) {G : ℝ × ℝ → ℝ}
    (hG : Continuous G) (h0 : ∀ t ∈ K, 0 < G (0, t)) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ t ∈ K, 0 < G (s, t) :=
  hK.eventually_forall_of_forall_eventually fun t ht =>
    hG.continuousAt.eventually (lt_mem_nhds (h0 t ht))

/-- A point off one of the two active faces is off the edge. -/
theorem EdgeWedge.Walls.distSq_pos (H : D.Walls i j) {x : Point} (hx : 0 < bary v i x) :
    0 < D.distSq x := by
  rw [H.bary_i] at hx
  have h1 : 0 < ⟪x - D.foot, D.b⟫ := pos_of_mul_pos_right hx H.pos_i.le
  have h2 := sq_nonneg ⟪x - D.foot, D.a⟫
  rw [EdgeWedge.distSq]
  positivity

namespace EndFrame

variable (F : EndFrame D k l L p q g g' ψ φ χ ρ h h' σ m)

include F

/-- The distance of a displaced point on the arriving line from the foot. -/
theorem norm_move (s t : ℝ) : ‖s • g + t • p‖ ≤ |s| + |t| := by
  have hg : ‖g‖ = 1 := by
    have h1 := F.norm_g
    rw [real_inner_self_eq_norm_sq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
  have hp : ‖p‖ = 1 := by
    have h1 := F.norm_p
    rw [real_inner_self_eq_norm_sq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hg, hp, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]

/-- The mirrors carry the line of the departure to the line of the arrival. -/
theorem return_line (s t : ℝ) :
    reflectFace v l (reflectFace v k (D.foot + s • g' + t • q)) =
      D.foot + s • g + (t - L) • p := by
  rw [add_assoc, reflectFace_add, reflectFace_add, F.return_foot, reflectDir_add, reflectDir_add,
    reflectDir_smul, reflectDir_smul, reflectDir_smul, reflectDir_smul, F.return_q, F.return_g]
  module

/-- **The ray of an optical row is the end of a glide band.** -/
theorem exists_endBand (H : D.Walls i j) (hv : AffineIndependent ℝ v)
    (hcover : ∀ n : Face, n = i ∨ n = j ∨ n = k ∨ n = l)
    (R : EndRay v i j k l D.foot p q L d c y) :
    ∃ (δ η b S : ℝ) (cf : ℝ → Path), EndBand D k l p q g g' χ h L δ η b S y cf ∧
      b ∈ Ioo d c ∧ 2 * δ < d ∧ 2 * δ < L - c ∧
        ∀ t ∈ Icc (-δ) δ, 0 < bary v k (y t) ∧ 0 < bary v l (y t) := by
  obtain ⟨ε, hε, before, after⟩ := F.exists_cone
  have hd := R.d_pos
  have hdc := R.d_lt
  have hcL := R.c_lt
  have hk := grad_ne_zero hv k
  have hl := grad_ne_zero hv l
  have hin := PeriodicRay.inside R.ray
  have hq : ‖q‖ = 1 := by
    have h1 := F.norm_q
    rw [real_inner_self_eq_norm_sq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
  have hp : ‖p‖ = 1 := by
    have h1 := F.norm_p
    rw [real_inner_self_eq_norm_sq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
  -- a neighbourhood of the foot off the mirrors
  obtain ⟨r, hr, ball⟩ : ∃ r : ℝ, 0 < r ∧
      ∀ x, dist x D.foot < r → 0 < bary v k x ∧ 0 < bary v l x := by
    have h1 := ((continuous_bary (v := v) k).tendsto D.foot).eventually (lt_mem_nhds R.foot_k)
    have h2 := ((continuous_bary (v := v) l).tendsto D.foot).eventually (lt_mem_nhds R.foot_l)
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
    exact ⟨r, hr, fun x hx => h3 hx⟩
  obtain ⟨δ, hδ, δr, δd, δc⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ < r ∧ 2 * δ < d ∧ 2 * δ < L - c := by
    refine ⟨min r (min d (L - c)) / 5, by
      have h1 : 0 < min r (min d (L - c)) := lt_min hr (lt_min hd (by linarith))
      linarith, ?_⟩
    have h1 := min_le_left r (min d (L - c))
    have h2 := (min_le_right r (min d (L - c))).trans (min_le_left _ _)
    have h3 := (min_le_right r (min d (L - c))).trans (min_le_right _ _)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  set b := (d + c) / 2 with hb
  set η := (c - d) / 4 with hη
  have hη0 : 0 < η := by linarith
  have left : 2 * δ < b - η := by linarith
  have right : b + η < L - 2 * δ := by linarith
  have slope_k : bary v k D.foot + d * ⟪grad v k, q⟫ = 0 := by rw [← bary_along]; exact R.hit_k
  have slope_l : bary v l D.foot + (c - L) * ⟪grad v l, p⟫ = 0 := by
    rw [← bary_along]; exact R.hit_l
  have nk : ⟪grad v k, q⟫ < 0 := by
    by_contra! h1
    linarith [mul_nonneg hd.le h1, R.foot_k]
  have nl : 0 < ⟪grad v l, p⟫ := by
    by_contra! h1
    linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : c - L ≤ 0) h1, R.foot_l]
  -- the conditions on the displacement
  have cF := continuous_mirrorPiece (v := v) k D.foot g' q
  have cG : Continuous fun z : ℝ × ℝ => mirrorPiece v l D.foot g p z.1 (z.2 - L) :=
    (continuous_mirrorPiece (v := v) l D.foot g p).comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const))
  have F0 (t : ℝ) (ht : t ∈ Ioo 0 c) : mirrorPiece v k D.foot g' q 0 t = y t := by
    rw [mirrorPiece, zero_smul, add_zero, R.fold_k t ht]
  have G0 (t : ℝ) (ht : t ∈ Ioo d L) : mirrorPiece v l D.foot g p 0 (t - L) = y t := by
    rw [mirrorPiece, zero_smul, add_zero, R.fold_l t ht]
  have ev₁ := eventually_pos_of_compact (isCompact_Icc (a := b - η) (b := b + η))
    (G := fun z => -bary v k (D.foot + z.1 • g' + z.2 • q))
    ((continuous_bary (v := v) k).comp (by fun_prop)).neg (fun t ht => by
      change 0 < -bary v k (D.foot + (0 : ℝ) • g' + t • q)
      rw [zero_smul, add_zero, bary_along]
      have h1 : (t - d) * ⟪grad v k, q⟫ < 0 := mul_neg_of_pos_of_neg (by linarith [ht.1]) nk
      linarith)
  have ev₂ := eventually_pos_of_compact (isCompact_Icc (a := b - η) (b := b + η))
    (G := fun z => -bary v l (D.foot + z.1 • g + (z.2 - L) • p))
    ((continuous_bary (v := v) l).comp (by fun_prop)).neg (fun t ht => by
      change 0 < -bary v l (D.foot + (0 : ℝ) • g + (t - L) • p)
      rw [zero_smul, add_zero, bary_along]
      have h1 : 0 < (c - t) * ⟪grad v l, p⟫ := mul_pos (by linarith [ht.2]) nl
      linarith)
  have pos₁ (n : Face) (hn : ∀ t ∈ Ioo 0 c, 0 < bary v n (y t)) :=
    eventually_pos_of_compact (isCompact_Icc (a := δ / 2) (b := b + η))
      (G := fun z => bary v n (mirrorPiece v k D.foot g' q z.1 z.2))
      ((continuous_bary (v := v) n).comp cF) (fun t ht => by
        change 0 < bary v n (mirrorPiece v k D.foot g' q 0 t)
        have h1 : t ∈ Ioo 0 c := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [F0 t h1]
        exact hn t h1)
  have pos₂ (n : Face) (hn : ∀ t ∈ Ioo d L, 0 < bary v n (y t)) :=
    eventually_pos_of_compact (isCompact_Icc (a := b - η) (b := L - δ / 2))
      (G := fun z => bary v n (mirrorPiece v l D.foot g p z.1 (z.2 - L)))
      ((continuous_bary (v := v) n).comp cG) (fun t ht => by
        change 0 < bary v n (mirrorPiece v l D.foot g p 0 (t - L))
        have h1 : t ∈ Ioo d L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [G0 t h1]
        exact hn t h1)
  have csq : Continuous fun z : ℝ × ℝ => (z.1 * h) ^ 2 := by fun_prop
  have far₁ := eventually_pos_of_compact (isCompact_Icc (a := δ / 2) (b := b + η))
    (G := fun z => D.distSq (mirrorPiece v k D.foot g' q z.1 z.2) - (z.1 * h) ^ 2)
    ((D.continuous_distSq.comp cF).sub csq) (fun t ht => by
      change 0 < D.distSq (mirrorPiece v k D.foot g' q 0 t) - (0 * h) ^ 2
      have h1 : t ∈ Ioo 0 c := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [F0 t h1, zero_mul, zero_pow two_ne_zero, sub_zero]
      exact H.distSq_pos (R.first t h1).1)
  have far₂ := eventually_pos_of_compact (isCompact_Icc (a := b - η) (b := L - δ / 2))
    (G := fun z => D.distSq (mirrorPiece v l D.foot g p z.1 (z.2 - L)) - (z.1 * h) ^ 2)
    ((D.continuous_distSq.comp cG).sub csq) (fun t ht => by
      change 0 < D.distSq (mirrorPiece v l D.foot g p 0 (t - L)) - (0 * h) ^ 2
      have h1 : t ∈ Ioo d L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [G0 t h1, zero_mul, zero_pow two_ne_zero, sub_zero]
      exact H.distSq_pos (R.second t h1).1)
  obtain ⟨S₀, hS₀, small⟩ := Metric.eventually_nhds_iff.mp ((ev₁.and ev₂).and
    (((pos₁ i fun t ht => (R.first t ht).1).and ((pos₁ j fun t ht => (R.first t ht).2.1).and
      (pos₁ l fun t ht => (R.first t ht).2.2))).and
    (((pos₂ i fun t ht => (R.second t ht).1).and ((pos₂ j fun t ht => (R.second t ht).2.1).and
      (pos₂ k fun t ht => (R.second t ht).2.2))).and (far₁.and far₂))))
  set S := min S₀ (min δ (ε * (δ / 2))) with hS
  have S0 : 0 < S := lt_min hS₀ (lt_min hδ (by positivity))
  have S1 : S ≤ S₀ := min_le_left _ _
  have S2 : S ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have S3 : S ≤ ε * (δ / 2) := (min_le_right _ _).trans (min_le_right _ _)
  have cone (s : ℝ) (hs : s ∈ Ico 0 S) (t : ℝ) (ht : δ / 2 ≤ t) : |s| < ε * t := by
    rw [abs_of_nonneg hs.1]
    exact (hs.2.trans_le S3).trans_le (mul_le_mul_of_nonneg_left ht hε.le)
  have piece_before (s : ℝ) (hs : s ∈ Ico 0 S) (t : ℝ) (ht : t ≤ -(δ / 2)) :
      edgePiece D p g χ s t = D.foot + s • g + t • p :=
    H.edgePiece_before (Ioo_subset_Icc_self
      (before s t (by linarith) (cone s hs (-t) (by linarith))))
  have piece_after (s : ℝ) (hs : s ∈ Ico 0 S) (t : ℝ) (ht : δ / 2 ≤ t) :
      edgePiece D p g χ s t = D.foot + s • g' + t • q :=
    F.edgePiece_after H (Ioo_subset_Icc_self (after s t (by linarith) (cone s hs t ht)))
  have near (s : ℝ) (hs : s ∈ Ico 0 S) (t : ℝ) (ht : t ∈ Ioo (-(2 * δ)) (2 * δ)) :
      0 < bary v k (edgePiece D p g χ s t) ∧ 0 < bary v l (edgePiece D p g χ s t) := by
    refine ball _ ?_
    rw [H.dist_edgePiece]
    have h1 := F.norm_move s t
    have h2 : |t| < 2 * δ := abs_lt.mpr ht
    rw [abs_of_nonneg hs.1] at h1
    linarith [hs.2]
  -- the ray of the row is the member with displacement zero
  have y_edge (t : ℝ) (ht : t ∈ Ioo (-(2 * δ)) (2 * δ)) : y t = edgePiece D p g χ 0 t := by
    rcases lt_trichotomy t 0 with h1 | h1 | h1
    · rw [H.edgePiece_before (Ioo_subset_Icc_self
        (before 0 t h1 (by rw [abs_zero]; exact mul_pos hε (by linarith)))), zero_smul, add_zero]
      exact R.arrive t ⟨by linarith [ht.1], h1.le⟩
    · have h2 := H.dist_edgePiece (p := p) (g := g) (χ := χ) 0 t
      rw [h1, zero_smul, zero_smul, add_zero, norm_zero] at h2
      rw [h1, dist_eq_zero.mp h2, R.depart 0 ⟨le_rfl, hd.le⟩, zero_smul, add_zero]
    · rw [F.edgePiece_after H (Ioo_subset_Icc_self
        (after 0 t h1 (by rw [abs_zero]; exact mul_pos hε h1))), zero_smul, add_zero]
      exact R.depart t ⟨h1.le, by linarith [ht.2]⟩
  -- the members
  have member (s : ℝ) : ∃ z : Path, s ∈ Ico 0 S →
      (∀ t ∈ Ioo (-(2 * δ)) (2 * δ), z t = edgePiece D p g χ s t) ∧
      (∀ t ∈ Ioo (δ / 2) (b + η), z t = mirrorPiece v k D.foot g' q s t) ∧
      (∀ t ∈ Ioo (b - η) (L - δ / 2), z t = mirrorPiece v l D.foot g p s (t - L)) ∧
      z ∈ rays v L ∧ (s = 0 → z = y) := by
    by_cases hs : s ∈ Ico 0 S
    swap
    · exact ⟨y, fun h1 => absurd h1 hs⟩
    rcases hs.1.eq_or_lt with h0 | h0
    · refine ⟨y, fun _ => ⟨?_, ?_, ?_, R.ray, fun _ => rfl⟩⟩ <;> rw [← h0] <;> intro t ht
      · exact y_edge t ht
      · exact (F0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm
      · exact (G0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm
    obtain ⟨⟨n₁, n₂⟩, ⟨a₁, a₂, a₃⟩, ⟨b₁, b₂, b₃⟩, -, -⟩ := small (y := s) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos h0]
      exact hs.2.trans_le S1)
    obtain ⟨z, per, z₁, z₂, z₃⟩ := exists_glued (E := edgePiece D p g χ s)
      (F₁ := mirrorPiece v k D.foot g' q s)
      (F₂ := fun t => mirrorPiece v l D.foot g p s (t - L)) hδ hη0 left right
      (fun t ht => by
        have h1 := piece_after s hs t ht.1.le
        have h2 := (near s hs t ⟨by linarith [ht.1], ht.2⟩).1
        rw [h1] at h2
        rw [h1, mirrorPiece, planeFold_of_nonneg h2.le])
      (fun t ht => by
        have h1 := n₁ t (Ioo_subset_Icc_self ht)
        have h2 := n₂ t (Ioo_subset_Icc_self ht)
        change 0 < -bary v k (D.foot + s • g' + t • q) at h1
        change 0 < -bary v l (D.foot + s • g + (t - L) • p) at h2
        rw [mirrorPiece, mirrorPiece, planeFold_of_nonpos (by linarith),
          planeFold_of_nonpos (by linarith), ← F.return_line, reflectFace_reflectFace hv])
      (fun t ht => by
        have h1 := piece_before s hs t ht.2.le
        have h2 := (near s hs t ⟨ht.1, by linarith [ht.2]⟩).2
        rw [h1] at h2
        change mirrorPiece v l D.foot g p s (t + L - L) = _
        rw [add_sub_cancel_right, h1, mirrorPiece, planeFold_of_nonneg h2.le])
    have zin (t : ℝ) : Inside v (z t) := by
      obtain ⟨n, h1⟩ := exists_window hδ hη0 left right t
      rw [← per.sub_zsmul_eq n]
      intro f
      rcases h1 with h1 | h1 | h1
      · rw [z₁ _ h1]
        obtain ⟨h2, h3⟩ := H.edgePiece_inside (p := p) (g := g) (χ := χ) s (t - n • L)
        obtain ⟨h4, h5⟩ := near s hs _ h1
        rcases hcover f with rfl | rfl | rfl | rfl
        exacts [h2, h3, h4.le, h5.le]
      · rw [z₂ _ h1]
        have h2 := Ioo_subset_Icc_self h1
        rcases hcover f with rfl | rfl | rfl | rfl
        · exact (a₁ _ h2).le
        · exact (a₂ _ h2).le
        · rw [mirrorPiece, bary_planeFold hk]
          exact abs_nonneg _
        · exact (a₃ _ h2).le
      · rw [z₃ _ h1]
        have h2 := Ioo_subset_Icc_self h1
        rcases hcover f with rfl | rfl | rfl | rfl
        · exact (b₁ _ h2).le
        · exact (b₂ _ h2).le
        · exact (b₃ _ h2).le
        · rw [mirrorPiece, bary_planeFold hl]
          exact abs_nonneg _
    have zlaw (t : ℝ) : ReflectsAt v z t := by
      obtain ⟨n, h1⟩ := exists_window hδ hη0 left right t
      have hc : Tendsto (fun u : ℝ => u - n • L) (𝓝 t) (𝓝 (t - n • L)) :=
        (continuous_id.sub continuous_const).tendsto t
      rcases h1 with h1 | h1 | h1
      · refine reflectsAt_congr (F.reflectsAt_edgePiece H h0 (t - n • L)) ?_
        filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds h1)] with u hu
        rw [← per.sub_zsmul_eq n, z₁ _ hu]
      · refine reflectsAt_congr
          (reflectsAt_planeFold hv k (D.foot + s • g') q hq (t - n • L)) ?_
        filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds h1)] with u hu
        rw [← per.sub_zsmul_eq n, z₂ _ hu, mirrorPiece]
      · refine reflectsAt_congr (c := n • L + L) (reflectsAt_planeFold hv l (D.foot + s • g) p hp
          (t - (n • L + L))) ?_
        filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds h1)] with u hu
        rw [← per.sub_zsmul_eq n, z₃ _ hu, mirrorPiece, sub_sub]
    obtain ⟨x, hx, hray⟩ := exists_periodicRay_of_reflectsAt zin per zlaw
    exact ⟨x, fun _ => ⟨fun t ht => by rw [hx, z₁ t ht], fun t ht => by rw [hx, z₂ t ht],
      fun t ht => by rw [hx, z₃ t ht], hray, fun h1 => absurd h1 h0.ne'⟩⟩
  choose cf hcf using member
  refine ⟨δ, η, b, S, cf,
    { δ_pos := hδ
      η_pos := hη0
      S_pos := S0
      left := left
      right := right
      at_edge := fun s hs => (hcf s hs).1
      at_first := fun s hs => (hcf s hs).2.1
      at_second := fun s hs => (hcf s hs).2.2.1
      ray := fun s hs => (hcf s hs).2.2.2.1
      zero := (hcf 0 ⟨le_rfl, S0⟩).2.2.2.2 rfl
      apart := fun s hs t ht => ?_ }, ⟨by linarith, by linarith⟩, δd, δc, fun t ht => ?_⟩
  swap
  · have h1 : t ∈ Ioo (-(2 * δ)) (2 * δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [y_edge t h1]
    exact near 0 ⟨le_rfl, S0⟩ t h1
  obtain ⟨-, -, -, f₁, f₂⟩ := small (y := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_le S1)
  rcases ht with ht | ht
  · rw [(hcf s hs).2.1 t ht]
    exact sub_pos.mp (f₁ t (Ioo_subset_Icc_self ht))
  · rw [(hcf s hs).2.2.1 t ht]
    exact sub_pos.mp (f₂ t (Ioo_subset_Icc_self ht))

end EndFrame

namespace EndBand

variable {δ η b S : ℝ} {cf : ℝ → Path} (E : EndBand D k l p q g g' χ h L δ η b S y cf)

include E

/-- The band is continuous up to its end. -/
theorem continuousOn (F : EndFrame D k l L p q g g' ψ φ χ ρ h h' σ m) :
    ContinuousOn cf (Ico 0 S) := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  rintro ⟨s, t⟩ ⟨hs, -⟩
  obtain ⟨n, h1⟩ := exists_window E.δ_pos E.η_pos E.left E.right t
  have hc : ContinuousAt (fun z : ℝ × ℝ => (z.1, z.2 - n • L)) (s, t) := by fun_prop
  have hc2 : Tendsto (fun z : ℝ × ℝ => z.2 - n • L) (𝓝 (s, t)) (𝓝 (t - n • L)) :=
    (continuous_snd.sub continuous_const).tendsto (s, t)
  have finish {G : ℝ × ℝ → Point} {I : Set ℝ} (hI : IsOpen I) (ht : t - n • L ∈ I)
      (hG : ContinuousAt G (s, t - n • L))
      (he : ∀ s ∈ Ico 0 S, ∀ t ∈ I, cf s t = G (s, t)) :
      ContinuousWithinAt (Function.uncurry fun x y => cf x y) (Ico 0 S ×ˢ univ) (s, t) := by
    have h2 : ContinuousAt (fun z : ℝ × ℝ => G (z.1, z.2 - n • L)) (s, t) :=
      ContinuousAt.comp (g := G) (f := fun z : ℝ × ℝ => (z.1, z.2 - n • L)) hG hc
    have h3 (z : ℝ × ℝ) (hz : z.1 ∈ Ico 0 S) (hz2 : z.2 - n • L ∈ I) :
        Function.uncurry (fun x y => cf x y) z = G (z.1, z.2 - n • L) := by
      rw [← he z.1 hz _ hz2]
      exact ((PeriodicRay.periodic (E.ray z.1 hz)).sub_zsmul_eq n).symm
    refine h2.continuousWithinAt.congr_of_eventuallyEq ?_ (h3 (s, t) hs ht)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hc2.eventually (hI.mem_nhds ht))] with z hz hz2
    exact h3 z hz.1 hz2
  rcases h1 with h1 | h1 | h1
  · exact finish isOpen_Ioo h1 (F.continuousAt_edgePiece s _ hs.1) E.at_edge
  · exact finish isOpen_Ioo h1 (continuous_mirrorPiece (v := v) k D.foot g' q).continuousAt
      E.at_first
  · refine finish (G := fun z => mirrorPiece v l D.foot g p z.1 (z.2 - L)) isOpen_Ioo h1
      (((continuous_mirrorPiece (v := v) l D.foot g p).comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const))).continuousAt) E.at_second

/-- Two members of the band with a small displacement that differ by a time shift are equal: the
least distance of a member from the edge is that of its line. -/
theorem injective (H : D.Walls i j) (F : EndFrame D k l L p q g g' ψ φ χ ρ h h' σ m) :
    ∃ S' ∈ Ioc 0 S, ∀ s ∈ Ico 0 S', ∀ t ∈ Ico 0 S', ∀ a : ℝ,
      (∀ u, cf t u = cf s (u + a)) → s = t := by
  have hδ := E.δ_pos
  have hspeed := F.speed_ne
  obtain ⟨r, hr, small⟩ : ∃ r : ℝ, 0 < r ∧
      ∀ s, |s| < r → -(s * h' / (σ * ρ)) ∈ Ioo (-(2 * δ)) (2 * δ) := by
    have h1 : ContinuousAt (fun s : ℝ => -(s * h' / (σ * ρ))) 0 := by fun_prop
    have h2 := h1.eventually (isOpen_Ioo.mem_nhds (show -(0 * h' / (σ * ρ)) ∈
      Ioo (-(2 * δ)) (2 * δ) by rw [zero_mul, zero_div, neg_zero]; constructor <;> linarith))
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.mp h2
    exact ⟨r, hr, fun s hs => h3 (by rwa [Real.dist_eq, sub_zero])⟩
  have low (s : ℝ) (hs : s ∈ Ico 0 S) (u : ℝ) : (s * h) ^ 2 ≤ D.distSq (cf s u) := by
    obtain ⟨n, h1⟩ := exists_window E.δ_pos E.η_pos E.left E.right u
    rw [← (PeriodicRay.periodic (E.ray s hs)).sub_zsmul_eq n]
    rcases h1 with h1 | h1
    · rw [E.at_edge s hs _ h1, F.distSq_edgePiece H]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · exact (E.apart s hs _ h1).le
  have attained (s : ℝ) (hs : s ∈ Ico 0 S) (hsr : |s| < r) :
      ∃ u, D.distSq (cf s u) = (s * h) ^ 2 := by
    refine ⟨-(s * h' / (σ * ρ)), ?_⟩
    rw [E.at_edge s hs _ (small s hsr), F.distSq_edgePiece H, neg_mul, div_mul_cancel₀ _ hspeed]
    ring
  refine ⟨min S r, ⟨lt_min E.S_pos hr, min_le_left _ _⟩, fun s hs t ht a ha => ?_⟩
  have hs' : s ∈ Ico 0 S := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have ht' : t ∈ Ico 0 S := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  obtain ⟨u₁, e₁⟩ := attained s hs' (by
    rw [abs_of_nonneg hs.1]; exact hs.2.trans_le (min_le_right _ _))
  obtain ⟨u₂, e₂⟩ := attained t ht' (by
    rw [abs_of_nonneg ht.1]; exact ht.2.trans_le (min_le_right _ _))
  have h1 := low t ht' (u₁ - a)
  rw [ha, sub_add_cancel, e₁] at h1
  have h2 := low s hs' (u₂ + a)
  rw [← ha, e₂] at h2
  have h3 : s * h = t * h :=
    (pow_left_inj₀ (mul_nonneg hs.1 F.side.le) (mul_nonneg ht.1 F.side.le) two_ne_zero).mp
      (le_antisymm h2 h1)
  exact mul_right_cancel₀ F.side.ne' h3

end EndBand

end HearingTetrahedra.Wave.OrbitCover
