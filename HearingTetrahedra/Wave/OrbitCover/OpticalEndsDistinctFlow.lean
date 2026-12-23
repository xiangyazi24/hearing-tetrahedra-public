import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctArc

/-!
# The displaced flow of an unfolded ray

A closed ray made of folded straight pieces is displaced by an arbitrary small vector, not only by
the vectors fixed by the composite of its motions. The displaced path starts parallel to the ray,
follows the image law at all positive times, and at every interior position of the ray it is an
isometric image of the displaced line. It closes up only for the fixed vectors.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.ImageEvaluation.Unfolding (shiftAt norm_shiftAt shiftAt_turn pieceAt)
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {y : ℝ → Point} {L : ℝ} {n : ℕ} {τ : ℕ → ℝ} {d : ℕ → Point}
  {M : ℕ → Point ≃ᵃⁱ[ℝ] Point} {c : ℕ → Point}

/-- The number of the piece that contains a time. -/
def pieceIndex (τ : ℕ → ℝ) (s : ℝ) : ℕ := sInf {j | s < τ (j + 1)}

/-- The path displaced by the vector `w` at the time zero. -/
def moved (v : Fin 4 → Point) (y : ℝ → Point) (τ : ℕ → ℝ) (d : ℕ → Point)
    (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point) (w : Point) (s : ℝ) : Point :=
  pieceAt v y τ d M c w (pieceIndex τ s) s

/-- Displacements below `ρ` keep all starts in the interior and all pieces off the faces that do
not contain their chart points. -/
structure FlowRoom (v : Fin 4 → Point) (y : ℝ → Point) (τ : ℕ → ℝ) (c : ℕ → Point)
    (ρ : ℝ) : Prop where
  /-- The radius is positive. -/
  radius : 0 < ρ
  /-- Points near a start are interior points. -/
  start : ∀ j x, dist x (y (τ j)) < 2 * ρ → ∀ k, 0 < bary v k x
  /-- Points near a piece are off the faces away from its chart point. -/
  away : ∀ j, ∀ s ∈ Icc (τ j) (τ (j + 1)), ∀ x, dist x (y s) ≤ ρ →
    ∀ k, k ∉ contactFaces v (c j) → 0 < bary v k x

/-- There is room along all pieces. -/
theorem exists_flowRoom (h : Unfolding v y L n τ d M c) (hy : Continuous y) :
    ∃ ρ, FlowRoom v y τ c ρ := by
  obtain ⟨ρ, hr⟩ := h.exists_room hy
  have hsucc (j : ℕ) : τ (j + n + 1) = τ (j + 1) + L := by
    rw [show j + n + 1 = j + 1 + n by omega, h.time_period]
  have p1 : Function.Periodic
      (fun j => ∀ x, dist x (y (τ j)) < 2 * ρ → ∀ k, 0 < bary v k x) n := fun j => by
    simp only [h.time_period, h.periodic _]
  have p2 : Function.Periodic (fun j => ∀ s ∈ Icc (τ j) (τ (j + 1)), ∀ x, dist x (y s) ≤ ρ →
      ∀ k, k ∉ contactFaces v (c j) → 0 < bary v k x) n := fun j => by
    simp only [h.time_period, h.center_period, hsucc]
    refine propext ⟨fun g s hs x hx => ?_, fun g s hs x hx => ?_⟩
    · exact g (s + L) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x (by rwa [h.periodic])
    · refine g (s - L) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x ?_
      rwa [h.periodic.sub_eq]
  refine ⟨ρ, hr.radius, fun j => ?_, fun j => ?_⟩
  · have h1 := p1.map_mod_nat j
    exact h1.mp (hr.start (j % n) (Nat.mod_lt _ h.count).le)
  · have h1 := p2.map_mod_nat j
    exact h1.mp (hr.away (j % n) (Nat.mod_lt _ h.count).le)

namespace FlowRoom

variable {ρ : ℝ}

/-- The displaced start of a piece, moved along the piece, is the image of the displaced line. -/
theorem line_eq (h : Unfolding v y L n τ d M c) (w : Point) (j : ℕ) (s : ℝ) :
    y (τ j) + shiftAt M w j + (s - τ j) • d j = (holonomy M j)⁻¹ (y 0 + w + s • d 0) := by
  have h1 : holonomy M j (y (τ j) + shiftAt M w j + (s - τ j) • d j) = y 0 + w + s • d 0 := by
    rw [motion_add, motion_add, h.holonomy_start, map_smul, h.holonomy_dir, shiftAt,
      LinearIsometryEquiv.apply_symm_apply]
    module
  rw [← h1]
  change _ = ((holonomy M j)⁻¹ * holonomy M j) _
  rw [inv_mul_cancel]
  rfl

private theorem fold_interior (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (j : ℕ) {x : Point} (hx : ∀ k, 0 < bary v k x) : fold v (c j) x = x :=
  fold_of_inside hv (h.chart j) (h.center j) fun k => (hx k).le

private theorem piece_start (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ) {w : Point} (hw : ‖w‖ < ρ) (j : ℕ) {u : ℝ} (hu : |u| < ρ) :
    (∀ k, 0 < bary v k (y (τ j) + shiftAt M w j + u • d j)) ∧
      pieceAt v y τ d M c w j (τ j + u) = y (τ j) + shiftAt M w j + u • d j := by
  have h1 : ∀ k, 0 < bary v k (y (τ j) + shiftAt M w j + u • d j) := by
    refine hr.start j _ ?_
    rw [dist_eq_norm, show y (τ j) + shiftAt M w j + u • d j - y (τ j) =
      shiftAt M w j + u • d j by abel]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_shiftAt, norm_smul, h.norm, mul_one, Real.norm_eq_abs]
    linarith
  refine ⟨h1, ?_⟩
  rw [pieceAt, add_sub_cancel_left]
  exact fold_interior h hv j h1

private theorem piece_next (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ) {w : Point} (hw : ‖w‖ < ρ) (j : ℕ) {u : ℝ} (hu : |u| < ρ) :
    pieceAt v y τ d M c w j (τ (j + 1) + u) =
      y (τ (j + 1)) + shiftAt M w (j + 1) + u • d (j + 1) := by
  have h1 := (piece_start h hv hr hw (j + 1) hu).1
  obtain ⟨I, U, e, hc⟩ := h.chart j
  have h2 : y (τ j) + shiftAt M w j + (τ (j + 1) + u - τ j) • d j =
      M j (y (τ (j + 1)) + shiftAt M w (j + 1) + u • d (j + 1)) := by
    rw [motion_add, motion_add, h.join, map_smul, h.turn, shiftAt_turn]
    module
  rw [pieceAt, h2, fold_motion hv hc (h.center j) (h.motion j)]
  exact fold_interior h hv j h1

/-- The times of the starts exceed every bound. -/
theorem exists_piece (h : Unfolding v y L n τ d M c) {s : ℝ} (hs : 0 ≤ s) :
    ∃ j, τ j ≤ s ∧ s < τ (j + 1) := by
  have hL := h.pos
  have h1 (k : ℕ) : τ (k * n) = k * L := by
    induction k with
    | zero => simp [h.zero]
    | succ k ih =>
      rw [Nat.succ_mul, h.time_period, ih]
      push_cast
      ring
  have hex : ∃ j, s < τ j := by
    obtain ⟨k, hk⟩ := exists_nat_gt (s / L)
    exact ⟨k * n, by rw [h1]; exact (div_lt_iff₀ hL).mp hk⟩
  classical
  have h2 := Nat.find_spec hex
  have h3 : Nat.find hex ≠ 0 := fun h0 => by
    rw [h0, h.zero] at h2
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h3
  refine ⟨j, not_lt.mp (Nat.find_min hex (by omega)), ?_⟩
  rwa [hj] at h2

private theorem index_eq (h : Unfolding v y L n τ d M c) {j : ℕ} {s : ℝ}
    (hs : s ∈ Ico (τ j) (τ (j + 1))) : pieceIndex τ s = j := by
  have hm : StrictMono τ := strictMono_nat_of_lt_succ h.mono
  refine le_antisymm (Nat.sInf_le hs.2) ?_
  by_contra! hlt
  have h1 : s < τ (pieceIndex τ s + 1) := Nat.sInf_mem (s := {j | s < τ (j + 1)}) ⟨j, hs.2⟩
  exact not_lt.mpr hs.1 (h1.trans_le (hm.monotone hlt))

/-- On each closed piece the displaced path is the displaced piece. -/
theorem flow_on (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ) {w : Point} (hw : ‖w‖ < ρ) (j : ℕ) {s : ℝ}
    (hs : s ∈ Icc (τ j) (τ (j + 1))) :
    moved v y τ d M c w s = fold v (c j) ((holonomy M j)⁻¹ (y 0 + w + s • d 0)) := by
  rw [← line_eq h w j s]
  change _ = pieceAt v y τ d M c w j s
  rcases hs.2.lt_or_eq with hlt | rfl
  · rw [moved, index_eq h ⟨hs.1, hlt⟩]
  · have h0 : |(0 : ℝ)| < ρ := by
      rw [abs_zero]
      exact hr.radius
    have h1 := piece_next h hv hr hw j h0
    have h2 := (piece_start h hv hr hw (j + 1) h0).2
    rw [add_zero] at h1 h2
    rw [moved, index_eq h (j := j + 1) ⟨le_rfl, h.mono _⟩, h1, h2]

/-- Around the start of a piece the displaced path is straight. -/
theorem flow_near_start (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ) (j : ℕ) : ∃ r > 0, ∀ w : Point, ‖w‖ < ρ → ∀ u, |u| < r →
      0 ≤ τ j + u → moved v y τ d M c w (τ j + u) = (holonomy M j)⁻¹ (y 0 + w + (τ j + u) • d 0) ∧
        ∀ k, 0 < bary v k (moved v y τ d M c w (τ j + u)) := by
  have key {w : Point} (hw : ‖w‖ < ρ) {u : ℝ} (hu : |u| < ρ)
      (he : moved v y τ d M c w (τ j + u) = y (τ j) + shiftAt M w j + u • d j) :
      moved v y τ d M c w (τ j + u) = (holonomy M j)⁻¹ (y 0 + w + (τ j + u) • d 0) ∧
        ∀ k, 0 < bary v k (moved v y τ d M c w (τ j + u)) := by
    refine ⟨?_, ?_⟩
    · rw [he, ← line_eq h w j, add_sub_cancel_left]
    · rw [he]
      exact (piece_start h hv hr hw j hu).1
  have right {w : Point} (hw : ‖w‖ < ρ) {u : ℝ} (hu : |u| < ρ) (h0 : 0 ≤ u)
      (h1 : u ≤ τ (j + 1) - τ j) :
      moved v y τ d M c w (τ j + u) = y (τ j) + shiftAt M w j + u • d j := by
    rw [flow_on h hv hr hw j (s := τ j + u)
      ⟨by linarith, by linarith⟩, ← line_eq h w j]
    exact (piece_start h hv hr hw j hu).2
  rcases j with - | j
  · refine ⟨min ρ (τ 1 - τ 0), lt_min hr.radius (sub_pos.mpr (h.mono 0)), fun w hw u hu h0 => ?_⟩
    have h1 := hu.trans_le (min_le_left _ _)
    have h2 := (le_abs_self u).trans_lt (hu.trans_le (min_le_right _ _))
    rw [h.zero, zero_add] at h0
    exact key hw h1 (right hw h1 h0 h2.le)
  · refine ⟨min ρ (min (τ (j + 1 + 1) - τ (j + 1)) (τ (j + 1) - τ j)), lt_min hr.radius
      (lt_min (sub_pos.mpr (h.mono _)) (sub_pos.mpr (h.mono _))), fun w hw u hu h0 => ?_⟩
    have h1 := hu.trans_le (min_le_left _ _)
    have h2 := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h3 := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine key hw h1 ?_
    rcases le_total 0 u with hu0 | hu0
    · exact right hw h1 hu0 ((le_abs_self u).trans h2.le)
    · have h4 := (neg_abs_le u)
      rw [flow_on h hv hr hw j (s := τ (j + 1) + u)
        ⟨by linarith, by linarith⟩, ← line_eq h w j]
      exact piece_next h hv hr hw j h1

/-- Without displacement the path is the given one. -/
theorem flow_zero (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ) {s : ℝ} (hs : 0 ≤ s) : moved v y τ d M c 0 s = y s := by
  obtain ⟨j, h1, h2⟩ := exists_piece h hs
  have h3 : ‖(0 : Point)‖ < ρ := by
    rw [norm_zero]
    exact hr.radius
  rw [flow_on h hv hr h3 j ⟨h1, h2.le⟩, ← line_eq h 0 j, (h.piece j s ⟨h1, h2.le⟩).1, shiftAt,
    map_zero, add_zero]

/-- On each piece the displaced path stays close to the path, in the tetrahedron, and off the
faces that do not contain the chart point. -/
theorem flow_faces (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ) {w : Point} (hw : ‖w‖ < ρ) (j : ℕ) {s : ℝ}
    (hs : s ∈ Icc (τ j) (τ (j + 1))) :
    (∀ k, 0 ≤ bary v k (moved v y τ d M c w s)) ∧
      contactFaces v (moved v y τ d M c w s) ⊆ contactFaces v (c j) := by
  have hd : dist (moved v y τ d M c w s) (y s) ≤ ρ := by
    obtain ⟨I, U, e, hc⟩ := h.chart j
    rw [flow_on h hv hr hw j hs, (h.piece j s hs).1, ← line_eq h w j]
    refine (dist_fold_le hv hc (h.center j) _ _).trans ?_
    rw [dist_add_right, dist_self_add_left, norm_shiftAt]
    exact hw.le
  have h1 := hr.away j s hs _ hd
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · by_cases hk : k ∈ contactFaces v (c j)
    · obtain ⟨I, U, e, hc⟩ := h.chart j
      rw [flow_on h hv hr hw j hs]
      exact (fold_spec hv hc _).2 k hk
    · exact (h1 k hk).le
  · by_contra hcon
    exact (h1 k hcon).ne' (by simpa [contactFaces] using hk)

/-- The displaced path has speed at most one on each piece. -/
theorem dist_flow_le (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ) {w : Point} (hw : ‖w‖ < ρ) (j : ℕ) {s t : ℝ}
    (hs : s ∈ Icc (τ j) (τ (j + 1))) (ht : t ∈ Icc (τ j) (τ (j + 1))) :
    dist (moved v y τ d M c w s) (moved v y τ d M c w t) ≤ |s - t| := by
  obtain ⟨I, U, e, hc⟩ := h.chart j
  rw [flow_on h hv hr hw j hs, flow_on h hv hr hw j ht]
  refine (dist_fold_le hv hc (h.center j) _ _).trans_eq ?_
  rw [((holonomy M j)⁻¹).dist_map, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, h.norm,
    mul_one, Real.norm_eq_abs]

/-- The displaced path has a straight germ at every positive time. -/
theorem foldGerm_flow (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ)
    (hsub : ∀ j x, (∀ k, 0 ≤ bary v k x) → contactFaces v x ⊆ contactFaces v (c j) → HasChart v x)
    {w : Point} (hw : ‖w‖ < ρ) {t : ℝ} (ht : 0 < t) : FoldGerm v (moved v y τ d M c w) t := by
  obtain ⟨j, h1, h2⟩ := exists_piece h ht.le
  have hch : HasChart v (moved v y τ d M c w t) :=
    hsub j _ (flow_faces h hv hr hw j ⟨h1, h2.le⟩).1 (flow_faces h hv hr hw j ⟨h1, h2.le⟩).2
  rcases h1.lt_or_eq with hlt | rfl
  · obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ τ j ≤ t - η ∧ t + η ≤ τ (j + 1) :=
      ⟨min (t - τ j) (τ (j + 1) - t), lt_min (by linarith) (by linarith),
        by linarith [min_le_left (t - τ j) (τ (j + 1) - t)],
        by linarith [min_le_right (t - τ j) (τ (j + 1) - t)]⟩
    have hI : ∀ s ∈ Icc (t - η) (t + η), s ∈ Icc (τ j) (τ (j + 1)) := fun s hs =>
      ⟨hη1.trans hs.1, hs.2.trans hη2⟩
    refine foldGerm_of_law hv hη hch (fun s hs => (flow_faces h hv hr hw j (hI s hs)).1)
      (fun a ha b hb => dist_flow_le h hv hr hw j (hI a ha) (hI b hb)) ?_
    refine (reflectsAt_of_fold hv (h.chart j) (h.center j) hη
      (z := y (τ j) + shiftAt M w j + (t - τ j) • d j) (h.norm j) fun s hs => ?_).2
    rw [flow_on h hv hr hw j (hI s hs), ← line_eq h w j]
    congr 1
    module
  · obtain ⟨r, hr0, hs⟩ := flow_near_start h hv hr j
    have hη : 0 < min (r / 2) (τ j) := lt_min (by linarith) ht
    have h5 := min_le_left (r / 2) (τ j)
    have h6 := min_le_right (r / 2) (τ j)
    have hI (s : ℝ) (h7 : s ∈ Icc (τ j - min (r / 2) (τ j)) (τ j + min (r / 2) (τ j))) :=
      hs w hw (s - τ j) (by rw [abs_lt]; constructor <;> linarith [h7.1, h7.2])
        (by linarith [h7.1])
    simp only [add_sub_cancel] at hI
    refine foldGerm_of_straight hv hη hch (fun s h7 k => ((hI s h7).2 k).le)
      (e := (holonomy M j)⁻¹.linearIsometryEquiv (d 0)) fun s h7 => ?_
    rw [(hI s h7).1, (hI (τ j) ⟨by linarith, by linarith⟩).1, ← map_smul, ← motion_add]
    congr 1
    module

/-- The displaced path is continuous at the positive times, and on the whole half line. -/
theorem continuousOn_flow (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ) {w : Point} (hw : ‖w‖ < ρ) :
    ContinuousOn (moved v y τ d M c w) (Ici 0) := by
  intro t ht
  obtain ⟨j, h1, h2⟩ := exists_piece h (mem_Ici.mp ht)
  have near {i : ℕ} {s : Set ℝ} (hs : s ⊆ Icc (τ i) (τ (i + 1)))
      (hti : t ∈ Icc (τ i) (τ (i + 1))) : ContinuousWithinAt (moved v y τ d M c w) s t := by
    refine Metric.continuousWithinAt_iff.mpr fun ε hε => ⟨ε, hε, fun s' hs' hd => ?_⟩
    refine (dist_flow_le h hv hr hw i (hs hs') hti).trans_lt ?_
    rwa [← Real.dist_eq]
  rcases h1.lt_or_eq with hlt | rfl
  · refine (near (i := j) subset_rfl ⟨h1, h2.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hlt h2)
  · rcases j with - | j
    · refine (near (i := 0) subset_rfl ⟨le_rfl, h2.le⟩).mono_of_mem_nhdsWithin ?_
      rw [h.zero] at h2 ⊢
      exact Icc_mem_nhdsGE h2
    · have h3 := near (i := j) subset_rfl ⟨(h.mono j).le, le_rfl⟩
      have h4 := near (i := j + 1) subset_rfl ⟨le_rfl, h2.le⟩
      refine (h3.union h4).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ?_)
      rw [Icc_union_Icc_eq_Icc (h.mono j).le h2.le]
      exact Icc_mem_nhds (h.mono j) h2

/-- **The displaced path at an interior position.** Around an interior position of the ray all
displaced paths are images of the displaced lines under one isometry. -/
theorem exists_flow_motion (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ) {t : ℝ} (ht : 0 < t) (hin : ∀ k, 0 < bary v k (y t)) :
    ∃ G : Point ≃ᵃⁱ[ℝ] Point, ∃ r > 0, r ≤ ρ ∧ r < t ∧ ∀ w : Point, ‖w‖ < r →
      ∀ s ∈ Ioo (t - r) (t + r), moved v y τ d M c w s = G (y 0 + w + s • d 0) := by
  obtain ⟨j, h1, h2⟩ := exists_piece h ht.le
  rcases h1.lt_or_eq with hlt | rfl
  · obtain ⟨I, U, e, hc⟩ := h.chart j
    have h0 : ‖(0 : Point)‖ < ρ := by
      rw [norm_zero]
      exact hr.radius
    obtain ⟨⟨N, hN, hNe⟩, -⟩ := fold_spec hv hc ((holonomy M j)⁻¹ (y 0 + 0 + t • d 0))
    rw [← flow_on h hv hr h0 j ⟨h1, h2.le⟩, flow_zero h hv hr ht.le] at hNe
    set G := N * (holonomy M j)⁻¹ with hG
    have hGt : G (y 0 + 0 + t • d 0) = y t := hNe
    have hopen : ∀ᶠ x in 𝓝 (y t), ∀ k, 0 < bary v k x := by
      refine Filter.eventually_all.mpr fun k => ?_
      have hb : Continuous (bary v k) := by
        unfold bary
        fun_prop
      exact hb.continuousAt.eventually (lt_mem_nhds (hin k))
    obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.mp hopen
    obtain ⟨q, hq0, q1, q2, q3, q4⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ ρ / 2 ∧ q ≤ (t - τ j) / 2 ∧
        q ≤ (τ (j + 1) - t) / 2 ∧ q ≤ r / 2 := by
      refine ⟨min (min (ρ / 2) ((t - τ j) / 2)) (min ((τ (j + 1) - t) / 2) (r / 2)),
        lt_min (lt_min ?_ ?_) (lt_min ?_ ?_), ?_, ?_, ?_, ?_⟩
      · linarith [hr.radius]
      · linarith
      · linarith
      · linarith
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have hτ : 0 ≤ τ j := by
      rw [← h.zero]
      exact (strictMono_nat_of_lt_succ h.mono).monotone (Nat.zero_le j)
    refine ⟨G, q, hq0, by linarith [hr.radius], by linarith, fun w hw s hs => ?_⟩
    rw [flow_on h hv hr (w := w) (hw.trans_le (by linarith [hr.radius])) j (s := s)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    refine fold_eq hv hc (h.center j) hN fun k _ => (hball (y := G (y 0 + w + s • d 0)) ?_ k).le
    rw [← hGt, G.dist_map, dist_eq_norm,
      show y 0 + w + s • d 0 - (y 0 + 0 + t • d 0) = w + (s - t) • d 0 by module]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, h.norm, mul_one, Real.norm_eq_abs]
    have h3 : |s - t| < q := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    linarith
  · obtain ⟨r, hr0, hs⟩ := flow_near_start h hv hr j
    have hρ := hr.radius
    refine ⟨(holonomy M j)⁻¹, min (min r ρ) (τ j / 2), by positivity,
      (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans_lt (by linarith), fun w hw s h7 => ?_⟩
    have h3 := (min_le_left (min r ρ) (τ j / 2)).trans (min_le_left _ _)
    have h4 := (min_le_left (min r ρ) (τ j / 2)).trans (min_le_right _ _)
    have h5 := min_le_right (min r ρ) (τ j / 2)
    have h6 := (hs w (hw.trans_le h4) (s - τ j)
      (abs_lt.mpr ⟨by linarith [h7.1], by linarith [h7.2]⟩) (by linarith [h7.1])).1
    rwa [add_sub_cancel] at h6

end FlowRoom

end HearingTetrahedra.Wave.OrbitCover
