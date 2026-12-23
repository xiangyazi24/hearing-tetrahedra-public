import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustPath

/-!
# Rays with one open base contact in each period

Let a closed ray of length two in a normalized product chart touch the base once in each period,
at a point off the side faces. The quadratic law for the distance to the vertex makes the
incidence normal, and the ray belongs to the signed family. The contacts with the side faces are
arbitrary: contacts with an edge at the vertex and with the vertex itself are included.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open ProductEndpoint
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

/-- A ray is straight while it touches no face. -/
theorem RayLaws.straight {v : Face → Point} {L : ℝ} {y : Path} (h : RayLaws v L y) {a b : ℝ}
    (hab : a < b) (hfree : ∀ t ∈ Ioo a b, ∀ m, 0 < bary v m (y t)) :
    ∃ U : Point, ∀ t ∈ Icc a b, y t = y a + (t - a) • U := by
  have h0 : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  refine ⟨(b - a)⁻¹ • (y b - y a), fun t ht => ext_inner_right ℝ fun e => ?_⟩
  obtain ⟨c, m, h1⟩ := h.affine ∅ e (fun k hk => hk.elim) a b hab fun t ht k _ => hfree t ht k
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left, h1 t ht,
    h1 a ⟨le_rfl, hab.le⟩, h1 b ⟨hab.le, le_rfl⟩]
  field_simp
  ring

namespace ProductChart

variable {v : Face → Point} (G : ProductGeometry v)

/-- The side coordinates of a point. -/
theorem bary_side (l : Fin 3) (x : Point) :
    bary v l.succ x = ⟪x - v 0, altitudeNormals v l⟫ := by
  rw [bary, if_neg (Fin.succ_ne_zero l), zero_add, real_inner_comm]
  rfl

/-- The base coordinate of a point. -/
theorem bary_base (x : Point) : bary v 0 x = 1 - ⟪x - v 0, altitudeBaseNormal v⟫ := by
  rw [bary, if_pos rfl, altitudeBaseNormal, inner_neg_right, real_inner_comm, sub_neg_eq_add]

include G in
/-- The base normal is a unit vector. -/
theorem inner_nn : ⟪altitudeBaseNormal v, altitudeBaseNormal v⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_altitudeBaseNormal G.height, one_pow]

/-- The velocities before and after a base contact of a ray that is centered at the vertex. -/
theorem normal_incidence {n r U V : Point} (hn : ⟪n, n⟫ = 1) (hr : ⟪r, n⟫ = 1)
    (hU : ⟪r, U⟫ = -1) (hUU : ⟪U, U⟫ = 1) (hV : ⟪r, V⟫ = 1) (hVV : ⟪V, V⟫ = 1)
    (hpar : ∀ e, ⟪n, e⟫ = 0 → ⟪U, e⟫ = ⟪V, e⟫) : U = -n ∧ V = n := by
  set κ := ⟪n, U - V⟫ with hκ
  have h1 : U - V = κ • n := by
    have h2 : ⟪n, U - V - κ • n⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, hn, ← hκ, mul_one, sub_self]
    have h3 : ⟪U - V, U - V - κ • n⟫ = 0 := by
      rw [inner_sub_left, hpar _ h2, sub_self]
    have h4 : ⟪U - V - κ • n, U - V - κ • n⟫ = 0 := by
      rw [inner_sub_left, h3, real_inner_smul_left, h2, mul_zero, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h4)
  have h5 : κ = -2 := by
    have h6 := congrArg (fun a : Point => ⟪r, a⟫) h1
    simp only [inner_sub_right, real_inner_smul_right, hU, hV, hr] at h6
    linarith
  have h7 : U = V - (2 : ℝ) • n := by
    rw [h5] at h1
    rw [sub_eq_iff_eq_add.mp h1]
    module
  have h8 : ⟪V, n⟫ = 1 := by
    rw [h7] at hUU
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hn, hVV] at hUU
    rw [real_inner_comm V n] at hUU
    linarith
  have h9 : V = n := by
    have h10 : ⟪V - n, V - n⟫ = 0 := by
      simp only [inner_sub_left, inner_sub_right, hn, hVV, h8]
      rw [real_inner_comm V n, h8]
      ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h10)
  refine ⟨?_, h9⟩
  rw [h7, h9]
  module

/-- The incidence and the speed of a straight motion with a known squared radius. -/
private theorem unit_of_radius {r U : Point} {ε : ℝ} (hε : 0 < ε) {κ : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) ε, ‖r + t • U‖ ^ 2 = ‖r‖ ^ 2 + 2 * κ * t + t ^ 2) :
    ⟪r, U⟫ = κ ∧ ⟪U, U⟫ = 1 := by
  have key (t : ℝ) (ht : t ∈ Icc (0 : ℝ) ε) :
      2 * t * ⟪r, U⟫ + t ^ 2 * ⟪U, U⟫ = 2 * κ * t + t ^ 2 := by
    have h1 := h t ht
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← real_inner_self_eq_norm_sq U] at h1
    linarith
  have h1 := key ε ⟨hε.le, le_rfl⟩
  have h2 := key (ε / 2) ⟨by linarith, by linarith⟩
  have h3 : ε ^ 2 * (⟪U, U⟫ - 1) = 0 := by linear_combination 2 * h1 - 4 * h2
  have h4 : ⟪U, U⟫ = 1 := by
    have := (mul_eq_zero.mp h3).resolve_left (by positivity)
    linarith
  refine ⟨?_, h4⟩
  rw [h4] at h1
  have h5 : ε * (⟪r, U⟫ - κ) = 0 := by linear_combination h1 / 2
  have := (mul_eq_zero.mp h5).resolve_left hε.ne'
  linarith

variable {y : Path}

/-- Off the base, a ray satisfies the affine law along the edge direction opposite to a side
face. -/
theorem affineOff_side (h : RayLaws v 2 y) (hfree : ∀ t ∈ Ioo (0 : ℝ) 2, 0 < bary v 0 (y t))
    (l : Fin 3) {e : Point} (he : ∀ m, m ≠ l → ⟪altitudeNormals v m, e⟫ = 0) :
    AffineOff (fun t => ⟪y t - v 0, e⟫) fun t => ⟪y t - v 0, altitudeNormals v l⟫ := by
  intro s u hs hsu hu hpos
  obtain ⟨c, m, h1⟩ := h.affine {k | k ≠ 0 ∧ k ≠ l.succ} e (fun k hk => by
    obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.mpr hk.1
    exact he m fun h2 => hk.2 (by rw [h2])) s u hsu fun t ht k hk => by
      by_cases h2 : k = 0
      · rw [h2]
        exact hfree t ⟨hs.trans_lt ht.1, ht.2.trans_le hu⟩
      · have h3 : k = l.succ := by
          by_contra h4
          exact hk ⟨h2, h4⟩
        rw [h3, bary_side]
        exact hpos t ht
  refine ⟨c - ⟪v 0, e⟫, m, fun t ht => ?_⟩
  simp only [inner_sub_left, h1 t ht]
  ring

include G in
/-- Normal incidence at the base. -/
theorem base_incidence (h : RayLaws v 2 y) (h0 : bary v 0 (y 0) = 0)
    (hside : ∀ l : Fin 3, 0 < bary v l.succ (y 0))
    (hfree : ∀ t ∈ Ioo (0 : ℝ) 2, 0 < bary v 0 (y t)) :
    (∀ t ∈ Icc (0 : ℝ) 2, ‖y t - v 0‖ ^ 2 = (‖y 0 - v 0‖ ^ 2 - 1) + (1 - t) ^ 2) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ t ∈ Icc (0 : ℝ) ε,
        y t - v 0 = (y 0 - v 0) - t • altitudeBaseNormal v ∧
          y (2 - t) - v 0 = (y 0 - v 0) - t • altitudeBaseNormal v := by
  have h2 : y 2 = y 0 := by
    have h3 := h.periodic 0
    rwa [zero_add] at h3
  have hrad : ∀ t ∈ Icc (0 : ℝ) 2, ‖y t - v 0‖ ^ 2 = ‖y 0 - v 0‖ ^ 2 - 2 * t + t ^ 2 := by
    obtain ⟨c, m, h3⟩ := h.radial {k | k ≠ 0} (v 0) (fun k hk => by
      rw [bary_vertex v G.independent, if_neg hk]) 0 2 two_pos fun t ht k hk => by
        rw [show k = 0 from not_not.mp hk]
        exact hfree t ht
    have h4 := h3 0 ⟨le_rfl, by norm_num⟩
    have h5 := h3 2 ⟨by norm_num, le_rfl⟩
    rw [h2] at h5
    intro t ht
    rw [h3 t ht]
    linear_combination -h4 + t / 2 * (h4 - h5)
  refine ⟨fun t ht => by rw [hrad t ht]; ring, ?_⟩
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l : Fin 3, 0 < bary v l.succ (y t) :=
    eventually_all.mpr fun l => ((continuous_bary l.succ).comp y.continuous).continuousAt.eventually
      (lt_mem_nhds (hside l))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨ε, hε, hεr, hε1⟩ : ∃ ε, 0 < ε ∧ ε < r ∧ ε ≤ 1 :=
    ⟨min (r / 2) 1, lt_min (half_pos hr) one_pos, (min_le_left _ _).trans_lt (half_lt_self hr),
      min_le_right _ _⟩
  have hfr (t : ℝ) (ht : t ∈ Ioo (-ε) ε) (ht0 : t ≠ 0) (m : Face) : 0 < bary v m (y t) := by
    refine Fin.cases ?_ (fun l => ?_) m
    · rcases lt_or_gt_of_ne ht0 with h3 | h3
      · rw [← h.periodic t]
        exact hfree _ ⟨by linarith [ht.1], by linarith⟩
      · exact hfree t ⟨h3, by linarith [ht.2]⟩
    · refine hball ?_ l
      rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], ht.2.trans hεr⟩
  obtain ⟨U, hU⟩ := h.straight hε fun t ht => hfr t ⟨by linarith [ht.1], ht.2⟩ ht.1.ne'
  obtain ⟨V, hV⟩ := h.straight (neg_lt_zero.mpr hε) fun t ht =>
    hfr t ⟨ht.1, by linarith [ht.2]⟩ ht.2.ne
  have hU' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) ε) : y t - v 0 = (y 0 - v 0) + t • U := by
    rw [hU t ht, sub_zero]
    abel
  have hV' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) ε) : y (2 - t) - v 0 = (y 0 - v 0) + t • -V := by
    have h3 := hV (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h4 := hV 0 ⟨by linarith, le_rfl⟩
    have h5 : y (2 - t) = y (-t) := by
      rw [← h.periodic (-t)]
      congr 1
      ring
    rw [h5, h3, h4]
    module
  obtain ⟨u1, u2⟩ := unit_of_radius (r := y 0 - v 0) (U := U) hε (κ := -1) fun t ht => by
    rw [← hU' t ht, hrad t ⟨ht.1, by linarith [ht.2]⟩]
    ring
  obtain ⟨v1, v2⟩ := unit_of_radius (r := y 0 - v 0) (U := -V) hε (κ := -1) fun t ht => by
    rw [← hV' t ht, hrad (2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    ring
  rw [inner_neg_right, neg_inj] at v1
  rw [inner_neg_neg] at v2
  have hn := inner_nn G
  have hr0 : ⟪y 0 - v 0, altitudeBaseNormal v⟫ = 1 := by
    rw [bary_base] at h0
    linarith
  obtain ⟨e1, e2⟩ := normal_incidence hn hr0 u1 u2 v1 v2 fun e he => by
    obtain ⟨c, m, h3⟩ := h.affine {0} e (fun k hk => by
      rw [mem_singleton_iff.mp hk, ← neg_eq_zero, ← inner_neg_left]
      exact he) (-ε) ε (by linarith) fun t ht k hk => by
        obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr hk
        refine hball ?_ l
        rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [ht.1], ht.2.trans hεr⟩
    have g1 := h3 ε ⟨by linarith, le_rfl⟩
    have g2 := h3 0 ⟨by linarith, hε.le⟩
    have g3 := h3 (-ε) ⟨le_rfl, by linarith⟩
    have g4 := hV 0 ⟨by linarith, le_rfl⟩
    rw [hU ε ⟨hε.le, le_rfl⟩, inner_add_left, real_inner_smul_left, g2] at g1
    rw [g4, inner_add_left, real_inner_smul_left, g3] at g2
    have g5 : ε * (⟪U, e⟫ - ⟪V, e⟫) = 0 := by linear_combination g1 - g2
    have := (mul_eq_zero.mp g5).resolve_left hε.ne'
    linarith
  refine ⟨ε, hε, hε1, fun t ht => ⟨?_, ?_⟩⟩
  · rw [hU' t ht, e1]
    module
  · rw [hV' t ht, e2]
    module

/-- The base normal has first coordinate one. -/
theorem inner_n_dualJ : ⟪altitudeBaseNormal v, dualJ G⟫ = 1 := by
  rw [inner_dualJ, inner_nj, inner_nk, div_eq_one_iff_eq (gram_pos G).ne', gram]
  ring

/-- The base normal has second coordinate one. -/
theorem inner_n_dualK : ⟪altitudeBaseNormal v, dualK G⟫ = 1 := by
  rw [inner_dualK, inner_nj, inner_nk, div_eq_one_iff_eq (gram_pos G).ne', gram]
  ring

/-- The axis is orthogonal to the dual planar vectors. -/
theorem inner_axis_dual : ⟪G.axis, dualJ G⟫ = 0 ∧ ⟪G.axis, dualK G⟫ = 0 := by
  constructor
  · rw [inner_dualJ, G.orthogonal_j, G.orthogonal_k]
    ring
  · rw [inner_dualK, G.orthogonal_j, G.orthogonal_k]
    ring

/-- The three side faces of the chart. -/
private theorem index (m : Fin 3) : m = G.i ∨ m = G.j ∨ m = G.k := by
  have h1 := G.hij
  have h2 := G.hik
  have h3 := G.hjk
  omega

/-- A ray with one open base contact in each period is a closed return in the cone. -/
theorem coneReturn (h : RayLaws v 2 y) (h0 : bary v 0 (y 0) = 0)
    (hside : ∀ l : Fin 3, 0 < bary v l.succ (y 0))
    (hfree : ∀ t ∈ Ioo (0 : ℝ) 2, 0 < bary v 0 (y t)) :
    ConeReturn (sqJ G) (sqK G) (pairing G) (G.scale ^ 2) (‖y 0 - v 0‖ ^ 2 - 1)
      (fun t => ⟪y t - v 0, dualJ G⟫) (fun t => ⟪y t - v 0, dualK G⟫)
      fun t => ⟪y t - v 0, G.axis⟫ / G.scale := by
  have hs := G.scale_pos
  have hc (e : Point) : Continuous fun t => ⟪y t - v 0, e⟫ :=
    (y.continuous.sub continuous_const).inner continuous_const
  have hax (x : Point) : ⟪x, altitudeNormals v G.i⟫ = G.scale * ⟪x, G.axis⟫ := by
    rw [G.axial_normal, real_inner_smul_right]
  obtain ⟨hrad, ε, hε, hε1, hinc⟩ := base_incidence G h h0 hside hfree
  have hdj : ⟪altitudeNormals v G.k, dualJ G⟫ = 0 := by
    rw [inner_dualJ, inner_kj, inner_kk]
    ring
  have hdk : ⟪altitudeNormals v G.j, dualK G⟫ = 0 := by
    rw [inner_dualK, inner_jk, inner_jj]
    ring
  have hai (e : Point) (he : ⟪G.axis, e⟫ = 0) : ⟪altitudeNormals v G.i, e⟫ = 0 := by
    rw [G.axial_normal, real_inner_smul_left, he, mul_zero]
  refine
    { cont_p := hc _
      cont_q := hc _
      cont_z := (hc _).div_const _
      nonneg_p := fun t => ?_
      nonneg_q := fun t => ?_
      nonneg_z := fun t => ?_
      radius := fun t ht => ?_
      base := ?_
      start_p := ?_
      start_q := ?_
      start_z := ?_
      affine_p := ?_
      affine_q := ?_
      affine_z := ?_
      incidence := ⟨ε, hε, hε1, fun t ht => ?_⟩ }
  · rw [height_j, ← bary_side]
    exact h.inside _ _
  · rw [height_k, ← bary_side]
    exact h.inside _ _
  · refine div_nonneg (nonneg_of_mul_nonneg_right ?_ hs) hs.le
    rw [← hax, ← bary_side]
    exact h.inside _ _
  · rw [← hrad t ht, norm_sq_eq G]
  · rw [height_j, height_k]
    have h1 : ⟪y 0 - v 0, altitudeBaseNormal v⟫ = 1 := by
      rw [bary_base] at h0
      linarith
    rw [G.base_decomposition, inner_add_right, inner_add_right, real_inner_smul_right] at h1
    field_simp
    linarith
  · rw [height_j, ← bary_side]
    exact hside _
  · rw [height_k, ← bary_side]
    exact hside _
  · refine div_pos ((mul_pos_iff_of_pos_left hs).mp ?_) hs
    rw [← hax, ← bary_side]
    exact hside _
  · simp only [height_j]
    refine affineOff_side h hfree G.j fun m hm => ?_
    rcases index G m with rfl | rfl | rfl
    · exact hai _ (inner_axis_dual G).1
    · exact absurd rfl hm
    · exact hdj
  · simp only [height_k]
    refine affineOff_side h hfree G.k fun m hm => ?_
    rcases index G m with rfl | rfl | rfl
    · exact hai _ (inner_axis_dual G).2
    · exact hdk
    · exact absurd rfl hm
  · intro s u h1 h2 h3 hpos
    obtain ⟨c, m, h4⟩ := affineOff_side h hfree G.i (e := G.axis) (fun m hm => by
      rcases index G m with rfl | rfl | rfl
      · exact absurd rfl hm
      · rw [real_inner_comm, G.orthogonal_j]
      · rw [real_inner_comm, G.orthogonal_k]) s u h1 h2 h3 fun t ht => by
        change 0 < ⟪y t - v 0, altitudeNormals v G.i⟫
        rw [hax]
        have h5 := (div_pos_iff_of_pos_right hs).mp (hpos t ht)
        positivity
    refine ⟨c / G.scale, m / G.scale, fun t ht => ?_⟩
    change ⟪y t - v 0, G.axis⟫ / G.scale = _
    rw [show ⟪y t - v 0, G.axis⟫ = c + m * t from h4 t ht]
    ring
  · obtain ⟨g1, g2⟩ := hinc t ht
    have q1 : ⟪(y 0 - v 0) - t • altitudeBaseNormal v, dualJ G⟫ = ⟪y 0 - v 0, dualJ G⟫ - t := by
      rw [inner_sub_left, real_inner_smul_left, inner_n_dualJ, mul_one]
    have q2 : ⟪(y 0 - v 0) - t • altitudeBaseNormal v, dualK G⟫ = ⟪y 0 - v 0, dualK G⟫ - t := by
      rw [inner_sub_left, real_inner_smul_left, inner_n_dualK, mul_one]
    have q3 : ⟪(y 0 - v 0) - t • altitudeBaseNormal v, G.axis⟫ / G.scale =
        ⟪y 0 - v 0, G.axis⟫ / G.scale - t := by
      rw [inner_sub_left, real_inner_smul_left, inner_na, sub_div, mul_div_cancel_right₀ _ hs.ne']
    rw [← g1] at q1 q2 q3
    refine ⟨q1, q2, q3, ?_⟩
    rw [g1, ← g2] at q1 q2 q3
    exact ⟨q1, q2, q3⟩

/-- Scalar products of a member with a nonnegative parameter. -/
theorem inner_flight (n w F e : Point) (s t : ℝ) : ⟪flight n w F s t, e⟫ =
    ⟪n, e⟫ + s * ⟪w, e⟫ - min t (1 - s) * ⟪n, e⟫ - max 0 (t - (1 - s)) * ⟪F, e⟫ := by
  simp only [flight, inner_sub_left, inner_add_left, real_inner_smul_left]

/-- The times spent on the two flights add up to the elapsed time. -/
private theorem min_add_max (s t : ℝ) : min t (1 - s) + max 0 (t - (1 - s)) = t := by
  rcases le_total t (1 - s) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith), add_zero]
  · rw [min_eq_right h, max_eq_right (by linarith)]
    ring

/-- The classification when the start is on the side of the first planar face. -/
private theorem mem_of_side (h : RayLaws v 2 y) (h0 : bary v 0 (y 0) = 0)
    (hside : ∀ l : Fin 3, 0 < bary v l.succ (y 0))
    (hfree : ∀ t ∈ Ioo (0 : ℝ) 2, 0 < bary v 0 (y t))
    (hβ : 0 ≤ ⟪y 0 - v 0, altitudeNormals v G.j⟫ - (sqJ G - pairing G)) :
    ∃ s ∈ Ico (0 : ℝ) 1, (s = 0 ∨ sqK G = 2 * pairing G) ∧ y = path G s := by
  have R := coneReturn G h h0 hside hfree
  have hF := coneForm G
  have hX := hF.X_pos
  have hs := G.scale_pos
  have h2 : y 2 = y 0 := by
    have h3 := h.periodic 0
    rwa [zero_add] at h3
  have hz0 := R.cap_time hF (by simp only [h2]) (by simp only [h2]) (by simp only [h2])
  obtain ⟨c1, c2⟩ := R.classify hF (by simp only [h2]) (by simp only [h2]) (by simp only [h2])
    (by simp only [height_j]; exact hβ)
  have hbase := R.base
  have hk0 := R.start_q
  have hunit := hF.unit
  simp only [height_j, height_k] at c1 c2 hz0 hbase hk0
  rw [hz0, mul_one] at hbase
  set s := (⟪y 0 - v 0, altitudeNormals v G.j⟫ - (sqJ G - pairing G)) / pairing G with hsdef
  have e1 : ⟪y 0 - v 0, altitudeNormals v G.j⟫ = sqJ G - pairing G + s * pairing G := by
    rw [hsdef]
    field_simp
    ring
  have e2 : ⟪y 0 - v 0, altitudeNormals v G.k⟫ = sqK G - pairing G - s * pairing G := by
    linarith
  have e3 : ⟪y 0 - v 0, G.axis⟫ = G.scale := by
    field_simp at hz0
    linarith
  have hs0 : 0 ≤ s := div_nonneg hβ hX.le
  have hcase : s = 0 ∨ sqK G = 2 * pairing G := by
    refine c1.imp_left fun h4 => ?_
    rw [hsdef, h4, sub_self, zero_div]
  have hs1 : s < 1 := by
    rcases hcase with h4 | h4
    · rw [h4]
      exact one_pos
    · rw [e2, h4] at hk0
      by_contra! h5
      nlinarith
  have r0 : y 0 - v 0 = altitudeBaseNormal v + s • drift G := by
    apply ext_heights G
    · rw [e1, inner_add_left, real_inner_smul_left, inner_nj, inner_drift_j]
    · rw [e2, inner_add_left, real_inner_smul_left, inner_nk, inner_drift_k]
      ring
    · rw [e3, inner_add_left, real_inner_smul_left, inner_na, inner_drift_a]
      ring
  have hmember (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (r : Point)
      (g1 : ⟪r, dualJ G⟫ = ⟪y 0 - v 0, dualJ G⟫ - t) (g2 : ⟪r, G.axis⟫ / G.scale = 1 - t)
      (g3 : ⟪r, altitudeNormals v G.k⟫ =
        |⟪y 0 - v 0, altitudeNormals v G.k⟫ - (sqK G - pairing G) * t|) :
      r = member G s t := by
    have hm := min_add_max s t
    have k1 : ⟪r, altitudeNormals v G.k⟫ = ⟪member G s t, altitudeNormals v G.k⟫ := by
      rw [g3, e2, member, if_pos hs0, inner_flight, inner_sub_left, inner_nk, inner_kk,
        inner_drift_k]
      rcases hcase with h4 | h4
      · rw [h4, sub_zero, min_eq_left ht.2, max_eq_left (by linarith [ht.2]), abs_of_nonneg]
        · ring
        · nlinarith [ht.2, hF.guard_y]
      · rcases le_total t (1 - s) with h5 | h5
        · rw [min_eq_left h5, max_eq_left (by linarith), h4, abs_of_nonneg]
          · ring
          · nlinarith
        · rw [min_eq_right h5, max_eq_right (by linarith), h4, abs_of_nonpos]
          · ring
          · nlinarith
    have k2 : ⟪r, dualJ G⟫ = ⟪member G s t, dualJ G⟫ := by
      have h4 : ⟪altitudeNormals v G.k, dualJ G⟫ = 0 := by
        rw [inner_dualJ, inner_kj, inner_kk]
        ring
      rw [g1, r0, member, if_pos hs0, inner_flight, inner_sub_left, h4, inner_n_dualJ,
        inner_add_left, real_inner_smul_left, inner_n_dualJ]
      linear_combination hm
    apply ext_heights G _ k1
    · rw [div_eq_iff hs.ne'] at g2
      have h4 : ⟪altitudeNormals v G.k, G.axis⟫ = 0 := by rw [real_inner_comm, G.orthogonal_k]
      rw [g2, member, if_pos hs0, inner_flight, inner_sub_left, h4, inner_na, inner_drift_a]
      linear_combination G.scale * hm
    · have h4 := (gram_pos G).ne'
      have h5 : sqK G ≠ 0 := by
        have := hF.guard_y
        exact ne_of_gt (by linarith)
      rw [inner_dualJ, inner_dualJ, k1, div_left_inj' h4] at k2
      exact mul_left_cancel₀ h5 (by linarith)
  refine ⟨s, ⟨hs0, hs1⟩, hcase, ContinuousMap.ext fun t => ?_⟩
  have hhalf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      y t - v 0 = member G s t ∧ y (2 - t) - v 0 = member G s t := by
    obtain ⟨⟨g1, g2, g3⟩, g4, g5, g6⟩ := c2 t ht
    exact ⟨hmember t ht _ g1 g2 g3, hmember t ht _ g4 g5 g6⟩
  rw [path_apply, eq_foldTime h.periodic (fun t ht => sub_left_injective (b := v 0)
    ((hhalf t ht).2.trans (hhalf t ht).1.symm)) t, ← (hhalf _ (foldTime_mem t)).1,
    add_sub_cancel]

/-- A ray of length two that touches the base once in each period, at a point off the side faces,
belongs to the signed family. A positive parameter needs the tie at the second planar normal, a
negative parameter the tie at the first one. -/
theorem mem_of_open_base (h : RayLaws v 2 y) (h0 : bary v 0 (y 0) = 0)
    (hside : ∀ l : Fin 3, 0 < bary v l.succ (y 0))
    (hfree : ∀ t ∈ Ioo (0 : ℝ) 2, 0 < bary v 0 (y t)) :
    ∃ s, (s = 0 ∨ (sqK G = 2 * pairing G ∧ s ∈ Ico (0 : ℝ) 1) ∨
      (sqJ G = 2 * pairing G ∧ s ∈ Ioc (-1 : ℝ) 0)) ∧ y = path G s := by
  have R := coneReturn G h h0 hside hfree
  have hF := coneForm G
  have h2 : y 2 = y 0 := by
    have h3 := h.periodic 0
    rwa [zero_add] at h3
  have hz0 := R.cap_time hF (by simp only [h2]) (by simp only [h2]) (by simp only [h2])
  have hbase := R.base
  have hunit := hF.unit
  simp only [height_j, height_k] at hz0 hbase
  rw [hz0, mul_one] at hbase
  rcases le_total 0 (⟪y 0 - v 0, altitudeNormals v G.j⟫ - (sqJ G - pairing G)) with h3 | h3
  · obtain ⟨s, hs, h4, h5⟩ := mem_of_side G h h0 hside hfree h3
    exact ⟨s, h4.imp_right fun h6 => Or.inl ⟨h6, hs⟩, h5⟩
  · have e1 : sqJ G.swapPlanar = sqK G := rfl
    have e2 : sqK G.swapPlanar = sqJ G := rfl
    have e3 : pairing G.swapPlanar = pairing G := by
      rw [pairing, pairing, real_inner_comm]
      rfl
    obtain ⟨s, hs, h4, h5⟩ := mem_of_side G.swapPlanar h h0 hside hfree (by
      rw [e1, e3]
      change 0 ≤ ⟪y 0 - v 0, altitudeNormals v G.k⟫ - _
      linarith)
    rw [e2, e3] at h4
    rw [path_swap] at h5
    refine ⟨-s, ?_, h5⟩
    rcases h4 with h4 | h4
    · exact Or.inl (by rw [h4, neg_zero])
    · exact Or.inr (Or.inr ⟨h4, by linarith [hs.2], by linarith [hs.1]⟩)

end ProductChart

end HearingTetrahedra.Wave.OrbitCover
