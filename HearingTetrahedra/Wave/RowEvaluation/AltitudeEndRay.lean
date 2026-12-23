import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndFeet
import HearingTetrahedra.Wave.RowEvaluation.RetracedPath
import HearingTetrahedra.Wave.RowEvaluation.EndLinkTrace
import HearingTetrahedra.Wave.RowEvaluation.PoleWedge

/-!
# The chain of the tied end of an altitude band

The ray starts near the active edge, crosses it, runs through free gaps to the edge with the right
angle, is turned around there by a half-turn, and runs back to the base point. Its azimuth at the
active edge is optical, so the front of the first gap has a pole.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.ActiveRow HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.FirstActive
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

namespace TiedFeet

variable {v : Fin 4 → Point} {i j k l : Face} {A B d : Point} {row : Row} {L : ℝ}
  {e e' : Point ≃ᵃⁱ[ℝ] Point} {φ c : ℝ} {ε : Point}
  (F : TiedFeet v i j k l A B d row L e e' φ c ε)

include F

/-- The direction is a unit vector. -/
theorem norm_dir : ‖d‖ = 1 := by
  rw [← e.linearIsometryEquiv.norm_map, F.ray, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    parts_norm_sq φ]
  have h1 := azimuthVector_parts φ 1
  rw [one_smul] at h1
  rw [h1.1, h1.2.1, h1.2.2]
  norm_num

/-- The points between the feet are interior points. -/
theorem inside {T : ℝ} (h0 : 0 < T) (h1 : T < L / 2) (m : Face) : 0 < bary v m (A + T • d) := by
  have hH : 0 < L / 2 := half_pos F.pos
  have h2 : A + T • d = (1 - T / (L / 2)) • A + (T / (L / 2)) • B := by
    rw [F.direction, smul_add, smul_smul, div_mul_cancel₀ _ hH.ne']
    module
  have h3 : 0 < T / (L / 2) := div_pos h0 hH
  have h4 : 0 < 1 - T / (L / 2) := sub_pos.mpr ((div_lt_one hH).mpr h1)
  rw [h2, OrbitCover.bary_combination m A B (by ring)]
  rcases F.cover m with rfl | rfl | rfl | rfl
  · rw [F.A_i, mul_zero, zero_add]
    exact mul_pos h3 F.B_i
  · rw [F.A_j, mul_zero, zero_add]
    exact mul_pos h3 F.B_j
  · rw [F.B_k, mul_zero, add_zero]
    exact mul_pos h4 F.A_k
  · rw [F.B_l, mul_zero, add_zero]
    exact mul_pos h4 F.A_l

/-- The mirror edge is orthogonal to the perpendicular. -/
theorem inner_dir : ⟪ε, d⟫ = 0 := by
  rw [real_inner_comm, ← e.linearIsometryEquiv.inner_map_map, F.ray, inner_azimuthVector, F.skew.1]

/-- The half-turn as a formula. -/
theorem halfTurn_eq (z : Point) :
    halfTurn e' z = B + ((2 * ⟪ε, z - B⟫) • ε - (z - B)) := by
  apply e'.injective
  obtain ⟨h1, h2, h3⟩ := halfTurn_coords e' z
  have h4 : e' (B + ((2 * ⟪ε, z - B⟫) • ε - (z - B))) =
      (2 * ⟪ε, z - B⟫) • e'.linearIsometryEquiv ε - e' z := by
    rw [F.passive.apply (B + _), add_sub_cancel_left, map_sub, map_smul, ← F.passive.apply]
  have h5 : (2 * ⟪ε, z - B⟫) • e'.linearIsometryEquiv ε = (2 * e' z 2) • edgeAxis := by
    rw [← e'.linearIsometryEquiv.inner_map_map, ← F.passive.apply]
    rcases F.edge with h | h
    · rw [h, inner_edgeAxis]
    · rw [h, inner_neg_left, inner_edgeAxis]
      module
  rw [h4, h5]
  ext m
  fin_cases m
  · simp [h1, edgeAxis]
  · simp [h2, edgeAxis]
  · simp only [Fin.reduceFinMk, h3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, edgeAxis,
      PiLp.single_apply, if_true]
    ring

/-- The half-turn turns the line of the perpendicular around. -/
theorem halfTurn_line (T : ℝ) : halfTurn e' (A + T • d) = A + (L - T) • d := by
  have h1 : A + T • d - B = (T - L / 2) • d := by
    rw [F.direction]
    module
  rw [F.halfTurn_eq, h1, real_inner_smul_right, F.inner_dir, F.direction]
  module

/-- The half-turn in the coordinates of the active edge. -/
theorem isHalfTurn : IsHalfTurn e φ row.key.skew c L (halfTurn e') := by
  intro z
  obtain ⟨h1, h2, h3⟩ := F.skew
  have hB : e.linearIsometryEquiv (B - A) = (L / 2) • azimuthVector φ := by
    rw [F.direction, add_sub_cancel_left, map_smul, F.ray]
  obtain ⟨b1, b2, b3⟩ := azimuthVector_parts φ (L / 2)
  have h4 : z - B = (z - A) - (B - A) := by abel
  have hs : ⟪ε, z - B⟫ = -row.key.skew * angularPart φ (e z) + c * e z 2 := by
    have h5 (w : Point) : ⟪ε, w⟫ = -row.key.skew * angularPart φ (e.linearIsometryEquiv w) +
        c * e.linearIsometryEquiv w 2 := by
      rw [← e.linearIsometryEquiv.inner_map_map]
      have h6 (x y : Point) : ⟪x, y⟫ = radialPart φ x * radialPart φ y +
          angularPart φ x * angularPart φ y + x 2 * y 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp only [RCLike.inner_apply, conj_trivial, radialPart, angularPart]
        linear_combination -(x 0 * y 0 + x 1 * y 1) * Real.sin_sq_add_cos_sq φ
      rw [h6, h1, h2, h3]
      ring
    rw [h4, inner_sub_right, h5, h5, hB, b2, b3, ← F.active.apply]
    ring
  have h5 : e (halfTurn e' z) = 0 + ((2 : ℝ) • (L / 2) • azimuthVector φ +
      ((2 * ⟪ε, z - B⟫) • e.linearIsometryEquiv ε + (-1 : ℝ) • e z)) := by
    have h6 : halfTurn e' z - A = (2 : ℝ) • (B - A) +
        ((2 * ⟪ε, z - B⟫) • ε + (-1 : ℝ) • (z - A)) := by
      rw [F.halfTurn_eq]
      module
    rw [F.active.apply (halfTurn e' z), h6, map_add, map_add, map_smul, map_smul, map_smul, hB,
      ← F.active.apply, zero_add]
  obtain ⟨p1, p2, p3⟩ := parts_add_smul φ 0 ((L / 2) • azimuthVector φ)
    (e.linearIsometryEquiv ε) (e z) 2 (2 * ⟪ε, z - B⟫) (-1)
  rw [← h5] at p1 p2 p3
  rw [p1, p2, p3, b1, b2, b3, h1, h2, h3, hs]
  have z1 : radialPart φ (0 : Point) = 0 := by simp [radialPart]
  have z2 : angularPart φ (0 : Point) = 0 := by simp [angularPart]
  have z3 : (0 : Point) 2 = 0 := rfl
  rw [z1, z2, z3]
  exact ⟨by ring, by ring, by ring⟩

/-- The perpendicular in the active wedge. -/
theorem edgeRay_eq (T : ℝ) : edgeRay e φ T = A + T • d := by
  apply e.injective
  have h1 : e (edgeRay e φ T) = T • azimuthVector φ := e.apply_symm_apply _
  rw [h1, F.active.apply, add_sub_cancel_left, map_smul, F.ray]

/-- Near the active edge the tetrahedron is the wedge. -/
theorem agree_active {x : Point} {R : ℝ} (h : ∀ z ∈ Metric.ball x R,
    0 < bary v k z ∧ 0 < bary v l z) : AgreesNear v (.wedge row.key.angle) e x R := by
  ext z
  refine and_congr_left fun hz => ?_
  rw [F.active.interior F.independent F.cover F.A_i F.A_j
    (F.opening ▸ ⟨row.key.anglePos, row.key.angleLt⟩) (h z hz).1 (h z hz).2, F.opening]
  rfl

/-- The points near the mirror edge in the coordinates of the quadrant. -/
theorem mem_passive {z : Point} (h : 0 < bary v i z ∧ 0 < bary v j z) :
    z ∈ (tetrahedronInterior v : Set Point) ↔ e' z ∈ wedgeSet (Real.pi / 2) := by
  have hpi := Real.pi_pos
  rw [F.passive.interior F.independent (fun m => by
      rcases F.cover m with h | h | h | h <;> simp [h]) F.B_k F.B_l
    (F.mirror ▸ ⟨by positivity, by linarith⟩) h.1 h.2, F.mirror]

/-- Near the mirror edge the tetrahedron is the quadrant. -/
theorem agree_passive {x : Point} {R : ℝ} (h : ∀ z ∈ Metric.ball x R,
    0 < bary v i z ∧ 0 < bary v j z) : AgreesNear v (.image 1) e' x R := by
  ext z
  refine and_congr_left fun hz => ?_
  rw [F.mem_passive (h z hz)]
  change _ ↔ e' z ∈ wedgeSet (Real.pi / ((1 + 1 : ℕ) : ℝ))
  norm_num

/-- The points between the feet are interior points. -/
theorem mem_interior {T : ℝ} (h0 : 0 < T) (h1 : T < L / 2) :
    A + T • d ∈ (tetrahedronInterior v : Set Point) :=
  (ForbiddenTrace.mem_tetrahedronInterior_iff_bary F.independent _).mpr
    (F.inside h0 h1)

/-- Balls of one radius about the points of a compact part of the perpendicular lie inside. -/
theorem exists_inner_radius {x : ℝ} (hx : 0 < x) : ∃ ν : ℝ, 0 < ν ∧
    ∀ T ∈ Icc x (L / 2 - x), Metric.ball (A + T • d) ν ⊆ (tetrahedronInterior v : Set Point) := by
  have h1 : ∀ T ∈ Icc x (L / 2 - x), A + T • d ∈ (tetrahedronInterior v : Set Point) :=
    fun T hT => F.mem_interior (hx.trans_le hT.1) (by linarith [hT.2])
  exact exists_ball_subset (tetrahedronInterior v).isOpen (γ := fun T => A + T • d)
    (continuous_const.add (continuous_id.smul continuous_const)) h1

/-- The distance of the base point from the active foot. -/
theorem exists_base_radius : ∃ x : ℝ, 0 < x ∧ 8 * x ≤ L / 2 ∧
    (∀ z ∈ Metric.ball A (8 * x), 0 < bary v k z ∧ 0 < bary v l z) ∧
      ∀ z ∈ Metric.ball B (8 * x), 0 < bary v i z ∧ 0 < bary v j z := by
  obtain ⟨m, hm, h1⟩ := exists_ball_bary v F.A_k F.A_l
  obtain ⟨n, hn, h2⟩ := exists_ball_bary v F.B_i F.B_j
  have hL := F.pos
  have h3 : 8 * (min (L / 2) (min m n) / 8) = min (L / 2) (min m n) := by ring
  refine ⟨min (L / 2) (min m n) / 8, by positivity, ?_, ?_, ?_⟩
  · rw [h3]
    exact min_le_left _ _
  · rw [h3]
    exact fun z hz => h1 z (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_left _ _)) hz)
  · rw [h3]
    exact fun z hz => h2 z (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _)) hz)

/-- The gaps after the active edge. The times `2 x`, `2 x + a`, `L / 2 - a` and `L / 2` are the
ends of the first and of the last free gap before the mirror edge. -/
theorem exists_tail {x : ℝ} (hx : 0 < x) (hxL : 8 * x ≤ L / 2)
    (hB : ∀ z ∈ Metric.ball B (8 * x), 0 < bary v i z ∧ 0 < bary v j z) {y : Path}
    (hper : Function.Periodic y L) (hy : Runs y A d L x) {ν : ℝ} (hν : 0 < ν)
    (hin : ∀ T ∈ Icc x (L / 2 - x), Metric.ball (A + T • d) ν ⊆
      (tetrahedronInterior v : Set Point)) :
    ∃ (μ a : ℝ) (τ : Set ℝ), 0 < μ ∧ μ ≤ x ∧ μ ≤ ν ∧ 0 < a ∧ x + x + a ≤ L / 2 ∧
      x + x ∈ τ ∧ x + x + a ∈ τ ∧ L / 2 - a ∈ τ ∧ L / 2 ∈ τ ∧
        HasTail v (fun T => A + T • d) y (halfTurn e') (A + x • d) L x μ τ
          (AffineIsometryEquiv.refl ℝ Point) x := by
  have hd := F.norm_dir
  let μ := min (ν / 2) x
  have hμ : 0 < μ := lt_min (half_pos hν) hx
  have hμx : μ ≤ x := min_le_right _ _
  have hμν : μ ≤ ν / 2 := min_le_left _ _
  obtain ⟨n, hn⟩ := exists_nat_gt ((L / 2 - 2 * x) / μ)
  let a := (L / 2 - 2 * x) / (n + 2 : ℕ)
  have hn0 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
  have ha : 0 < a := div_pos (by linarith) hn0
  have hna : (n + 2 : ℕ) * a = L / 2 - 2 * x := mul_div_cancel₀ _ hn0.ne'
  have haμ : a ≤ μ := by
    rw [div_le_iff₀ hn0]
    rw [div_lt_iff₀ hμ] at hn
    push_cast
    linarith
  have hsmall {T : ℝ} (hT : T ∈ Icc x (L / 2 - x)) : Metric.ball (A + T • d) (a + μ) ⊆
      (tetrahedronInterior v : Set Point) :=
    (Metric.ball_subset_ball (by linarith)).trans (hin T hT)
  have hle {m : ℕ} (hm : m < n + 2) : 0 ≤ m * a ∧ m * a + a ≤ L / 2 - 2 * x := by
    have h1 : ((m : ℝ) + 1) ≤ (n + 2 : ℕ) := by exact_mod_cast hm
    refine ⟨by positivity, ?_⟩
    rw [← hna]
    nlinarith
  have hend : HasTail v (fun T => A + T • d) y (halfTurn e') (A + x • d) L x μ ∅ (halfTurn e')
      (L / 2 + x + (n + 2 : ℕ) * a) := by
    rw [hna, show L / 2 + x + (L / 2 - 2 * x) = L - x by ring]
    exact hasTail_end (F.halfTurn_line x)
  obtain ⟨τ₁, h1, -, -⟩ := hend.free_many ha (x := fun T => A + (L - T) • d) (n + 2)
    (fun m hm => by
      obtain ⟨h2, h3⟩ := hle hm
      refine ⟨?_, hsmall ⟨by linarith, by linarith⟩, ?_⟩
      · rw [F.halfTurn_line, sub_sub_cancel]
      · have h4 := hper (L / 2 + x + m * a + x - L)
        rw [sub_add_cancel] at h4
        rw [h4, hy _ ⟨by linarith, by linarith⟩, abs_of_nonpos (by linarith)]
        congr 2
        ring)
  have h2 : HasTail v (fun T => A + T • d) y (halfTurn e') (A + x • d) L x μ
      (insert (L / 2 - x + x) τ₁) (AffineIsometryEquiv.refl ℝ Point) (L / 2 - x) := by
    rw [show L / 2 + x = L / 2 - x + 2 * x by ring] at h1
    have hball : ∀ z ∈ Metric.ball (A + (L / 2 - x) • d) (2 * x + μ),
        0 < bary v i z ∧ 0 < bary v j z := by
      intro z hz
      apply hB
      have h3 : dist (A + (L / 2 - x) • d) B = x := by
        rw [F.direction, dist_eq_norm, show A + (L / 2 - x) • d - (A + (L / 2) • d) = -(x • d) by
          module, norm_neg, norm_smul, hd, mul_one, Real.norm_of_nonneg hx.le]
      rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z (A + (L / 2 - x) • d) B]
    refine h1.mirror (by positivity) ?_ ?_ (F.agree_passive hball) ?_
    · rw [F.halfTurn_line]
      congr 2
      ring
    · exact (F.mem_passive (hball _ (Metric.mem_ball_self (by positivity)))).mp
        (F.mem_interior (by linarith) (by linarith))
    · rw [hy _ ⟨by linarith, by linarith⟩, abs_of_nonneg (by linarith), add_sub_cancel_right]
  rw [show L / 2 - x = x + (n + 2 : ℕ) * a by rw [hna]; ring] at h2
  obtain ⟨τ, h3, h4, h5⟩ := h2.free_many ha (x := fun T => A + T • d) (n + 2) (fun m hm => by
    obtain ⟨h2, h3⟩ := hle hm
    refine ⟨rfl, hsmall ⟨by linarith, by linarith⟩, ?_⟩
    rw [hy _ ⟨by linarith, by linarith⟩, abs_of_nonneg (by linarith), add_sub_cancel_right])
  have haL : x + x + a ≤ L / 2 := by
    have h6 := (hle (m := 0) (by omega)).2
    rw [Nat.cast_zero, zero_mul, zero_add] at h6
    linarith
  refine ⟨μ, a, τ, hμ, hμx, by linarith, ha, haL, ?_, ?_, ?_, ?_, h3⟩
  · have h6 := h5 0 (by omega)
    rwa [Nat.cast_zero, zero_mul, add_zero] at h6
  · have h6 := h5 1 (by omega)
    rwa [Nat.cast_one, one_mul, add_right_comm] at h6
  · have h6 := h5 (n + 1) (by omega)
    have h7 : x + ((n + 1 : ℕ) : ℝ) * a + x = L / 2 - a := by
      push_cast at hna ⊢
      linarith
    rwa [h7] at h6
  · refine h4 (Or.inl ?_)
    rw [hna]
    ring

/-- A periodic ray that visits the two feet half a period apart runs along the perpendicular. -/
theorem runs {y : Path} (hy : y ∈ rays v L) {x : ℝ} (h1 : y x = A) (h2 : y (x + L / 2) = B) :
    Runs y A d L x := by
  have hd := F.norm_dir
  have hlip := lipschitz_of_periodicRay hy
  have h3 : y (x - L / 2) = B := by
    have h4 := PeriodicRay.periodic hy (x - L / 2)
    rw [← h4, ← h2]
    congr 1
    ring
  intro t ht
  rcases le_total x t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine line_of_lipschitz hlip hd h1 (b := x + L / 2) ?_ t ⟨h, ht.2⟩
    rw [h2, add_sub_cancel_left, F.direction]
  · have h4 := line_of_lipschitz hlip (a := x - L / 2) (b := x) (p := B) (d := -d)
      (by rwa [norm_neg]) h3 (by
        rw [h1, F.direction]
        module) t ⟨ht.1, h⟩
    rw [h4, abs_of_nonpos (sub_nonpos.mpr h), F.direction]
    module

omit F in
/-- Two periodic paths along the perpendicular with the same time at the foot are equal. -/
theorem runs_unique {y z : Path} (hL : 0 < L) (hy : Function.Periodic y L)
    (hz : Function.Periodic z L) {x : ℝ} (h1 : Runs y A d L x) (h2 : Runs z A d L x) : y = z := by
  ext1 t
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hL t (x - L / 2)
  have h3 := hy.zsmul n t
  have h4 := hz.zsmul n t
  have h5 : t + n • L ∈ Icc (x - L / 2) (x + L / 2) := ⟨hn.1, by linarith [hn.2]⟩
  rw [← h3, ← h4, h1 _ h5, h2 _ h5]

/-- A periodic ray that passes the ends of the first and of the last free gap before the mirror
edge at the right times runs along the perpendicular. -/
theorem runs_of_visits {y : Path} (hy : y ∈ rays v L) {x a : ℝ} (hx : 0 < x) (hx2 : 2 * x < L / 2)
    (ha : 0 < a) (h1 : y (x + x) = A + x • d) (h2 : y (x + x + a) = A + (x + a) • d)
    (h3 : y (L / 2 - a) = A + (L / 2 - x - a) • d) (h4 : y (L / 2) = A + (L / 2 - x) • d) :
    Runs y A d L x := by
  have hd := F.norm_dir
  have hlip := lipschitz_of_periodicRay hy
  have h5 := line_of_lipschitz hlip hd h1 (b := x + x + a) (by rw [h2]; module)
  have h6 := line_of_lipschitz hlip hd h3 (b := L / 2) (by rw [h4]; module)
  have h7 := continue_line hy (σ := -1) (Or.inr rfl) (t₀ := x + x) (p := A + x • d) (d := -d)
    ha hx (fun s hs => by
      rw [h5 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩]
      module) (fun s hs m => by
      have h8 : A + x • d + s • -d = A + (x - s) • d := by module
      rw [h8]
      exact F.inside (by linarith [hs.2]) (by linarith [hs.1]) m) x ⟨hx.le, le_rfl⟩
  have h8 := continue_line hy (σ := 1) (Or.inl rfl) (t₀ := L / 2) (p := A + (L / 2 - x) • d)
    (d := d) ha hx (fun s hs => by
      rw [h6 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      module) (fun s hs m => by
      have h9 : A + (L / 2 - x) • d + s • d = A + (L / 2 - x + s) • d := by module
      rw [h9]
      exact F.inside (by linarith [hs.1]) (by linarith [hs.2]) m) x ⟨hx.le, le_rfl⟩
  apply F.runs hy
  · rw [show x = x + x + -1 * x by ring, h7]
    module
  · rw [show x + L / 2 = L / 2 + 1 * x by ring, h8, F.direction]
    module

end TiedFeet

end HearingTetrahedra.Wave.RowEvaluation
