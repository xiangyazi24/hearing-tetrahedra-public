import HearingTetrahedra.Wave.RowEvaluation.RayTail
import HearingTetrahedra.Wave.RowEvaluation.RetracedPath

/-!
# Local models along a retraced perpendicular

Near the active foot the tetrahedron is a wedge, near the mirror foot it is a quadrant, and
around the points between the feet there are balls inside the tetrahedron. The frame at the base
point is adapted to the ray and to the mirror edge.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.ActiveRow HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The set where two barycentric coordinates are positive contains a ball about each point. -/
theorem exists_ball_bary (v : Fin 4 → Point) {k l : Face} {A : Point} (hk : 0 < bary v k A)
    (hl : 0 < bary v l A) : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ Metric.ball A m,
      0 < bary v k z ∧ 0 < bary v l z := by
  have h1 : IsOpen {z : Point | 0 < bary v k z ∧ 0 < bary v l z} :=
    (isOpen_lt continuous_const (continuous_bary k)).inter
      (isOpen_lt continuous_const (continuous_bary l))
  exact Metric.isOpen_iff.mp h1 A ⟨hk, hl⟩

/-- Balls of one radius about the points of a compact arc in an open set lie in the set. -/
theorem exists_ball_subset {U : Set Point} (hU : IsOpen U) {γ : ℝ → Point} (hγ : Continuous γ)
    {a b : ℝ} (h : ∀ T ∈ Icc a b, γ T ∈ U) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ T ∈ Icc a b, Metric.ball (γ T) ν ⊆ U := by
  obtain ⟨ν, hν, h2⟩ := (isCompact_Icc.image hγ).exists_thickening_subset_open hU
    (image_subset_iff.mpr h)
  exact ⟨ν, hν, fun T hT => (Metric.ball_subset_thickening (mem_image_of_mem _ hT) ν).trans h2⟩

/-- A frame that is adapted to a ray at the azimuth `φ` and to an axis with skew `σ`. -/
theorem exists_rayFrame (e : Point ≃ᵃⁱ[ℝ] Point) (φ : ℝ) {σ c : ℝ} (hc : c ^ 2 + σ ^ 2 = 1)
    (x : ℝ) : ∃ o : OrthonormalBasis (Fin 3) ℝ Point, RayFrame e φ σ c x o (edgeRay e φ x) ∧
      e.linearIsometryEquiv (o 0) = -azimuthVector φ := by
  let f : Fin 3 → Point := ![!₂[-Real.cos φ, -Real.sin φ, 0],
    !₂[σ * Real.sin φ, -σ * Real.cos φ, c], !₂[c * Real.sin φ, -c * Real.cos φ, -σ]]
  have h0 := Real.sin_sq_add_cos_sq φ
  have hin (a b c a' b' c' : ℝ) :
      ⟪(!₂[a, b, c] : Point), !₂[a', b', c']⟫ = a * a' + b * b' + c * c' := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change a' * a + b' * b + c' * c = _
    ring
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro m n
    fin_cases m <;> fin_cases n
    all_goals refine (hin _ _ _ _ _ _).trans ?_
    · change _ = (1 : ℝ)
      linear_combination h0
    · change _ = (0 : ℝ)
      ring
    · change _ = (0 : ℝ)
      ring
    · change _ = (0 : ℝ)
      ring
    · change _ = (1 : ℝ)
      linear_combination σ ^ 2 * h0 + hc
    · change _ = (0 : ℝ)
      linear_combination σ * c * h0
    · change _ = (0 : ℝ)
      ring
    · change _ = (0 : ℝ)
      linear_combination σ * c * h0
    · change _ = (1 : ℝ)
      linear_combination c ^ 2 * h0 + hc
  have hw : Orthonormal ℝ fun m => e.linearIsometryEquiv.symm (f m) :=
    hf.comp_linearIsometryEquiv e.linearIsometryEquiv.symm
  let b := basisOfOrthonormalOfCardEqFinrank hw (by simp)
  have hb : ⇑b = fun m => e.linearIsometryEquiv.symm (f m) :=
    coe_basisOfOrthonormalOfCardEqFinrank hw (by simp)
  let o := b.toOrthonormalBasis (by rw [hb]; exact hw)
  have ho (m : Fin 3) : e.linearIsometryEquiv (o m) = f m := by
    have h1 : o m = e.linearIsometryEquiv.symm (f m) := by
      rw [← congrFun hb m]
      exact congrFun (b.coe_toOrthonormalBasis _) m
    rw [h1, LinearIsometryEquiv.apply_symm_apply]
  have hray : e (edgeRay e φ x) = x • azimuthVector φ := e.apply_symm_apply _
  have f0' : f 0 = -azimuthVector φ := by
    ext m
    fin_cases m <;> simp [f, azimuthVector]
  have f0 : f 0 = (-1 : ℝ) • azimuthVector φ := f0'.trans (neg_one_smul ℝ _).symm
  refine ⟨o, ⟨?_, ?_, ?_, ?_⟩, (ho 0).trans f0'⟩
  · rw [hray]
    exact azimuthVector_parts φ x
  · rw [ho, f0]
    exact azimuthVector_parts φ (-1)
  · rw [ho]
    simp only [f, radialPart, angularPart, Matrix.cons_val]
    exact ⟨by ring, by linear_combination -σ * h0, trivial⟩
  · rw [ho]
    simp only [f, radialPart, angularPart, Matrix.cons_val]
    exact ⟨by ring, by linear_combination -c * h0, trivial⟩

namespace RetracedFeet

variable {v : Fin 4 → Point} {i j k l : Face} {A B d : Point} {row : Row} {L : ℝ}
  {e e' : Point ≃ᵃⁱ[ℝ] Point} {φ c : ℝ} {ε : Point}
  (F : RetracedFeet v i j k l A B d row L e e' φ c ε)

include F

/-- The perpendicular in the active wedge. -/
theorem edgeRay_eq (T : ℝ) : edgeRay e φ T = A + T • d := by
  apply e.injective
  have h1 : e (edgeRay e φ T) = T • azimuthVector φ := e.apply_symm_apply _
  rw [h1, F.active.apply, add_sub_cancel_left, map_smul, F.ray]

/-- Near the active edge the tetrahedron is the wedge. -/
theorem agree_active {x : Point} {R : ℝ} (h : ∀ z ∈ Metric.ball x R,
    0 < bary v k z ∧ 0 < bary v l z) : AgreesNear v (.wedge row.key.angle) e x R := by
  have hP := F.perpendicular
  ext z
  refine and_congr_left fun hz => ?_
  rw [F.active.interior hP.independent hP.cover hP.A_i hP.A_j
    (F.opening ▸ ⟨row.key.anglePos, row.key.angleLt⟩) (h z hz).1 (h z hz).2, F.opening]
  rfl

/-- The points near the mirror edge in the coordinates of the quadrant. -/
theorem mem_passive {z : Point} (h : 0 < bary v i z ∧ 0 < bary v j z) :
    z ∈ (tetrahedronInterior v : Set Point) ↔ e' z ∈ wedgeSet (Real.pi / 2) := by
  have hP := F.perpendicular
  have hpi := Real.pi_pos
  rw [F.passive.interior hP.independent (fun m => by
      rcases hP.cover m with h | h | h | h <;> simp [h]) hP.B_k hP.B_l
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
  (ForbiddenTrace.mem_tetrahedronInterior_iff_bary F.perpendicular.independent _).mpr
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
  have hP := F.perpendicular
  obtain ⟨m, hm, h1⟩ := exists_ball_bary v hP.A_k hP.A_l
  obtain ⟨n, hn, h2⟩ := exists_ball_bary v hP.B_i hP.B_j
  have hL := hP.pos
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

end RetracedFeet

end HearingTetrahedra.Wave.RowEvaluation
