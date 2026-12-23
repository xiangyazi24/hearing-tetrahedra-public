import HearingTetrahedra.Wave.RowEvaluation.PlacedFront
import HearingTetrahedra.Wave.RowEvaluation.RetracedLimit
import HearingTetrahedra.Wave.RowEvaluation.UnfoldedRay

/-!
# The local data of a retraced perpendicular

The data describe a ray that crosses the active edge at a right angle, passes finitely many gaps
treated by images, and returns to its base point after a half-turn. They determine the front of
the edge, the clear path after the edge, and the frame at the base point.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A smooth cutoff with small support that is one near its centre. -/
theorem exists_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) {R : ℝ} (hR : 0 < R) : ∃ c : E → ℝ, ContDiff ℝ ∞ c ∧
      HasCompactSupport c ∧ tsupport c ⊆ Metric.ball x R ∧ ∃ r : ℝ, 0 < r ∧
        ∀ y, dist y x ≤ r → c y = 1 := by
  let β : ContDiffBump x := ⟨R / 4, R / 2, by positivity, by linarith⟩
  refine ⟨β, β.contDiff, β.hasCompactSupport, ?_, R / 4, by positivity, fun y hy =>
    β.one_of_mem_closedBall hy⟩
  rw [β.tsupport_eq]
  exact Metric.closedBall_subset_ball (by change R / 2 < R; linarith)

/-- Window cutoffs exist, and they are one on an interval about the centre. -/
theorem exists_window (L : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ρ : ℝ → ℝ, WindowCutoff ρ L ε ∧
    ∃ r : ℝ, 0 < r ∧ ∀ s, |s - L| ≤ r → ρ s = 1 := by
  obtain ⟨ρ, h1, h2, h3, r, hr, h4⟩ := exists_cutoff L hε
  refine ⟨ρ, ⟨fun n => h1.of_le (by exact_mod_cast le_top), h2, ?_, ?_⟩, r, hr, h4⟩
  · rwa [Real.ball_eq_Ioo] at h3
  · filter_upwards [Metric.closedBall_mem_nhds L hr] with s hs
    exact h4 s hs

/-- The unit vector orthogonal to the edge at the azimuth `φ`. -/
def azimuthVector (φ : ℝ) : Point := !₂[Real.cos φ, Real.sin φ, 0]

/-- The coordinates of the points of a ray through the edge. -/
theorem azimuthVector_parts (φ T : ℝ) : radialPart φ (T • azimuthVector φ) = T ∧
    angularPart φ (T • azimuthVector φ) = 0 ∧ (T • azimuthVector φ) 2 = 0 := by
  simp only [radialPart, angularPart, azimuthVector, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val, mul_zero, and_true]
  exact ⟨by linear_combination T * Real.sin_sq_add_cos_sq φ, by ring⟩

/-- A point on the ray at the azimuth `φ` in the plane orthogonal to the edge. -/
theorem planePart_of_parts {φ r : ℝ} {x : Point} (h1 : radialPart φ x = r)
    (h2 : angularPart φ x = 0) : planePart x = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
  have h0 := Real.sin_sq_add_cos_sq φ
  have h3 : x 0 = r * Real.cos φ := by
    rw [radialPart] at h1
    rw [angularPart] at h2
    linear_combination Real.cos φ * h1 - Real.sin φ * h2 - x 0 * h0
  have h4 : x 1 = r * Real.sin φ := by
    rw [radialPart] at h1
    rw [angularPart] at h2
    linear_combination Real.sin φ * h1 + Real.cos φ * h2 - x 1 * h0
  rw [planePart, h3, h4, Complex.exp_mul_I]
  push_cast
  ring

/-- The ray through the edge of a placed wedge, with the distance from the edge as parameter. -/
def edgeRay (e : Point ≃ᵃⁱ[ℝ] Point) (φ T : ℝ) : Point := e.symm (T • azimuthVector φ)

/-- The central direction is the direction of the ray. -/
theorem edgeRay_step (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} (hs : SmoothCosine s) (φ T a : ℝ) :
    edgeRay e φ (T + a) - a • edgeDir e s φ 0 = edgeRay e φ T := by
  have h1 : rayOut s φ 0 = azimuthVector φ := by
    have h2 : s 0 = 1 := by
      rw [hs.2 0 (by norm_num)]
      simp
    ext i
    fin_cases i <;> simp [rayOut, azimuthVector, h2]
  have h2 := e.symm.map_vadd (T • azimuthVector φ) (a • azimuthVector φ)
  simp only [vadd_eq_add, map_smul] at h2
  have h3 : e.symm.linearIsometryEquiv (azimuthVector φ) =
      e.linearIsometryEquiv.symm (azimuthVector φ) := rfl
  rw [edgeRay, edgeRay, edgeDir, h1, add_smul, add_comm, h2, h3, add_sub_cancel_left]

/-- The data of a retraced perpendicular. The ray starts at the base point at the distance `start`
from the edge, crosses the edge, and reaches the first centre at the distance `reach`. -/
structure RetracedRay (r : ℕ) where
  /-- The placement of the active wedge. -/
  edge : Point ≃ᵃⁱ[ℝ] Point
  /-- The azimuth of the ray. -/
  azimuth : ℝ
  /-- The cosine of the angle between the active edge and the axis of the half-turn. -/
  cosine : ℝ
  /-- The distance of the base point from the edge. -/
  start : ℝ
  /-- The distance of the first centre from the edge. -/
  reach : ℝ
  /-- The frame at the base point. -/
  frame : OrthonormalBasis (Fin 3) ℝ Point
  /-- The base point. -/
  base : Point
  /-- The models of the gaps after the edge. -/
  model : Fin (r + 1) → WaveModel
  /-- The placements of the gaps after the edge. -/
  place : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point
  /-- The images on the ray. -/
  image : (j : Fin (r + 1)) → (model j).images.Element
  /-- The delays of the gaps after the edge. -/
  delay : Fin (r + 1) → ℝ
  /-- The centres of the marks after the edge. -/
  center : Fin (r + 2) → Point

namespace RetracedRay

variable {r : ℕ}

/-- The motion of the closed path. -/
def turn (D : RetracedRay r) : Point ≃ᵃⁱ[ℝ] Point :=
  motionFrom (AffineIsometryEquiv.refl ℝ Point) (r + 1) D.model D.place D.image (Fin.last (r + 1))

/-- The conditions on the data of a retraced perpendicular for the row `row` and the length `L`. -/
structure Fits (D : RetracedRay r) (row : Row) (L : ℝ) : Prop where
  /-- The row has a half-turn closure. -/
  half : row.key.Q = 1
  /-- The azimuth lies in the wedge. -/
  azimuth_mem : D.azimuth ∈ Ioo 0 row.key.angle
  /-- The azimuth is acute. -/
  azimuth_lt : |D.azimuth| < Real.pi / 2
  /-- The frozen angle is no pole. -/
  regular : row.key.den (Real.tan D.azimuth) ≠ 0
  /-- The frozen number of the row. -/
  value : row.fixed.value = row.key.wedge (Real.tan D.azimuth)
  /-- The angle between the edge and the axis. -/
  angle : D.cosine ^ 2 + row.key.skew ^ 2 = 1
  /-- The base point does not lie on the edge. -/
  start_pos : 0 < D.start
  /-- The first centre does not lie on the edge. -/
  reach_pos : 0 < D.reach
  /-- The position of the frame. -/
  frame : RayFrame D.edge D.azimuth row.key.skew D.cosine D.start D.frame D.base
  /-- The closed path is a half-turn. -/
  turn : IsHalfTurn D.edge D.azimuth row.key.skew D.cosine L D.turn
  /-- The path after the edge unfolds to the ray. -/
  unfolds : UnfoldsTo (edgeRay D.edge D.azimuth) (r + 1) D.model D.place D.image D.delay D.center
    (AffineIsometryEquiv.refl ℝ Point) D.reach
  /-- The path returns to the base point. -/
  returns : D.center (Fin.last (r + 1)) = D.base
  /-- The total delay. -/
  total : D.reach + D.start + ∑ j, D.delay j = L
  /-- The product of the signs of the images on the ray. -/
  sign : pathSign D.model D.image = 1

/-- The identity does not change the directions and the phase. -/
theorem pull_refl (ν : Dir → Point) (M : Point × Dir → ℝ) :
    pullDir (AffineIsometryEquiv.refl ℝ Point) ν = ν ∧
      pullShift (AffineIsometryEquiv.refl ℝ Point) ν M = M := by
  constructor
  · funext d
    rfl
  · funext p
    have h1 : (AffineIsometryEquiv.refl ℝ Point) 0 = 0 := rfl
    rw [pullShift, h1, inner_zero_right, add_zero]

variable {D : RetracedRay r} {row : Row} {L : ℝ}

/-- The path after the edge is clear for directions near the ray. -/
theorem Fits.exists_clear (h : D.Fits row L) {s : ℝ → ℝ} (hs : SmoothCosine s) :
    ∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧ PathClear (Metric.closedBall 0 ρ) R D.base (r + 1) D.model D.place
      D.image D.delay D.center (edgeDir D.edge s D.azimuth) (edgeShift D.edge s D.azimuth) := by
  have hray (T : ℝ) : D.edge (edgeRay D.edge D.azimuth T) = T • azimuthVector D.azimuth :=
    D.edge.apply_symm_apply _
  have h1 := exists_pathClear (z₁ := D.base) (by norm_num : (0 : ℝ) < 1 / 4)
    (contDiff_edge D.edge hs D.azimuth).1.continuous (edgeRay_step D.edge hs D.azimuth)
    (M := edgeShift D.edge s D.azimuth) (fun T hT d hd hc => by
      obtain ⟨h2, h3, h4⟩ := azimuthVector_parts D.azimuth T
      rw [← hray T] at h2 h3 h4
      exact edge_critical D.edge hs hT h.start_pos h2 h3 h4 h.frame.base.1 h.frame.base.2.1
        h.frame.base.2.2 hd hc) h.reach_pos h.unfolds
  rwa [(pull_refl _ (edgeShift D.edge s D.azimuth)).1,
    (pull_refl _ (edgeShift D.edge s D.azimuth)).2] at h1

/-- The front of the active edge at the first centre and at the base point. -/
theorem Fits.exists_front (h : D.Fits row L) (front : WedgeFrontKernel) {s : ℝ → ℝ}
    (hs : SmoothCosine s) : ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ, WindowCutoff ρ (D.reach + D.start) ε →
      ∀ b : Dir → ℝ, ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball 0 ε → b =ᶠ[𝓝 0] 1 →
        ∃ δ : ℝ, 0 < δ ∧ HasFront ((WaveModel.wedge row.key.angle).modes D.edge)
          (fun t => (ρ t : ℂ)) (edgeKernel (edgeDir D.edge s D.azimuth)
            (edgeShift D.edge s D.azimuth) (edgeDensity row.key.nu D.azimuth b))
              (D.center 0) D.base δ := by
  have hcenter : D.center 0 = edgeRay D.edge D.azimuth D.reach := h.unfolds.start
  have h1 : D.edge (D.center 0) = D.reach • azimuthVector D.azimuth := by
    rw [hcenter, edgeRay, AffineIsometryEquiv.apply_symm_apply]
  obtain ⟨p1, p2, p3⟩ := azimuthVector_parts D.azimuth D.reach
  rw [← h1] at p1 p2 p3
  obtain ⟨b1, b2, b3⟩ := h.frame.base
  have hb := abs_lt.mp h.azimuth_lt
  have h2 : Real.cos (Real.pi / row.key.angle * (D.azimuth - D.azimuth)) ≠
      Real.cos (Real.pi * (Real.pi / row.key.angle)) := by
    have h3 := den_zero_ne row.key
    rw [Key.den, Real.arctan_zero, mul_zero] at h3
    rw [sub_self, mul_zero]
    exact sub_ne_zero.mp h3
  have h3 : Real.cos (Real.pi / row.key.angle * (D.azimuth + D.azimuth)) ≠
      Real.cos (Real.pi * (Real.pi / row.key.angle)) := by
    have h4 := h.regular
    rw [Key.den, Real.arctan_tan hb.1 hb.2] at h4
    intro h5
    apply h4
    rw [Key.nu, ← h5, sub_eq_zero]
    congr 1
    ring
  have hℓ : D.reach + D.start =
      Real.sqrt ((D.reach + D.start) ^ 2 + (D.edge (D.center 0) 2 - D.edge D.base 2) ^ 2) := by
    rw [p3, b3, sub_self, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (add_pos h.reach_pos h.start_pos).le]
  obtain ⟨ε, hε, hf⟩ := front row.key.angle ⟨row.key.anglePos, row.key.angleLt⟩ D.azimuth
    h.azimuth_mem D.azimuth h.azimuth_mem h2 h3 D.reach D.start h.reach_pos h.start_pos
      (D.edge (D.center 0)) (D.edge D.base) (planePart_of_parts p1 p2) (planePart_of_parts b1 b2)
        (D.reach + D.start) hℓ
  have hzero : (![(D.edge (D.center 0) 2 - D.edge D.base 2) / (D.reach + D.start), 0, 0] : Dir) =
      0 := by
    rw [p3, b3, sub_self, zero_div]
    funext i
    fin_cases i <;> rfl
  rw [hzero] at hf
  refine ⟨min ε (1 / 4), lt_min hε (by norm_num), fun ρ hρ b hb hbs hb1 => ?_⟩
  obtain ⟨δ, hδ, hf⟩ := hf ρ (hρ.mono (min_le_left _ _)) b hb
    (hbs.trans (Metric.ball_subset_ball (min_le_left _ _))) hb1
  refine ⟨δ, hδ, ?_⟩
  have h4 := (hasFront_of_frontKernel hf).place D.edge
  have h5 : (fun (l : ℝ) (z : Point × Point) => frontKernel (Real.pi / row.key.angle) D.azimuth
      D.azimuth b l (D.edge z.1) (D.edge z.2)) = edgeKernel (edgeDir D.edge s D.azimuth)
        (edgeShift D.edge s D.azimuth) (edgeDensity row.key.nu D.azimuth b) := by
    funext l z
    refine frontKernel_edge D.edge hs row.key.nu D.azimuth (fun d hd => ?_) l z
    have h6 := hbs (subset_tsupport b hd)
    rw [mem_ball_zero_iff] at h6
    exact h6.trans_le (min_le_right _ _)
  rwa [h5, AffineIsometryEquiv.symm_apply_apply, AffineIsometryEquiv.symm_apply_apply] at h4

end RetracedRay

end HearingTetrahedra.Wave.RowEvaluation
