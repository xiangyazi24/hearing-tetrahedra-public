import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedPath
import HearingTetrahedra.Wave.OrbitCover.OpticalEndFrame

/-!
# The passage of the glide band around the active edge

The lines parallel to the ray of an optical row on the side of the turn, folded into the active
wedge, obey the reflection law. Before and after the passage they are the lines displaced along
the directions of the band. On the line at distance zero the fold is the ray through the edge.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace
open scoped RealInnerProductSpace ComplexConjugate Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {W : Set Point} {i j k l : Face} {L : ℝ}

/-- The transverse directions of an edge are orthonormal, and the two active faces are the walls
of the wedge with azimuths from zero to `π / ν`. -/
structure EdgeWedge.Walls (D : EdgeWedge v W) (i j : Face) : Prop where
  /-- The first direction has norm one. -/
  aa : ⟪D.a, D.a⟫ = 1
  /-- The second direction has norm one. -/
  bb : ⟪D.b, D.b⟫ = 1
  /-- The transverse directions are orthogonal. -/
  ab : ⟪D.a, D.b⟫ = 0
  /-- The first direction is orthogonal to the edge. -/
  ae : ⟪D.a, D.e⟫ = 0
  /-- The second direction is orthogonal to the edge. -/
  be : ⟪D.b, D.e⟫ = 0
  /-- The direction of the edge has norm one. -/
  ee : ⟪D.e, D.e⟫ = 1
  /-- The opening of the wedge. -/
  opening : Real.pi / D.ν ∈ Ioo 0 Real.pi
  /-- The first wall. -/
  normal_i : grad v i = ‖grad v i‖ • D.b
  /-- The second wall. -/
  normal_j : grad v j = ‖grad v j‖ • (Real.sin (Real.pi / D.ν) • D.a -
    Real.cos (Real.pi / D.ν) • D.b)
  /-- The gradient of the first wall is not zero. -/
  pos_i : 0 < ‖grad v i‖
  /-- The gradient of the second wall is not zero. -/
  pos_j : 0 < ‖grad v j‖
  /-- The foot lies on the first wall. -/
  foot_i : bary v i D.foot = 0
  /-- The foot lies on the second wall. -/
  foot_j : bary v j D.foot = 0

namespace EdgeWedge

variable {D : EdgeWedge v W}

/-- The coordinate of the first wall. -/
theorem Walls.bary_i (H : D.Walls i j) (x : Point) :
    bary v i x = ‖grad v i‖ * (D.planar (x - D.foot)).im := by
  have h1 := bary_sub v i x D.foot
  rw [H.foot_i, sub_zero, H.normal_i, real_inner_smul_left, real_inner_comm] at h1
  exact h1

/-- The coordinate of the second wall. -/
theorem Walls.bary_j (H : D.Walls i j) (x : Point) :
    bary v j x = ‖grad v j‖ * ((D.planar (x - D.foot)).re * Real.sin (Real.pi / D.ν) -
      (D.planar (x - D.foot)).im * Real.cos (Real.pi / D.ν)) := by
  have h1 := bary_sub v j x D.foot
  rw [H.foot_j, sub_zero, H.normal_j, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm (x - D.foot), real_inner_comm (x - D.foot)] at h1
  rw [h1]
  simp only [planar]
  ring

/-- The coordinates of a placed point with walls. -/
theorem Walls.place (H : D.Walls i j) (w : ℂ) (r : ℝ) :
    D.planar (D.place w r) = w ∧ ⟪D.place w r, D.e⟫ = r :=
  D.place_coords H.aa H.bb H.ab H.ae H.be H.ee w r

/-- The norm of a placed point. -/
theorem Walls.norm_place (H : D.Walls i j) (w : ℂ) (r : ℝ) :
    ⟪D.place w r, D.place w r⟫ = ‖w‖ ^ 2 + r ^ 2 := by
  obtain ⟨h1, h2⟩ := H.place w r
  rw [D.inner_planar, h1, h2, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  ring

/-- Placing is linear in both coordinates. -/
theorem place_add_smul (w a : ℂ) (r c u : ℝ) :
    D.place (w + u * a) (r + u * c) = D.place w r + u • D.place a c := by
  simp only [place, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  module

end EdgeWedge

variable (D : EdgeWedge v W) (p g : Point) (χ : ℝ)

/-- The transverse position on the line with displacement `s` at time `t`, turned by `χ`. -/
def wedgeLine (s t : ℝ) : ℂ := D.planar (s • g + t • p) * conj (direction χ)

/-- The line with displacement `s`, folded into the wedge. -/
def edgePiece (s t : ℝ) : Point :=
  D.foot + D.place (foldPoint D.ν χ (wedgeLine D p g χ s t)) (s * ⟪g, D.e⟫ + t * ⟪p, D.e⟫)

variable {D p g χ} {q g' : Point} {ψ φ ρ h h' σ : ℝ} {m : ℤ}

/-- Turning back. -/
theorem wedgeLine_mul (s t : ℝ) :
    wedgeLine D p g χ s t * direction χ = D.planar (s • g + t • p) := by
  have h1 : conj (direction χ) * direction χ = 1 := by
    rw [conj_direction, ← direction_add, neg_add_cancel, direction]
    simp
  rw [wedgeLine, mul_assoc, h1, mul_one]

/-- The line in turned coordinates is continuous in the displacement and in the time. -/
theorem continuous_wedgeLine : Continuous fun z : ℝ × ℝ => wedgeLine D p g χ z.1 z.2 := by
  have h1 := D.continuous_planar
  unfold wedgeLine
  fun_prop

/-- Before the passage the piece is the displaced line of the arrival. -/
theorem EdgeWedge.Walls.edgePiece_before (H : D.Walls i j) {s t : ℝ}
    (h1 : (wedgeLine D p g χ s t).arg + χ ∈ Icc 0 (Real.pi / D.ν)) :
    edgePiece D p g χ s t = D.foot + s • g + t • p := by
  rw [edgePiece, foldPoint_of_mem D.ν_pos h1, wedgeLine_mul, add_assoc, add_right_inj]
  obtain ⟨h2, h3⟩ := H.place (D.planar (s • g + t • p)) (s * ⟪g, D.e⟫ + t * ⟪p, D.e⟫)
  refine D.ext_planar h2 (h3.trans ?_)
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]

/-- The distance of the piece from the foot. -/
theorem EdgeWedge.Walls.dist_edgePiece (H : D.Walls i j) (s t : ℝ) :
    dist (edgePiece D p g χ s t) D.foot = ‖s • g + t • p‖ := by
  have h1 : ‖wedgeLine D p g χ s t‖ = ‖D.planar (s • g + t • p)‖ := by
    rw [wedgeLine, norm_mul, Complex.norm_conj, norm_direction, mul_one]
  rw [edgePiece, dist_eq_norm, add_sub_cancel_left, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, H.norm_place, norm_foldPoint, h1, Complex.sq_norm,
    Complex.normSq_apply, D.norm_sq (s • g + t • p), inner_add_left (s • g) _ D.e,
    real_inner_smul_left, real_inner_smul_left, EdgeWedge.planar]
  ring

/-- The piece lies on the inner sides of the active faces. -/
theorem EdgeWedge.Walls.edgePiece_inside (H : D.Walls i j) (s t : ℝ) :
    0 ≤ bary v i (edgePiece D p g χ s t) ∧ 0 ≤ bary v j (edgePiece D p g χ s t) := by
  obtain ⟨h1, -⟩ := H.place (foldPoint D.ν χ (wedgeLine D p g χ s t))
    (s * ⟪g, D.e⟫ + t * ⟪p, D.e⟫)
  have h2 : edgePiece D p g χ s t - D.foot = D.place (foldPoint D.ν χ (wedgeLine D p g χ s t))
      (s * ⟪g, D.e⟫ + t * ⟪p, D.e⟫) := by rw [edgePiece, add_sub_cancel_left]
  rw [H.bary_i, H.bary_j, h2, h1]
  set Λ := foldAngle D.ν ((wedgeLine D p g χ s t).arg + χ) with hΛ
  obtain ⟨h3, h4⟩ : Λ ∈ Icc 0 (Real.pi / D.ν) := foldAngle_mem D.ν_pos _
  have h5 := H.opening
  have e1 : (foldPoint D.ν χ (wedgeLine D p g χ s t)).re =
      ‖wedgeLine D p g χ s t‖ * Real.cos Λ := by
    rw [foldPoint, Complex.re_ofReal_mul, ← hΛ, direction, Complex.exp_ofReal_mul_I_re]
  have e2 : (foldPoint D.ν χ (wedgeLine D p g χ s t)).im =
      ‖wedgeLine D p g χ s t‖ * Real.sin Λ := by
    rw [foldPoint, Complex.im_ofReal_mul, ← hΛ, direction, Complex.exp_ofReal_mul_I_im]
  have s1 : 0 ≤ Real.sin Λ := Real.sin_nonneg_of_nonneg_of_le_pi h3 (by linarith [h5.2])
  have s2 : 0 ≤ Real.sin (Real.pi / D.ν - Λ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [h5.2])
  rw [e1, e2]
  constructor
  · positivity
  · have h6 : ‖wedgeLine D p g χ s t‖ * Real.cos Λ * Real.sin (Real.pi / D.ν) -
        ‖wedgeLine D p g χ s t‖ * Real.sin Λ * Real.cos (Real.pi / D.ν) =
          ‖wedgeLine D p g χ s t‖ * Real.sin (Real.pi / D.ν - Λ) := by
      rw [Real.sin_sub]
      ring
    rw [h6]
    positivity

namespace EndFrame

variable (F : EndFrame D k l L p q g g' ψ φ χ ρ h h' σ m)

include F

/-- The sign of the turn squares to one. -/
theorem sign_sq : σ * σ = 1 := by
  rcases F.sign with h | h <;> rw [h] <;> norm_num

/-- The line in turned coordinates: the distance `s * h` from the edge, and uniform motion. -/
theorem wedgeLine_eq (s t : ℝ) :
    wedgeLine D p g χ s t = ((s * h : ℝ) : ℂ) + ((s * h' + t * (σ * ρ) : ℝ) : ℂ) * Complex.I := by
  have hunit : direction χ * conj (direction χ) = 1 := by
    rw [conj_direction, ← direction_add, add_neg_cancel, direction]
    simp
  have hturn : direction ψ * conj (direction χ) = -(σ * Complex.I) := by
    rw [conj_direction, ← direction_add, F.middle]
    have h1 : ψ + -(ψ + σ * (Real.pi / 2)) = -(σ * (Real.pi / 2)) := by ring
    rw [h1, direction]
    rcases F.sign with h | h <;> rw [h]
    · push_cast
      rw [one_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      ring
    · push_cast
      rw [neg_one_mul, neg_neg, Complex.exp_pi_div_two_mul_I]
      ring
  rw [wedgeLine, D.planar_add, D.planar_smul, D.planar_smul, F.planar_g, F.planar_p]
  push_cast
  linear_combination (s : ℂ) * (h + h' * Complex.I) * hunit - (t : ℂ) * ρ * hturn

/-- The distance of the line from the edge. -/
theorem wedgeLine_re (s t : ℝ) : (wedgeLine D p g χ s t).re = s * h := by
  rw [F.wedgeLine_eq]
  simp

/-- The position along the line. -/
theorem wedgeLine_im (s t : ℝ) : (wedgeLine D p g χ s t).im = s * h' + t * (σ * ρ) := by
  rw [F.wedgeLine_eq]
  simp

/-- The product of sign and speed is not zero. -/
theorem speed_ne : σ * ρ ≠ 0 := by
  have h1 := F.speed
  rcases F.sign with h | h <;> rw [h]
  · linarith
  · linarith

/-- The line stays in the closed right half plane, and the fold is continuous there. -/
theorem slit (s t : ℝ) (hs : 0 ≤ s) :
    wedgeLine D p g χ s t ∈ Complex.slitPlane ∨ wedgeLine D p g χ s t = 0 := by
  rcases hs.eq_or_lt with h0 | h0
  · rcases eq_or_ne t 0 with h1 | h1
    · refine Or.inr (Complex.ext ?_ ?_)
      · rw [F.wedgeLine_re, ← h0, zero_mul, Complex.zero_re]
      · rw [F.wedgeLine_im, ← h0, h1, zero_mul, zero_mul, zero_add, Complex.zero_im]
    · refine Or.inl (Complex.mem_slitPlane_iff.mpr (Or.inr ?_))
      rw [F.wedgeLine_im, ← h0, zero_mul, zero_add]
      exact mul_ne_zero h1 F.speed_ne
  · exact Or.inl (Complex.mem_slitPlane_iff.mpr (Or.inl (by
      rw [F.wedgeLine_re]
      exact mul_pos h0 F.side)))

/-- The piece at the edge is continuous up to the line through the edge. -/
theorem continuousAt_edgePiece (s t : ℝ) (hs : 0 ≤ s) :
    ContinuousAt (fun z : ℝ × ℝ => edgePiece D p g χ z.1 z.2) (s, t) := by
  have h1 : ContinuousAt (fun z : ℝ × ℝ => foldPoint D.ν χ (wedgeLine D p g χ z.1 z.2)) (s, t) :=
    ContinuousAt.comp (g := foldPoint D.ν χ) (f := fun z : ℝ × ℝ => wedgeLine D p g χ z.1 z.2)
      (continuousAt_foldPoint D.ν χ (F.slit s t hs)) continuous_wedgeLine.continuousAt
  have h2 := Complex.continuous_re.continuousAt.comp h1
  have h3 := Complex.continuous_im.continuousAt.comp h1
  have h4 : ContinuousAt (fun z : ℝ × ℝ => z.1 * ⟪g, D.e⟫ + z.2 * ⟪p, D.e⟫) (s, t) := by
    fun_prop
  exact continuousAt_const.add (((h2.smul continuousAt_const).add
    (h3.smul continuousAt_const)).add (h4.smul continuousAt_const))

/-- Scaling of the displacement and the time. -/
private theorem scale_line {s t : ℝ} (ht : 0 < t) (c : ℝ) :
    wedgeLine D p g χ s (t * c) = (t : ℂ) * wedgeLine D p g χ (s / t) c := by
  rw [F.wedgeLine_eq, F.wedgeLine_eq]
  have h1 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp

/-- The turned azimuth at the times `1` and `-1` stays in an open interval for small
displacements. -/
private theorem arg_near (c : ℝ) (hc : c = 1 ∨ c = -1) {α β : ℝ}
    (h0 : c * (σ * (Real.pi / 2)) + χ ∈ Ioo α β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s, |s| < ε → (wedgeLine D p g χ s c).arg + χ ∈ Ioo α β := by
  have hπ := Real.pi_pos
  have hc0 : c ≠ 0 := by rcases hc with h | h <;> rw [h] <;> norm_num
  have h1 : wedgeLine D p g χ 0 c = ((c * (σ * ρ) : ℝ) : ℂ) * Complex.I := by
    rw [F.wedgeLine_eq]
    simp
  have h2 : (wedgeLine D p g χ 0 c).arg = c * (σ * (Real.pi / 2)) := by
    rw [h1]
    have hρ := F.speed
    rcases hc with h | h <;> rcases F.sign with h' | h' <;> rw [h, h']
    · rw [show (1 : ℝ) * (1 * ρ) = ρ by ring, Complex.arg_real_mul _ hρ, Complex.arg_I]
      ring
    · rw [show (1 : ℝ) * (-1 * ρ) = -ρ by ring, Complex.ofReal_neg, neg_mul, ← mul_neg,
        Complex.arg_real_mul _ hρ, Complex.arg_neg_I]
      ring
    · rw [show (-1 : ℝ) * (1 * ρ) = -ρ by ring, Complex.ofReal_neg, neg_mul, ← mul_neg,
        Complex.arg_real_mul _ hρ, Complex.arg_neg_I]
      ring
    · rw [show (-1 : ℝ) * (-1 * ρ) = ρ by ring, Complex.arg_real_mul _ hρ, Complex.arg_I]
      ring
  have h3 : wedgeLine D p g χ 0 c ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
    rw [F.wedgeLine_im, zero_mul, zero_add]
    exact mul_ne_zero hc0 F.speed_ne
  have h4 : ContinuousAt (fun s : ℝ => (wedgeLine D p g χ s c).arg + χ) 0 := by
    have h5 : ContinuousAt (fun s : ℝ => wedgeLine D p g χ s c) 0 :=
      (continuous_wedgeLine.comp (continuous_id.prodMk continuous_const)).continuousAt
    exact (ContinuousAt.comp (g := Complex.arg) (f := fun s : ℝ => wedgeLine D p g χ s c)
      (Complex.continuousAt_arg h3) h5).add
      continuousAt_const
  obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff.mp
    (h4.eventually (isOpen_Ioo.mem_nhds
      (show (wedgeLine D p g χ 0 c).arg + χ ∈ Ioo α β by rwa [h2])))
  exact ⟨ε, hε, fun s hs => h6 (by rwa [Real.dist_eq, sub_zero])⟩

/-- **The azimuths before and after the passage.** On a cone around the time axis the turned
azimuth before the passage is in the wedge, and after the passage it is in a reversed copy. -/
theorem exists_cone : ∃ ε : ℝ, 0 < ε ∧
    (∀ s t, t < 0 → |s| < ε * -t →
      (wedgeLine D p g χ s t).arg + χ ∈ Ioo 0 (Real.pi / D.ν)) ∧
    ∀ s t, 0 < t → |s| < ε * t →
      2 * m * (Real.pi / D.ν) - ((wedgeLine D p g χ s t).arg + χ) ∈ Ioo 0 (Real.pi / D.ν) := by
  obtain ⟨ε₁, h₁, k₁⟩ := F.arg_near (-1) (Or.inr rfl) (α := 0) (β := Real.pi / D.ν) (by
    rw [F.middle]
    have h1 : -1 * (σ * (Real.pi / 2)) + (ψ + σ * (Real.pi / 2)) = ψ := by ring
    rw [h1]
    exact F.mem_ψ)
  obtain ⟨ε₂, h₂, k₂⟩ := F.arg_near 1 (Or.inl rfl) (α := 2 * m * (Real.pi / D.ν) - Real.pi / D.ν)
    (β := 2 * m * (Real.pi / D.ν)) (by
    have h1 := F.optical
    have h2 := F.mem_φ
    rw [F.middle]
    constructor <;> linarith [h2.1, h2.2])
  have hs {s t ε' : ℝ} (ht : 0 < t) (h : |s| < min ε₁ ε₂ * t) (hle : min ε₁ ε₂ ≤ ε') :
      |s / t| < ε' := by
    rw [abs_div, abs_of_pos ht, div_lt_iff₀ ht]
    exact h.trans_le (mul_le_mul_of_nonneg_right hle ht.le)
  refine ⟨min ε₁ ε₂, lt_min h₁ h₂, fun s t ht h => ?_, fun s t ht h => ?_⟩
  · have h1 : 0 < -t := neg_pos.mpr ht
    have h2 := F.scale_line (s := s) h1 (-1)
    rw [mul_neg_one, neg_neg] at h2
    rw [h2, Complex.arg_real_mul _ h1]
    exact k₁ _ (hs h1 h (min_le_left _ _))
  · have h2 := F.scale_line (s := s) ht 1
    rw [mul_one] at h2
    rw [h2, Complex.arg_real_mul _ ht]
    have h3 := k₂ _ (hs ht h (min_le_right _ _))
    constructor <;> linarith [h3.1, h3.2]

/-- The fold carries the arrival to the departure. -/
theorem fold_p : D.planar q = direction (2 * m * (Real.pi / D.ν)) * conj (D.planar p) := by
  rw [F.planar_q, F.planar_p, map_neg, map_mul, Complex.conj_ofReal, conj_direction]
  have h1 : direction (2 * m * (Real.pi / D.ν)) * direction (-ψ) = -direction φ := by
    rw [← direction_add]
    have h2 : 2 * m * (Real.pi / D.ν) + -ψ = φ + σ * Real.pi := by linarith [F.optical]
    rw [h2, direction_add]
    have h3 : direction (σ * Real.pi) = -1 := by
      rw [direction]
      rcases F.sign with h | h <;> rw [h] <;> push_cast
      · rw [one_mul, Complex.exp_pi_mul_I]
      · rw [neg_one_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [h3]
    ring
  linear_combination (ρ : ℂ) * h1

/-- After the passage the piece is the displaced line of the departure. -/
theorem edgePiece_after (H : D.Walls i j) {s t : ℝ}
    (h1 : 2 * m * (Real.pi / D.ν) - ((wedgeLine D p g χ s t).arg + χ) ∈ Icc 0 (Real.pi / D.ν)) :
    edgePiece D p g χ s t = D.foot + s • g' + t • q := by
  rw [edgePiece, foldPoint_of_reversed D.ν_pos h1, wedgeLine_mul, add_assoc, add_right_inj]
  obtain ⟨h2, h3⟩ := H.place (direction (2 * m * (Real.pi / D.ν)) *
    conj (D.planar (s • g + t • p))) (s * ⟪g, D.e⟫ + t * ⟪p, D.e⟫)
  refine D.ext_planar (h2.trans ?_) (h3.trans ?_)
  · simp only [D.planar_add, D.planar_smul, map_add, map_mul, Complex.conj_ofReal, F.fold_g,
      F.fold_p]
    ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, F.edge_g, F.edge_q]

/-- The distance of the piece from the edge is at least that of the line. -/
theorem distSq_edgePiece (H : D.Walls i j) (s t : ℝ) :
    D.distSq (edgePiece D p g χ s t) = (s * h) ^ 2 + (s * h' + t * (σ * ρ)) ^ 2 := by
  obtain ⟨h1, -⟩ := H.place (foldPoint D.ν χ (wedgeLine D p g χ s t))
    (s * ⟪g, D.e⟫ + t * ⟪p, D.e⟫)
  have h2 (x : Point) : D.distSq (D.foot + x) = ‖D.planar x‖ ^ 2 := by
    rw [EdgeWedge.distSq, add_sub_cancel_left, Complex.sq_norm, Complex.normSq_apply,
      EdgeWedge.planar]
    ring
  rw [edgePiece, h2, h1, norm_foldPoint, Complex.sq_norm, Complex.normSq_apply, F.wedgeLine_re,
    F.wedgeLine_im]
  ring

/-- **The piece obeys the reflection law.** -/
theorem reflectsAt_edgePiece (H : D.Walls i j) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ReflectsAt v (edgePiece D p g χ s) t := by
  set V := D.planar p * conj (direction χ) with hV
  have hw : 0 < (wedgeLine D p g χ s t).re := by
    rw [F.wedgeLine_re]
    exact mul_pos hs F.side
  obtain ⟨a, b, δ, hδ, na, nb, ha, hb, hab⟩ := foldPoint_line D.ν_pos χ hw V
  have line (r : ℝ) : wedgeLine D p g χ s r = wedgeLine D p g χ s t + ((r - t : ℝ) : ℂ) * V := by
    rw [wedgeLine, wedgeLine, hV, D.planar_add, D.planar_add, D.planar_smul, D.planar_smul,
      D.planar_smul]
    push_cast
    ring
  have move (r : ℝ) (c : ℂ) (h : foldPoint D.ν χ (wedgeLine D p g χ s t + ((r - t : ℝ) : ℂ) * V) =
      foldPoint D.ν χ (wedgeLine D p g χ s t) + ((r - t : ℝ) : ℂ) * c) :
      edgePiece D p g χ s r = edgePiece D p g χ s t + (r - t) • D.place c ⟪p, D.e⟫ := by
    have h1 : s * ⟪g, D.e⟫ + r * ⟪p, D.e⟫ =
        s * ⟪g, D.e⟫ + t * ⟪p, D.e⟫ + (r - t) * ⟪p, D.e⟫ := by ring
    rw [edgePiece, line, h, h1, EdgeWedge.place_add_smul, ← add_assoc, edgePiece]
  have unit (c : ℂ) (hc : ‖c‖ = ‖V‖) : ‖D.place c ⟪p, D.e⟫‖ = 1 := by
    have h1 : ‖V‖ = ‖D.planar p‖ := by
      rw [hV, norm_mul, Complex.norm_conj, norm_direction, mul_one]
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
    rw [← real_inner_self_eq_norm_sq, H.norm_place, hc, h1, ← F.norm_p,
      real_inner_self_eq_norm_sq, D.norm_sq p, Complex.sq_norm, Complex.normSq_apply,
      EdgeWedge.planar]
    ring
  refine ⟨D.place a ⟪p, D.e⟫, D.place b ⟪p, D.e⟫, δ, hδ,
    fun r hr => move r a (ha (r - t) ⟨by linarith [hr.1], by linarith [hr.2]⟩),
    fun r hr => move r b (hb (r - t) ⟨by linarith [hr.1], by linarith [hr.2]⟩),
    unit a na, unit b nb, fun w hw => ?_⟩
  rcases hab with rfl | ⟨hwall, hre⟩
  · rfl
  set Λ := foldAngle D.ν ((wedgeLine D p g χ s t).arg + χ) with hΛ
  have hd : direction Λ = ⟨Real.cos Λ, Real.sin Λ⟩ := by
    apply Complex.ext
    · exact Complex.exp_ofReal_mul_I_re Λ
    · exact Complex.exp_ofReal_mul_I_im Λ
  have hre' : Real.cos Λ * (a.re - b.re) + Real.sin Λ * (a.im - b.im) = 0 := by
    rw [hd] at hre
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hre
    linarith
  have hsub : ⟪w, D.place a ⟪p, D.e⟫⟫ - ⟪w, D.place b ⟪p, D.e⟫⟫ =
      (a.re - b.re) * ⟪w, D.a⟫ + (a.im - b.im) * ⟪w, D.b⟫ := by
    simp only [EdgeWedge.place, inner_add_right, real_inner_smul_right]
    ring
  rw [← sub_eq_zero, hsub]
  have hpt : D.planar (edgePiece D p g χ s t - D.foot) =
      ‖wedgeLine D p g χ s t‖ * direction Λ := by
    rw [edgePiece, add_sub_cancel_left, (H.place _ _).1, foldPoint]
  rcases hwall with h0 | h0
  · have h1 : ⟪grad v i, w⟫ = 0 := hw i (mem_faces.mpr (by
      rw [H.bary_i, hpt, hd, Complex.im_ofReal_mul, h0, Real.sin_zero, mul_zero, mul_zero]))
    rw [H.normal_i, real_inner_smul_left] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left H.pos_i.ne'
    rw [h0, Real.cos_zero, Real.sin_zero] at hre'
    rw [real_inner_comm w D.b] at h2
    linear_combination ⟪w, D.a⟫ * hre' + (a.im - b.im) * h2
  · have h1 : ⟪grad v j, w⟫ = 0 := hw j (mem_faces.mpr (by
      rw [H.bary_j, hpt, hd, Complex.im_ofReal_mul, Complex.re_ofReal_mul, h0]
      ring))
    rw [H.normal_j, real_inner_smul_left] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left H.pos_j.ne'
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm w D.a,
      real_inner_comm w D.b] at h2
    rw [h0] at hre'
    set S := Real.sin (Real.pi / D.ν)
    set C := Real.cos (Real.pi / D.ν)
    have h3 : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    linear_combination (C * ⟪w, D.a⟫ + S * ⟪w, D.b⟫) * hre' +
      (S * (a.re - b.re) - C * (a.im - b.im)) * h2 -
      ((a.re - b.re) * ⟪w, D.a⟫ + (a.im - b.im) * ⟪w, D.b⟫) * h3

end EndFrame

end HearingTetrahedra.Wave.OrbitCover
