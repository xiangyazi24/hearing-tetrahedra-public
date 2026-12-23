import HearingTetrahedra.Wave.RowEvaluation.EndLink
import HearingTetrahedra.Wave.RowEvaluation.PoleClear
import HearingTetrahedra.Wave.RowEvaluation.PoleFront

/-!
# The end of a band at a wedge

The first gap is a placed wedge whose azimuths are optical, and the later gaps unfold the path
to the ray that leaves the edge. Such a chain satisfies the conditions `EndLink.Fits`.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The geometry of a closed ray through the edge of a placed wedge. The later gaps are treated by
images, and the longitudinal component of the ray along the edge is `slope`. -/
structure WedgeEnd (r : ℕ) where
  /-- The opening of the wedge. -/
  opening : ℝ
  /-- The placement of the wedge. -/
  edge : Point ≃ᵃⁱ[ℝ] Point
  /-- The azimuth of the outgoing ray. -/
  outAzimuth : ℝ
  /-- The azimuth of the incoming ray. -/
  inAzimuth : ℝ
  /-- The sign of the pole. -/
  sign : ℝ
  /-- The longitudinal component of the ray. -/
  slope : ℝ
  /-- The length of the ray from the base point to the edge. -/
  start : ℝ
  /-- The length of the ray from the edge to the first centre. -/
  reach : ℝ
  /-- The models of the later gaps. -/
  model : Fin (r + 1) → WaveModel
  /-- The placements of the later gaps. -/
  place : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point
  /-- The chosen images. -/
  image : (j : Fin (r + 1)) → (model j).images.Element
  /-- The delays of the later gaps. -/
  delay : Fin (r + 1) → ℝ
  /-- The places of the marks after the first gap. -/
  center : Fin (r + 2) → Point
  /-- The base point. -/
  base : Point
  /-- The frame at the base point. -/
  frame : OrthonormalBasis (Fin 3) ℝ Point
  /-- The product of the chosen images. -/
  turn : Point ≃ᵃⁱ[ℝ] Point

namespace WedgeEnd

variable {r : ℕ} (D : WedgeEnd r)

/-- The direction of the ray after the edge, in the coordinates of the wedge. -/
def exitVector : Point :=
  !₂[Real.sqrt (1 - D.slope ^ 2) * Real.cos D.outAzimuth,
    Real.sqrt (1 - D.slope ^ 2) * Real.sin D.outAzimuth, D.slope]

/-- The ray after the edge, with the distance from the edge as parameter. -/
def exitRay (t : ℝ) : Point := D.edge.symm (t • D.exitVector)

/-- The central direction of the front. -/
def central : Dir := ![D.slope, 0, 0]

/-- The conditions on the geometry. The number `L` is the length of the closed ray. -/
structure Fits (L : ℝ) : Prop where
  /-- The opening of the wedge is less than `π`. -/
  opening_mem : D.opening ∈ Ioo 0 Real.pi
  /-- The opening is not the quotient of `π` by an integer. -/
  opening_sin : Real.sin (Real.pi * (Real.pi / D.opening)) ≠ 0
  /-- The outgoing azimuth is interior. -/
  out_mem : D.outAzimuth ∈ Ioo 0 D.opening
  /-- The incoming azimuth is interior. -/
  in_mem : D.inAzimuth ∈ Ioo 0 D.opening
  /-- The sign is a sign. -/
  sign_eq : D.sign = 1 ∨ D.sign = -1
  /-- The azimuths are optical for the sign. -/
  optical : Real.cos (Real.pi / D.opening * (D.outAzimuth - D.sign * D.inAzimuth)) =
    Real.cos (Real.pi * (Real.pi / D.opening))
  /-- The ray is not parallel to the edge. -/
  slope_lt : D.slope ^ 2 < 1
  /-- The base point is not on the edge. -/
  start_pos : 0 < D.start
  /-- The first centre is not on the edge. -/
  reach_pos : 0 < D.reach
  /-- The base point lies on the incoming ray. -/
  base_parts : HasParts D.inAzimuth (D.edge D.base) (D.start * Real.sqrt (1 - D.slope ^ 2)) 0
    (-(D.start * D.slope))
  /-- The later gaps unfold the path to the outgoing ray. -/
  unfolds : UnfoldsTo D.exitRay (r + 1) D.model D.place D.image D.delay D.center
    (AffineIsometryEquiv.refl ℝ Point) D.reach
  /-- The ray returns to the base point. -/
  returns : D.center (Fin.last (r + 1)) = D.base
  /-- The product of the images. -/
  turn_eq : ∀ z, pathMotion (r + 1) D.model D.place D.image z = D.turn z
  /-- The later delays are positive. -/
  delay_pos : ∀ j, 0 < D.delay j
  /-- The delays add to the length. -/
  total : D.reach + D.start + ∑ j, D.delay j = L

/-- The chain of the ray, with the smooth cosine `s`, the numerator `n` and the density `q` on the
hyperplane of the pole. -/
def endLink (s : ℝ → ℝ) (n : Dir → ℂ) (q : ℝ × ℝ → ℂ) : EndLink r where
  first := (WaveModel.wedge D.opening).modes D.edge
  firstDelay := D.reach + D.start
  model := D.model
  place := D.place
  image := D.image
  delay := D.delay
  center := D.center
  base := D.base
  frame := D.frame
  sign := D.sign
  dir := edgeDir D.edge s D.outAzimuth
  shift := twoShift D.edge s D.outAzimuth D.inAzimuth
  numer := n
  plane := q
  turn := D.turn

variable {D} {L T : ℝ} {s : ℝ → ℝ}

/-- The coordinates of the points of the ray after the edge. -/
theorem exitRay_parts (t : ℝ) : HasParts D.outAzimuth (D.edge (D.exitRay t))
    (t * Real.sqrt (1 - D.slope ^ 2)) 0 (t * D.slope) := by
  rw [exitRay, AffineIsometryEquiv.apply_symm_apply]
  have h0 := Real.sin_sq_add_cos_sq D.outAzimuth
  refine ⟨?_, ?_, ?_⟩
  · simp only [radialPart, exitVector, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    linear_combination t * Real.sqrt (1 - D.slope ^ 2) * h0
  · simp only [angularPart, exitVector, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    ring
  · simp only [exitVector, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]

/-- The central direction is the direction of the ray. -/
theorem exitRay_step (hs : SmoothCosineBelow s T) (hT : D.slope ^ 2 < T) (t b : ℝ) :
    D.exitRay (t + b) - b • edgeDir D.edge s D.outAzimuth D.central = D.exitRay t := by
  have h1 : rayOut s D.outAzimuth D.central = D.exitVector := by
    have h2 : s (D.central 0 ^ 2 + D.central 1 ^ 2) = Real.sqrt (1 - D.slope ^ 2) := by
      change s (D.slope ^ 2 + 0 ^ 2) = _
      rw [zero_pow two_ne_zero, add_zero, hs.2 _ (by rwa [abs_of_nonneg (sq_nonneg _)])]
    have h3 : D.central 1 = 0 := rfl
    have h4 : D.central 0 = D.slope := rfl
    rw [rayOut, exitVector, h2, h3, h4]
    simp only [zero_mul, sub_zero, add_zero]
  have h2 (v w : Point) : D.edge.symm (v + w) =
      D.edge.linearIsometryEquiv.symm w + D.edge.symm v := by
    have h3 := D.edge.symm.map_vadd v w
    rw [vadd_eq_add, vadd_eq_add, add_comm w v] at h3
    exact h3
  rw [edgeDir, h1, exitRay, exitRay, add_smul, h2, map_smul, add_sub_cancel_left]

/-- **The later gaps are clear near the pole.** -/
theorem Fits.exists_clear (h : D.Fits L) (hs : SmoothCosineBelow s T) (hT : T < 1)
    (hsT : D.slope ^ 2 < T) : ∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧
      (∀ d ∈ poleBox D.central ρ, ∀ᶠ d' in 𝓝 d, ‖edgeDir D.edge s D.outAzimuth d'‖ = 1) ∧
      ∀ t ∈ Icc 0 ρ, PathClear (poleBox D.central ρ) R D.base (r + 1) D.model D.place D.image
        D.delay D.center (edgeDir D.edge s D.outAzimuth)
          (poleShift D.sign t (twoShift D.edge s D.outAzimuth D.inAzimuth)) := by
  let O : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < T}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have h0 : (D.slope, (0 : ℝ)) ∈ O := by
    change D.slope ^ 2 + 0 ^ 2 < T
    rwa [zero_pow two_ne_zero, add_zero]
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hO _ h0
  have hin (x y : ℝ) (hx : |x - D.slope| < r₀) (hy : |y| < r₀) : x ^ 2 + y ^ 2 < T := by
    refine hball (a := (x, y)) ?_
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt hx hy
  let ρ₀ := r₀ / 6
  have hρ₀ : 0 < ρ₀ := by positivity
  have hlt : ρ₀ < r₀ := by simp only [ρ₀]; linarith
  have hd1 (d : Dir) (hd : d ∈ poleBox D.central ρ₀) : |d 0 - D.slope| < r₀ ∧ |d 1| < r₀ := by
    refine ⟨hd.1.trans_lt hlt, ?_⟩
    have h2 : |d 1 - 0| ≤ ρ₀ := hd.2.1
    rw [sub_zero] at h2
    exact h2.trans_lt hlt
  have hroot : 0 < Real.sqrt (1 - D.slope ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hν2 : ∀ d d' : Dir, d 0 = d' 0 → d 1 = d' 1 →
      edgeDir D.edge s D.outAzimuth d = edgeDir D.edge s D.outAzimuth d' := by
    intro d d' h2 h3
    rw [edgeDir, edgeDir, rayOut, rayOut, h2, h3]
  obtain ⟨ρ, R, hρ, hR, hle, hclear⟩ := exists_pathClear_pole (a := D.central) (τ := D.sign)
    (z₁ := D.base) (P := D.exitRay) (M := twoShift D.edge s D.outAzimuth D.inAzimuth) hρ₀
    (contDiff_two D.edge hs.1 D.outAzimuth D.inAzimuth).1.continuous hν2
    (exitRay_step hs hsT) (fun t ht u hu d hd hc => by
      obtain ⟨p1, p2, p3⟩ := exitRay_parts (D := D) u
      obtain ⟨q1, q2, q3⟩ := h.base_parts
      obtain ⟨k1, k2⟩ := hd1 d hd
      have k3 : |poleChart D.sign t d 2| < r₀ := by
        have k4 : |poleChart D.sign t d 2| = |d 1 - t * d 2| := by
          change |D.sign * (d 1 - t * d 2)| = _
          rw [abs_mul]
          rcases h.sign_eq with h5 | h5 <;> simp [h5]
        have k5 : |d 1| ≤ ρ₀ := by
          have h2 : |d 1 - 0| ≤ ρ₀ := hd.2.1
          rwa [sub_zero] at h2
        have k6 : |t * d 2| ≤ ρ₀ * 4 := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact mul_le_mul ht.2 hd.2.2 (abs_nonneg _) hρ₀.le
        rw [k4]
        have k7 := abs_sub (d 1) (t * d 2)
        simp only [ρ₀] at k5 k6
        linarith
      obtain ⟨m1, m2⟩ := pole_critical D.edge hs hT h.sign_eq (a₀ := D.slope)
        (mul_pos h.start_pos hroot) (mul_pos hu hroot) h.slope_lt p1 p2 q1 q2
        (by
          rw [p3, q3]
          field_simp
          ring) t (hin _ _ k1 k2) (hin _ _ k1 k3) hc
      exact hν2 _ _ m1 m2) h.reach_pos h.unfolds
  refine ⟨ρ, R, hρ, hR, fun d hd => ?_, fun t ht => ?_⟩
  · obtain ⟨k1, k2⟩ := hd1 d (poleBox_mono _ hle hd)
    have k3 : IsOpen {v : Dir | v 0 ^ 2 + v 1 ^ 2 < T} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [k3.mem_nhds (hin _ _ k1 k2)] with v hv
    rw [edgeDir, LinearIsometryEquiv.norm_map]
    exact norm_rayOut_below hs hT _ hv
  · have h2 := hclear t ⟨ht.1, ht.2.trans hle⟩
    obtain ⟨h3, h4⟩ := RetracedRay.pull_refl (edgeDir D.edge s D.outAzimuth)
      (poleShift D.sign t (twoShift D.edge s D.outAzimuth D.inAzimuth))
    rwa [h3, h4] at h2

/-- **The end of a band at a wedge satisfies the conditions of the chain.** The front has the
numerator `n`, which is the density of the front with a cutoff `bc` times the coordinate across
the hyperplane of the pole, and one half of the optical wave on the hyperplane. The cutoff has
support in an arbitrarily small ball about the central direction. -/
theorem Fits.exists_endLink (h : D.Fits L) (front : WedgeFrontPole) (regular : ModelsRegular)
    (hs : SmoothCosineBelow s T) (hT : T < 1) (hsT : D.slope ^ 2 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (bc : Dir → ℝ) (n : Dir → ℂ), ContDiff ℝ ∞ bc ∧ tsupport bc ⊆ Metric.ball D.central ε ∧
      bc =ᶠ[𝓝 D.central] 1 ∧
      (∀ v, poleCoord D.sign v ≠ 0 → n v =
        twoDensity (Real.pi / D.opening) D.outAzimuth D.inAzimuth bc v *
          (poleCoord D.sign v : ℂ)) ∧
      (D.endLink s n (poleHalf D.sign bc)).Fits L := by
  obtain ⟨ρ, R, hρ, hR, hunit, hclear⟩ := h.exists_clear hs hT hsT
  obtain ⟨p1, p2, p3⟩ := exitRay_parts (D := D) D.reach
  have hstart : D.center 0 = D.exitRay D.reach := h.unfolds.start
  rw [← hstart] at p1 p2 p3
  obtain ⟨q1, q2, q3⟩ := h.base_parts
  have hroot : 0 < Real.sqrt (1 - D.slope ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hsum : 0 < D.reach + D.start := add_pos h.reach_pos h.start_pos
  have hsq : Real.sqrt (1 - D.slope ^ 2) ^ 2 = 1 - D.slope ^ 2 := Real.sq_sqrt (by linarith)
  have hheight : D.edge (D.center 0) 2 - D.edge D.base 2 = (D.reach + D.start) * D.slope := by
    rw [p3, q3]
    ring
  obtain ⟨ρ₁, bc, n, δ, t₁, hδ, ht₁, w1, w2, w3, b1, b2, b3, n1, n2, n3, m1, m2, hf⟩ :=
    exists_hasFront_pole front h.opening_mem h.opening_sin h.out_mem h.in_mem h.sign_eq h.optical
      D.edge hs hT hsT (ℓ := D.reach + D.start) (mul_pos h.start_pos hroot)
      (mul_pos h.reach_pos hroot) p1 p2 q1 q2
      (by
        rw [hheight]
        have h2 : (D.reach * Real.sqrt (1 - D.slope ^ 2) + D.start * Real.sqrt (1 - D.slope ^ 2)) ^
            2 + ((D.reach + D.start) * D.slope) ^ 2 = (D.reach + D.start) ^ 2 := by
          linear_combination (D.reach + D.start) ^ 2 * hsq
        rw [h2, Real.sqrt_sq hsum.le])
      (by rw [hheight, mul_div_cancel_left₀ _ hsum.ne']) (lt_min hε hρ)
  obtain ⟨c1, c2⟩ := contDiff_two D.edge hs.1 D.outAzimuth D.inAzimuth
  refine ⟨bc, n, b1, b2.trans (Metric.ball_subset_ball (min_le_left _ _)), b3, n1,
    { regular := regular (.wedge D.opening) h.opening_mem D.edge
      front := ⟨ρ₁, w1, w2, ⟨t₁, ht₁, w3⟩, δ, hδ, hf⟩
      sign_eq := h.sign_eq
      dir_smooth := c1
      shift_smooth := c2
      dir_two := fun d d' h2 h3 => by
        change edgeDir D.edge s D.outAzimuth d = edgeDir D.edge s D.outAzimuth d'
        rw [edgeDir, edgeDir, rayOut, rayOut, h2, h3]
      numer_smooth := n2
      plane_smooth := m1
      clear := ⟨D.central, ρ, R, hρ, hR, ?_, n3.trans
        (Metric.closedBall_subset_closedBall (min_le_right _ _)), m2.trans
          (Metric.closedBall_subset_closedBall (min_le_right _ _)), hunit, hclear⟩
      returns := h.returns
      turn_eq := h.turn_eq
      first_pos := hsum
      delay_pos := h.delay_pos
      total := h.total }⟩
  change (0 : ℝ) - D.sign * 0 = 0
  rw [mul_zero, sub_zero]

end WedgeEnd

end HearingTetrahedra.Wave.RowEvaluation
