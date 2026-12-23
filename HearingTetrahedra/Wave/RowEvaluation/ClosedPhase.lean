import HearingTetrahedra.Wave.RowEvaluation.BaseAperture
import HearingTetrahedra.Wave.RowEvaluation.EdgeWave
import HearingTetrahedra.Wave.RowEvaluation.PathInduction
import HearingTetrahedra.Wave.RowEvaluation.RetracedDensity

/-!
# The phase of the closed path of a retraced perpendicular

The ray leaves the active edge at a right angle, meets the axis of a half-turn at a right angle,
and returns. In the frame at a point of the ray the phase of the closed path is affine in the
position. In the linear chart its transverse frequency is the first coordinate. The length has
one critical closed direction.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The position of the frame `o` at `p₀` with respect to a placed wedge: the first vector points
to the edge, along the ray at the azimuth `φ`, and `p₀` has distance `X` from the edge. The third
vector is orthogonal to the axis of the half-turn, which makes an angle with sine `σ` and cosine
`c` with the edge. -/
structure RayFrame (e : Point ≃ᵃⁱ[ℝ] Point) (φ σ c X : ℝ) (o : OrthonormalBasis (Fin 3) ℝ Point)
    (p₀ : Point) : Prop where
  /-- The base point lies on the ray. -/
  base : radialPart φ (e p₀) = X ∧ angularPart φ (e p₀) = 0 ∧ e p₀ 2 = 0
  /-- The first vector points to the edge. -/
  first : radialPart φ (e.linearIsometryEquiv (o 0)) = -1 ∧
    angularPart φ (e.linearIsometryEquiv (o 0)) = 0 ∧ e.linearIsometryEquiv (o 0) 2 = 0
  /-- The second vector is parallel to the axis of the half-turn. -/
  second : radialPart φ (e.linearIsometryEquiv (o 1)) = 0 ∧
    angularPart φ (e.linearIsometryEquiv (o 1)) = -σ ∧ e.linearIsometryEquiv (o 1) 2 = c
  /-- The third vector is orthogonal to the axis. -/
  third : radialPart φ (e.linearIsometryEquiv (o 2)) = 0 ∧
    angularPart φ (e.linearIsometryEquiv (o 2)) = -c ∧ e.linearIsometryEquiv (o 2) 2 = -σ

/-- The motion `G` is the half-turn about an axis that meets the ray at the distance `L / 2` from
the edge, in the coordinates of a placed wedge. -/
def IsHalfTurn (e : Point ≃ᵃⁱ[ℝ] Point) (φ σ c L : ℝ) (G : Point ≃ᵃⁱ[ℝ] Point) : Prop :=
  ∀ z, radialPart φ (e (G z)) = L - radialPart φ (e z) ∧
    angularPart φ (e (G z)) = 2 * (-σ * angularPart φ (e z) + c * e z 2) * -σ -
      angularPart φ (e z) ∧
        e (G z) 2 = 2 * (-σ * angularPart φ (e z) + c * e z 2) * c - e z 2

/-- The coordinates of a combination of vectors. -/
theorem parts_add_smul (φ : ℝ) (x v₀ v₁ v₂ : Point) (t a b : ℝ) :
    radialPart φ (x + (t • v₀ + (a • v₁ + b • v₂))) = radialPart φ x + (t * radialPart φ v₀ +
      (a * radialPart φ v₁ + b * radialPart φ v₂)) ∧
    angularPart φ (x + (t • v₀ + (a • v₁ + b • v₂))) = angularPart φ x + (t * angularPart φ v₀ +
      (a * angularPart φ v₁ + b * angularPart φ v₂)) ∧
    (x + (t • v₀ + (a • v₁ + b • v₂))) 2 = x 2 + (t * v₀ 2 + (a * v₁ 2 + b * v₂ 2)) := by
  simp only [radialPart, angularPart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by ring, by ring, trivial⟩

variable {e G : Point ≃ᵃⁱ[ℝ] Point} {φ σ c X L : ℝ} {o : OrthonormalBasis (Fin 3) ℝ Point}
  {p₀ : Point}

/-- The coordinates of a point of the frame in the placed wedge. -/
theorem RayFrame.coordinates (h : RayFrame e φ σ c X o p₀) (y : Plane) (t : ℝ) :
    radialPart φ (e (framePoint o p₀ (y, t))) = X - t ∧
      angularPart φ (e (framePoint o p₀ (y, t))) = -σ * y 0 - c * y 1 ∧
        e (framePoint o p₀ (y, t)) 2 = c * y 0 - σ * y 1 := by
  have h1 : e (framePoint o p₀ (y, t)) = e p₀ + (t • e.linearIsometryEquiv (o 0) +
      (y 0 • e.linearIsometryEquiv (o 1) + y 1 • e.linearIsometryEquiv (o 2))) := by
    have h2 := e.map_vadd p₀ (t • o 0 + (y 0 • o 1 + y 1 • o 2))
    simp only [vadd_eq_add, map_add, map_smul] at h2
    rw [framePoint, add_comm, h2, add_comm]
  obtain ⟨h3, h4, h5⟩ := parts_add_smul φ (e p₀) (e.linearIsometryEquiv (o 0))
    (e.linearIsometryEquiv (o 1)) (e.linearIsometryEquiv (o 2)) t (y 0) (y 1)
  rw [h1, h3, h4, h5, h.base.1, h.base.2.1, h.base.2.2, h.first.1, h.first.2.1, h.first.2.2,
    h.second.1, h.second.2.1, h.second.2.2, h.third.1, h.third.2.1, h.third.2.2]
  exact ⟨by ring, by ring, by ring⟩

/-- The length of the closed path in the chart. -/
def closedLength (s : ℝ → ℝ) (σ c X L : ℝ) (x : Plane × ℝ) : ℝ :=
  s (sectionChart σ c x 0 ^ 2 + sectionChart σ c x 1 ^ 2) * (L - X) +
    s (sectionChart σ c x 0 ^ 2 + sectionChart σ c x 2 ^ 2) * X

/-- The difference of the longitudinal components in the chart. -/
def closedSlope (s : ℝ → ℝ) (σ c : ℝ) (x : Plane × ℝ) : ℝ :=
  s (sectionChart σ c x 0 ^ 2 + sectionChart σ c x 1 ^ 2) -
    s (sectionChart σ c x 0 ^ 2 + sectionChart σ c x 2 ^ 2)

/-- The phase of the closed path is affine in the position. -/
theorem closed_phase (h : RayFrame e φ σ c X o p₀) (hG : IsHalfTurn e φ σ c L G) (hσ : 0 < σ)
    (hc : c ^ 2 + σ ^ 2 = 1) (s : ℝ → ℝ) (x : Plane × ℝ) (y : Plane) (t : ℝ) :
    dirPhase (pullDir G (edgeDir e s φ)) (pullShift G (edgeDir e s φ) (edgeShift e s φ))
      (framePoint o p₀ (y, t)) (framePoint o p₀ (y, t)) (sectionChart σ c x) =
        ⟪y, x.1⟫ + t * closedSlope s σ c x + closedLength s σ c X L x := by
  obtain ⟨w, u⟩ := x
  obtain ⟨h1, h2, h3⟩ := h.coordinates y t
  obtain ⟨h4, h5, h6⟩ := hG (framePoint o p₀ (y, t))
  have h0 : ⟪y, w⟫ = y 0 * w 0 + y 1 * w 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [← dirPhase_pull, dirPhase_edge, inner_rayOut, inner_rayIn, h4, h5, h6, h1, h2, h3, h0,
    closedSlope, closedLength]
  generalize s (sectionChart σ c (w, u) 0 ^ 2 + sectionChart σ c (w, u) 1 ^ 2) = s₁
  generalize s (sectionChart σ c (w, u) 0 ^ 2 + sectionChart σ c (w, u) 2 ^ 2) = s₂
  have h7 : -σ * (-σ * y 0 - c * y 1) + c * (c * y 0 - σ * y 1) = y 0 := by
    linear_combination y 0 * hc
  have h8 := hσ.ne'
  rw [h7]
  simp only [sectionChart, Matrix.cons_val]
  field_simp
  ring

/-- The derivative of an even function vanishes at the centre. -/
theorem fderiv_eq_zero_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (h : ∀ x, f (-x) = f x) : fderiv ℝ f 0 = 0 := by
  by_cases hf : DifferentiableAt ℝ f 0
  · have h1 : HasFDerivAt f (fderiv ℝ f 0) (-(0 : E)) := by
      rw [neg_zero]
      exact hf.hasFDerivAt
    have h2 := h1.comp (0 : E) (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).neg
    have h3 : f ∘ (fun x : E => -id x) = f := funext h
    have h4 := (h3 ▸ h2 : HasFDerivAt f _ 0).unique hf.hasFDerivAt
    ext x
    have h5 := congrArg (fun A : E →L[ℝ] ℝ => A x) h4
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg] at h5
    simp only [zero_apply]
    linarith
  · exact fderiv_zero_of_not_differentiableAt hf

private theorem chart_neg (σ c : ℝ) (x : Plane × ℝ) (i : Fin 3) :
    sectionChart σ c (-x) i = -sectionChart σ c x i := by
  fin_cases i <;> simp [sectionChart] <;> ring

/-- The length is even. -/
theorem closedLength_neg (s : ℝ → ℝ) (σ c X L : ℝ) (x : Plane × ℝ) :
    closedLength s σ c X L (-x) = closedLength s σ c X L x := by
  simp only [closedLength, chart_neg, neg_sq]

/-- The longitudinal difference is even. -/
theorem closedSlope_neg (s : ℝ → ℝ) (σ c : ℝ) (x : Plane × ℝ) :
    closedSlope s σ c (-x) = closedSlope s σ c x := by
  simp only [closedSlope, chart_neg, neg_sq]

/-- The longitudinal difference vanishes at the closed directions. -/
theorem closedSlope_zero (s : ℝ → ℝ) (σ c u : ℝ) : closedSlope s σ c (0, u) = 0 := by
  rw [closedSlope, sectionChart_zero]
  simp only [Matrix.cons_val, neg_sq, sub_self]

/-- The length at the closed directions. -/
theorem closedLength_zero (s : ℝ → ℝ) (hc : c ^ 2 + σ ^ 2 = 1) (X L u : ℝ) :
    closedLength s σ c X L (0, u) = L * s (u ^ 2) := by
  have h1 : (c * u) ^ 2 + (σ * u) ^ 2 = u ^ 2 := by linear_combination u ^ 2 * hc
  rw [closedLength, sectionChart_zero]
  simp only [Matrix.cons_val, neg_sq, h1]
  ring

/-- The functions of the closed path are smooth. -/
theorem contDiff_closed {s : ℝ → ℝ} (hs : SmoothCosine s) (σ c X L : ℝ) :
    ContDiff ℝ ∞ (closedLength s σ c X L) ∧ ContDiff ℝ ∞ (closedSlope s σ c) := by
  have h1 (i : Fin 3) : ContDiff ℝ ∞ fun x => sectionChart σ c x i :=
    contDiff_pi.mp ((contDiff_sectionChart σ c).of_le (by simp)) i
  have h2 (i j : Fin 3) : ContDiff ℝ ∞ fun x =>
      s (sectionChart σ c x i ^ 2 + sectionChart σ c x j ^ 2) :=
    hs.1.comp (((h1 i).pow 2).add ((h1 j).pow 2))
  exact ⟨((h2 0 1).mul contDiff_const).add ((h2 0 2).mul contDiff_const), (h2 0 1).sub (h2 0 2)⟩

/-- The derivative along the closed directions. -/
theorem fderiv_closed_direction {Ψ : Plane × ℝ → ℝ} (h : ContDiff ℝ ∞ Ψ) (u : ℝ) :
    HasDerivAt (fun v => Ψ (0, v)) (fderiv ℝ Ψ (0, u) (0, 1)) u := by
  have h1 : HasDerivAt (fun v : ℝ => ((0 : Plane), v)) (0, 1) u :=
    (hasDerivAt_const u 0).prodMk (hasDerivAt_id u)
  exact ((h.differentiable (by simp)) (0, u)).hasFDerivAt.comp_hasDerivAt u h1

/-- The centre is the only critical closed direction. -/
theorem closedLength_critical {s : ℝ → ℝ} (hs : SmoothCosine s) (hc : c ^ 2 + σ ^ 2 = 1)
    (hL : L ≠ 0) {u : ℝ} (hu : u ≠ 0) (hu1 : u ^ 2 < 1 / 2) :
    fderiv ℝ (closedLength s σ c X L) (0, u) (0, 1) ≠ 0 := by
  have h1 := fderiv_closed_direction (contDiff_closed hs σ c X L).1 u
  have h2 : (fun v => closedLength s σ c X L (0, v)) =ᶠ[𝓝 u]
      fun v => L * Real.sqrt (1 - v ^ 2) := by
    have h3 : ∀ᶠ v : ℝ in 𝓝 u, v ^ 2 < 1 / 2 :=
      (continuous_pow 2).continuousAt.eventually (Iio_mem_nhds hu1)
    filter_upwards [h3] with v hv
    rw [closedLength_zero s hc, hs.2 _ (by rwa [abs_of_nonneg (sq_nonneg v)])]
  have h3 : 0 < 1 - u ^ 2 := by linarith
  have h4 : HasDerivAt (fun v : ℝ => L * Real.sqrt (1 - v ^ 2))
      (L * (-(2 * u) / (2 * Real.sqrt (1 - u ^ 2)))) u := by
    have h5 : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-(2 * u)) u := by
      simpa using ((hasDerivAt_id u).pow 2).const_sub 1
    exact (h5.sqrt h3.ne').const_mul L
  rw [(h1.congr_of_eventuallyEq h2.symm).unique h4]
  have h6 := (Real.sqrt_pos.mpr h3).ne'
  exact mul_ne_zero hL (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hu))
    (mul_ne_zero two_ne_zero h6))

/-- The data of the section for a retraced perpendicular. -/
theorem sectionData_retraced (h : RayFrame e φ σ c X o p₀) (hG : IsHalfTurn e φ σ c L G)
    (hσ : 0 < σ) (hc : c ^ 2 + σ ^ 2 = 1) (hL : 0 < L) {s : ℝ → ℝ} (hs : SmoothCosine s)
    {q : Dir → ℂ} (hq : ContDiff ℝ ∞ q) (hqs : tsupport q ⊆ Metric.closedBall 0 (1 / 8)) :
    ∃ ε : ℝ, SectionData o p₀ (pullDir G (edgeDir e s φ))
      (pullShift G (edgeDir e s φ) (edgeShift e s φ)) q (sectionChart σ c)
        (fun _ => ((1 / (2 * σ) : ℝ) : ℂ)) (closedLength s σ c X L) (closedSlope s σ c) ε := by
  obtain ⟨h1, h2⟩ := contDiff_edge e hs φ
  obtain ⟨h3, h4⟩ := contDiff_closed hs σ c X L
  have hqc : HasCompactSupport q :=
    (isCompact_closedBall (0 : Dir) (1 / 8)).of_isClosed_subset (isClosed_tsupport q) hqs
  have hχ : ContDiff ℝ ∞ (sectionChart σ c) := (contDiff_sectionChart σ c).of_le (by simp)
  have hunit {d : Dir} (hd : ‖d‖ < 1 / 4) : ‖pullDir G (edgeDir e s φ) d‖ = 1 := by
    rw [pullDir, LinearIsometryEquiv.norm_map]
    exact norm_edgeDir e hs φ (sq_add_sq_lt hd 0 1)
  have hcomp : HasCompactSupport fun x => q (sectionChart σ c x) := by
    refine HasCompactSupport.intro (hqc.isCompact.image (continuous_sectionCoordinates σ c))
      fun x hx => ?_
    by_contra h0
    exact hx ⟨_, subset_tsupport q h0, sectionCoordinates_chart hσ c x⟩
  have hsupp {u : ℝ} (hu : ((0 : Plane), u) ∈ tsupport fun x =>
      ((1 / (2 * σ) : ℝ) : ℂ) * q (sectionChart σ c x)) : u ^ 2 < 1 / 2 := by
    have h5 : (tsupport fun x => ((1 / (2 * σ) : ℝ) : ℂ) * q (sectionChart σ c x)) ⊆
        sectionChart σ c ⁻¹' Metric.closedBall 0 (1 / 8) :=
      closure_minimal (fun x hx => hqs (subset_tsupport q (right_ne_zero_of_mul hx)))
        (Metric.isClosed_closedBall.preimage hχ.continuous)
    have h6 : ‖sectionChart σ c (0, u)‖ ≤ 1 / 8 := mem_closedBall_zero_iff.mp (h5 hu)
    have h7 := sq_add_sq_lt (h6.trans_lt (by norm_num)) 0 2
    rw [sectionChart_zero] at h7
    simp only [Matrix.cons_val] at h7
    have h8 : (c * u) ^ 2 + (σ * u) ^ 2 = u ^ 2 := by linear_combination u ^ 2 * hc
    linarith
  have hnear : ∀ᶠ x in 𝓝 (0 : Plane × ℝ), ‖sectionChart σ c x‖ < 1 / 4 := by
    have h5 : ‖sectionChart σ c 0‖ < 1 / 4 := by
      have h6 : sectionChart σ c 0 = 0 := by
        funext i
        fin_cases i <;> simp [sectionChart]
      rw [h6, norm_zero]
      norm_num
    exact hχ.continuous.norm.continuousAt.eventually (Iio_mem_nhds h5)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨ε, contDiff_pullDir G h1, contDiff_pullShift G h1 h2, hq, hqc,
    fun d hd => hunit ((mem_closedBall_zero_iff.mp (hqs (subset_tsupport q hd))).trans_lt
      (by norm_num)), hχ, contDiff_const, hcomp.mul_left, fun F hF hFs => ?_, h3, h4,
    fun x _ y t => closed_phase h hG hσ hc s x y t, hε,
    fun x hx => hunit (hball (by rwa [dist_zero_right])),
    fun v => by rw [fderiv_eq_zero_of_even (closedLength_neg s σ c X L)]; rfl,
    fun v => by rw [fderiv_eq_zero_of_even (closedSlope_neg s σ c)]; rfl,
    fun u _ => closedSlope_zero s σ c u,
    fun u hu hmem => closedLength_critical hs hc hL.ne' hu (hsupp hmem), fun u _ => ?_⟩
  · have hFc : HasCompactSupport F :=
      hqc.isCompact.of_isClosed_subset (isClosed_tsupport F) hFs
    have hc' : HasCompactSupport fun x => F (sectionChart σ c x) := by
      refine HasCompactSupport.intro (hFc.isCompact.image (continuous_sectionCoordinates σ c))
        fun x hx => ?_
      by_contra h0
      exact hx ⟨_, subset_tsupport F h0, sectionCoordinates_chart hσ c x⟩
    have hi : Integrable (fun x => F (sectionChart σ c x))
        ((volume : Measure Plane).prod (volume : Measure ℝ)) :=
      (hF.comp hχ.continuous).integrable_of_hasCompactSupport hc'
    rw [integral_sectionChart hσ c hF hFc, integral_const_mul]
    congr 1
    exact (integral_prod_symm _ hi).symm
  · have h5 := fderiv_closed_direction h4 u
    have h6 : (fun v => closedSlope s σ c ((0 : Plane), v)) = fun _ => 0 :=
      funext (closedSlope_zero s σ c)
    rw [h6] at h5
    exact h5.unique (hasDerivAt_const u 0)

end HearingTetrahedra.Wave.RowEvaluation
