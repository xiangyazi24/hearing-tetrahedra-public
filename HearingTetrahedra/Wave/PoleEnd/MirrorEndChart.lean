import HearingTetrahedra.Wave.PoleEnd.EndPhase

/-!
# The chart at the end of a glide band of two-mirror orbits

At an optical end, at a tied altitude end and at an apex end the hyperplane of the pole contains
all closed directions of the two-mirror orbit. The coordinates across the hyperplane give the
chart, and the value of the end is an integral over the closed directions with explicit
amplitudes.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.PoleMoment

namespace HearingTetrahedra.Wave.PoleEnd

/-- The numerator in the chart. -/
def endDensity (a b c d : ℝ) (χ : Plane × ℝ → Dir) (n : Dir → ℂ) (x : Plane × ℝ) : ℂ :=
  (endWeight a b c d (χ x) : ℂ) * n (χ x)

/-- The density on the hyperplane of the pole in the chart, with the cutoff `β`. -/
def planeDensity (a b c d : ℝ) (χ : Plane × ℝ → Dir) (β : Dir → ℂ) (q : ℝ × ℝ → ℂ) (y : ℝ × ℝ) :
    ℂ :=
  -(endWeight a b c d (χ (planeSlice y)) : ℂ) *
    (β (χ (planeSlice y)) * q (χ (planeSlice y) 0, χ (planeSlice y) 1))

variable {a b c d T ρ ε X Y : ℝ} {χ : Plane × ℝ → Dir}

namespace EndMap

/-- The weight at the closed directions. -/
theorem weight_axis (h : EndMap a b c d T ρ χ ε) (hc : MirrorConstants a b c d) {u : ℝ}
    (hu : |u| < ε) : endWeight a b c d (χ (0, u)) =
      -(closedRadius a c d u / (2 * Real.sqrt (1 - u ^ 2))) := by
  rw [h.closed u hu, endWeight, h.ratio u hu, h.jacobian u hu]
  have p1 := (h.radius u hu).ne'
  have p2 := (Real.sqrt_pos.mpr (h.unit u hu)).ne'
  have p3 := hc.b_pos.ne'
  have h1 : 1 - u ^ 2 = Real.sqrt (1 - u ^ 2) ^ 2 := (Real.sq_sqrt (h.unit u hu).le).symm
  rw [h1, Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp

variable {e G : Point ≃ᵃⁱ[ℝ] Point} {ψ φ : ℝ} {o : OrthonormalBasis (Fin 3) ℝ Point}
  {p₀ : Point} {s : ℝ → ℝ}

/-- The data of the section for a density that vanishes where the chart leaves the ball. -/
theorem section_phase (h : EndMap a b c d T ρ χ ε) (hc : MirrorConstants a b c d) (hT1 : T < 1)
    (hL : 0 < X + Y) (hs : SmoothCosineBelow s T) {H : Plane × ℝ → ℂ} (hH : ContDiff ℝ ∞ H)
    (hHs : ∀ x, H x ≠ 0 → χ x ∈ Metric.closedBall ![a, 0, 0] ρ) :
    SectionPhase (endLength a d X Y χ) (endSlope a d χ) (fun x => closingDir e s φ (χ x)) H := by
  obtain ⟨h1, h2⟩ := h.contDiff_phase hT1 X Y
  obtain ⟨h3, h4⟩ := h.phase_center hc X Y
  obtain ⟨C, hC, hCx⟩ := h.compact
  have ht : ∀ u, ((0 : Plane), u) ∈ tsupport H → |u| < ε := fun u hu =>
    h.axis_near u (closure_minimal hHs
      (Metric.isClosed_closedBall.preimage h.smooth.continuous) hu)
  exact
    { length := h1
      slope := h2
      dir := (contDiff_closingDir e hs.1 φ).comp h.smooth
      density := hH
      compact := HasCompactSupport.intro hC fun x hx => by
        by_contra h5
        exact hx (hCx x (hHs x h5))
      unit := fun x _ => norm_closingDir hs hT1 (h.good x).1.2.1
      length_zero := fun w => by rw [h3]; rfl
      slope_zero := fun w => by rw [h4]; rfl
      slope_closed := fun u hu => (h.phase_axis X Y (ht u hu)).2
      slope_crit := fun u hu => (h.phase_crit hT1 hL (ht u hu)).1
      length_crit := fun u h0 hu => (h.phase_crit hT1 hL (ht u hu)).2 h0 }

/-- The data of the section on the hyperplane of the pole. -/
theorem plane_phase (h : EndMap a b c d T ρ χ ε) (hc : MirrorConstants a b c d) (hT1 : T < 1)
    (hL : 0 < X + Y) (hs : SmoothCosineBelow s T) {K : ℝ × ℝ → ℂ} (hK : ContDiff ℝ ∞ K)
    (hKs : ∀ y, K y ≠ 0 → χ (planeSlice y) ∈ Metric.closedBall ![a, 0, 0] ρ) :
    SectionPhase (fun y => endLength a d X Y χ (planeSlice y))
      (fun y => endSlope a d χ (planeSlice y))
      (fun y => closingDir e s φ (χ (planeSlice y))) K := by
  obtain ⟨h1, h2⟩ := h.contDiff_phase hT1 X Y
  obtain ⟨h3, h4⟩ := h.phase_center hc X Y
  obtain ⟨C, hC, hCx⟩ := h.compact
  have hS : ContDiff ℝ ∞ planeSlice := planeSlice.contDiff
  have hd {f : Plane × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (y t : ℝ × ℝ) :
      fderiv ℝ (fun y => f (planeSlice y)) y t = fderiv ℝ f (planeSlice y) (planeSlice t) := by
    have h5 := ((hf.differentiable (by simp) (planeSlice y)).hasFDerivAt).comp y
      planeSlice.hasFDerivAt
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A t) h5.fderiv
  have ht : ∀ u, ((0 : ℝ), u) ∈ tsupport K → |u| < ε := fun u hu => by
    have h5 := closure_minimal hKs
      (Metric.isClosed_closedBall.preimage (h.smooth.continuous.comp planeSlice.continuous)) hu
    refine h.axis_near u ?_
    rw [← planeSlice_zero]
    exact h5
  let back : Plane × ℝ → ℝ × ℝ := fun x => (x.1 1, x.2)
  have hback : Continuous back :=
    ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp continuous_fst).prodMk
      continuous_snd
  exact
    { length := h1.comp hS
      slope := h2.comp hS
      dir := ((contDiff_closingDir e hs.1 φ).comp h.smooth).comp hS
      density := hK
      compact := HasCompactSupport.intro (hC.image hback) fun y hy => by
        by_contra h5
        refine hy ⟨planeSlice y, hCx _ (hKs y h5), ?_⟩
        simp [back, planeSlice_apply]
      unit := fun y _ => norm_closingDir hs hT1 (h.good _).1.2.1
      length_zero := fun w => by rw [hd h1, map_zero, h3]; rfl
      slope_zero := fun w => by rw [hd h2, map_zero, h4]; rfl
      slope_closed := fun u hu => by
        beta_reduce
        rw [planeSlice_zero]
        exact (h.phase_axis X Y (ht u hu)).2
      slope_crit := fun u hu => by
        rw [hd h2, planeSlice_zero, planeSlice_zero]
        exact (h.phase_crit hT1 hL (ht u hu)).1
      length_crit := fun u h0 hu => by
        rw [hd h1, planeSlice_zero, planeSlice_zero]
        exact (h.phase_crit hT1 hL (ht u hu)).2 h0 }

/-- **The section with the simple pole.** -/
theorem exists_section (h : EndMap a b c d T ρ χ ε) (hc : MirrorConstants a b c d) (hT1 : T < 1)
    (hL : 0 < X + Y) (hf : MirrorFrame e ψ φ a b c d X Y o p₀ G) (hs : SmoothCosineBelow s T)
    {n : Dir → ℂ} (hn : ContDiff ℝ ∞ n) (hns : ∀ v, n v ≠ 0 → v ∈ Metric.closedBall ![a, 0, 0] ρ)
    (hev : ∀ᶠ u in 𝓝 (0 : ℝ), (closedRadius a c d (-u) : ℂ) * n (mirrorClosed a b c d (-u)) =
      (closedRadius a c d u : ℂ) * n (mirrorClosed a b c d u)) :
    ∃ δ : ℝ, δ ≤ ε ∧ RowEvaluation.PoleSection crossUnit (frameFlip o 2) (frameFlip o 1)
      (endLength a d X Y χ) (endSlope a d χ) (fun x => closingDir e s φ (χ x))
      (endDensity a b c d χ n) δ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h.closed_mem.and hev)
  have hu {u : ℝ} (hu : |u| < min δ ε) := hball (y := u) (by
    simpa using hu.trans_le (min_le_left _ _))
  have hneg {u : ℝ} (hu : |u| < min δ ε) : |-u| < min δ ε := by rwa [abs_neg]
  have hH : ContDiff ℝ ∞ (endDensity a b c d χ n) :=
    (Complex.ofRealCLM.contDiff.comp (h.contDiff_weight hT1)).mul (hn.comp h.smooth)
  have f0 : frameFlip o 2 (o 0) = o 0 := frameFlip_other o (by decide)
  have f1 : frameFlip o 2 (o 1) = o 1 := frameFlip_other o (by decide)
  have f2 : frameFlip o 2 (o 2) = -o 2 := frameFlip_self o 2
  have g0 : frameFlip o 1 (o 0) = o 0 := frameFlip_other o (by decide)
  have g1 : frameFlip o 1 (o 1) = -o 1 := frameFlip_self o 1
  have g2 : frameFlip o 1 (o 2) = o 2 := frameFlip_other o (by decide)
  refine ⟨min δ ε, min_le_right _ _,
    { h.section_phase hc hT1 hL hs hH fun x hx => hns _ (right_ne_zero_of_mul hx) with
      normal := norm_crossUnit
      radius := lt_min hδ h.range_pos
      involution := frameFlip_twice o 2
      density_even := fun u h0 => ?_
      length_even := fun u h0 => ?_
      length_odd := fun u h0 => ?_
      slope_odd := fun u h0 => ?_
      dir_even := fun u h0 => ?_
      dir_second := fun u h0 => ?_
      dir_odd := fun u h0 => ?_ }⟩
  · have h1 := (hu h0).2
    rw [endDensity, endDensity, h.weight_axis hc (hu h0).1.1, h.weight_axis hc (hu (hneg h0)).1.1,
      h.closed _ (hu h0).1.1, h.closed _ (hu (hneg h0)).1.1, neg_sq]
    push_cast
    linear_combination (-1 / (2 * (Real.sqrt (1 - u ^ 2) : ℂ))) * h1
  · rw [(h.phase_axis X Y (hu h0).1.1).1, (h.phase_axis X Y (hu (hneg h0)).1.1).1, neg_sq]
  · rw [(h.phase_slope hc hT1 X Y (hu h0).1.2).1,
      (h.phase_slope hc hT1 X Y (hu (hneg h0)).1.2).1, neg_sq]
    ring
  · rw [(h.phase_slope hc hT1 X Y (hu h0).1.2).2,
      (h.phase_slope hc hT1 X Y (hu (hneg h0)).1.2).2, neg_sq]
    ring
  · rw [h.dir_axis hf hs (hu h0).1.1, h.dir_axis hf hs (hu (hneg h0)).1.1, neg_sq]
    simp only [map_neg, map_add, map_smul, f0, f2]
    module
  · rw [h.dir_axis hf hs (hu h0).1.1]
    simp only [map_neg, map_add, map_smul, g0, g2]
  · rw [h.dir_slope hc hT1 hf hs (hu h0).1.2, h.dir_slope hc hT1 hf hs (hu (hneg h0)).1.2, neg_sq]
    simp only [map_neg, map_add, map_smul, f0, f1, f2, g0, g1, g2]
    module

/-- **The first amplitude.** -/
theorem first_amplitude (h : EndMap a b c d T ρ χ ε) (hc : MirrorConstants a b c d) (hT1 : T < 1)
    (hf : MirrorFrame e ψ φ a b c d X Y o p₀ G) (hs : SmoothCosineBelow s T) {n : Dir → ℂ}
    (hn : ContDiff ℝ ∞ n) (hns : tsupport n ⊆ Metric.ball ![a, 0, 0] ρ) (k u : ℝ) :
    wave k (endLength a d X Y χ (0, u)) * (crossDeriv crossUnit (endDensity a b c d χ n) (0, u) *
        ((⟪closingDir e s φ (χ (0, u)), o 0⟫ : ℝ) : ℂ)) =
      -(wave k ((X + Y) * Real.sqrt (1 - u ^ 2)) *
        (endFirst a b c d n u * (Real.sqrt (1 - u ^ 2) : ℂ))) := by
  by_cases hu : χ (0, u) ∈ Metric.ball ![a, 0, 0] ρ
  · have hε := h.axis_near u (Metric.ball_subset_closedBall hu)
    have h1 : crossDeriv crossUnit (endDensity a b c d χ n) (0, u) = endFirst a b c d n u :=
      h.slope_numer hc hT1 hn hu
    rw [h1, (h.phase_axis X Y hε).1, (closingDir_frame hf hs (h.good (0, u)).1.2.1).1,
      h.closed u hε, (h.cosines u hε).2.2]
    push_cast
    ring
  · have h1 : crossDeriv crossUnit (endDensity a b c d χ n) (0, u) = 0 := by
      have h3 : tsupport (endDensity a b c d χ n) ⊆ χ ⁻¹' tsupport n :=
        closure_minimal (fun x hx => subset_tsupport n (right_ne_zero_of_mul hx))
          ((isClosed_tsupport n).preimage h.smooth.continuous)
      exact image_eq_zero_of_notMem_tsupport fun h2 =>
        hu (hns (h3 (tsupport_crossDeriv _ _ h2)))
    have h2 : fderiv ℝ n (mirrorClosed a b c d u) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h3 => hu ?_
      have h4 := hns (tsupport_fderiv_subset ℝ h3)
      rwa [h.closed u (h.closed_near u (Metric.ball_subset_closedBall h4))]
    simp [h1, endFirst, h2]

/-- **The second amplitude.** -/
theorem second_amplitude (h : EndMap a b c d T ρ χ ε) (hc : MirrorConstants a b c d)
    (hf : MirrorFrame e ψ φ a b c d X Y o p₀ G) (hs : SmoothCosineBelow s T) {β : Dir → ℂ}
    (hβ : ∀ v ∉ Metric.closedBall ![a, 0, 0] ρ, β v = 0) {q : ℝ × ℝ → ℂ}
    (hq : ∀ p, q p ≠ 0 → p ∈ Metric.closedBall ((a, 0) : ℝ × ℝ) ρ ∧ β (polePlane (-1) p) = 1)
    (k u : ℝ) :
    wave k (endLength a d X Y χ (0, u)) * (planeDensity a b c d χ β q (0, u) *
        ((⟪closingDir e s φ (χ (0, u)), o 0⟫ : ℝ) : ℂ)) =
      -(wave k ((X + Y) * Real.sqrt (1 - u ^ 2)) *
        (endPlane a b c d q u * (Real.sqrt (1 - u ^ 2) : ℂ))) := by
  rw [planeDensity, planeSlice_zero]
  by_cases hu : χ (0, u) ∈ Metric.closedBall ![a, 0, 0] ρ
  · have hε := h.axis_near u hu
    have h1 : β (mirrorClosed a b c d u) *
        q (mirrorClosed a b c d u 0, mirrorClosed a b c d u 1) =
          q (mirrorClosed a b c d u 0, mirrorClosed a b c d u 1) := by
      by_cases h2 : q (mirrorClosed a b c d u 0, mirrorClosed a b c d u 1) = 0
      · rw [h2, mul_zero]
      · have h3 := (hq _ h2).2
        rw [closed_mem_plane] at h3
        rw [h3, one_mul]
    rw [h.weight_axis hc hε, (h.phase_axis X Y hε).1,
      (closingDir_frame hf hs (h.good (0, u)).1.2.1).1, h.closed u hε, (h.cosines u hε).2.2, h1,
      endPlane]
    push_cast
    ring
  · have h1 : q (mirrorClosed a b c d u 0, mirrorClosed a b c d u 1) = 0 := by
      by_contra h2
      have h3 := polePlane_mem (hq _ h2).1
      rw [closed_mem_plane] at h3
      exact hu (by rwa [h.closed u (h.closed_near u h3)])
    simp [hβ _ hu, endPlane, h1]

end EndMap

/-- **The chart at the end of a glide band.** The orbit has the constants `a`, `b`, `c`, `d` and
the length `X + Y`. For every numerator `n` and every density `q` on the hyperplane of the pole
with small support there is a chart, if the product of `n` and the radial component is even along
the closed directions near the centre. The value of the end is `endValue`. -/
theorem exists_poleEndChart {e G : Point ≃ᵃⁱ[ℝ] Point} {ψ φ : ℝ}
    {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point}
    (hf : MirrorFrame e ψ φ a b c d X Y o p₀ G) (hc : MirrorConstants a b c d) (hL : 0 < X + Y)
    (hT : a ^ 2 < T) (hT1 : T < 1) {s : ℝ → ℝ} (hs : SmoothCosineBelow s T) :
    ∃ (ξ : Dir → Point) (m : Dir → ℝ),
      (∀ z v, pullShift G (edgeDir e s ψ) (twoShift e s ψ φ) (z, v) = ⟪ξ v, z⟫ + m v) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ o' : OrthonormalBasis (Fin 3) ℝ Point,
        o' 0 = o 0 → o' 1 = o 2 → o' 2 = o 1 →
        ∀ (n : Dir → ℂ) (q : ℝ × ℝ → ℂ), ContDiff ℝ ∞ n →
          tsupport n ⊆ Metric.closedBall ![a, 0, 0] ρ → ContDiff ℝ ∞ q →
          tsupport q ⊆ Metric.closedBall (a, 0) ρ →
          (∀ᶠ u in 𝓝 (0 : ℝ),
            (closedRadius a c d (-u) : ℂ) * n (mirrorClosed a b c d (-u)) =
              (closedRadius a c d u : ℂ) * n (mirrorClosed a b c d u)) →
          ∃ S S' χ H K Ψ ζ ε,
            PoleEndChart o' p₀ (pullDir G (edgeDir e s ψ)) ξ m (-1) n q S S' χ H K Ψ ζ ε ∧
            ∀ M k : ℝ, 1 ≤ k →
              frontConst k * poleEndValue o' ξ χ H K Ψ M k = endValue (X + Y) a b c d n q M k := by
  obtain ⟨ρ, χ, ε, h⟩ := exists_endMap hc hT hT1
  have hρ := h.ball_pos
  refine ⟨closingDir e s φ, closingShift G e s ψ φ, pullShift_two G e s ψ φ, ρ / 2,
    by positivity, fun o' h0 h1 h2 n q hn hns hq hqs hev => ?_⟩
  have hnb : tsupport n ⊆ Metric.ball ![a, 0, 0] ρ :=
    hns.trans (Metric.closedBall_subset_ball (by linarith))
  have hnc : ∀ v, n v ≠ 0 → v ∈ Metric.closedBall ![a, 0, 0] ρ := fun v hv =>
    Metric.ball_subset_closedBall (hnb (subset_tsupport n hv))
  let B : ContDiffBump (![a, 0, 0] : Dir) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  let β : Dir → ℂ := fun v => ((B v : ℝ) : ℂ)
  have hβs : ContDiff ℝ ∞ β := Complex.ofRealCLM.contDiff.comp B.contDiff
  have hβ : ∀ v ∉ Metric.closedBall ![a, 0, 0] ρ, β v = 0 := fun v hv => by
    have h3 : B v = 0 := B.zero_of_le_dist (le_of_not_ge fun h4 => hv h4)
    simp [β, h3]
  have hqb : ∀ p, q p ≠ 0 → p ∈ Metric.closedBall ((a, 0) : ℝ × ℝ) ρ ∧
      β (polePlane (-1) p) = 1 := fun p hp => by
    have h3 := hqs (subset_tsupport q hp)
    refine ⟨Metric.closedBall_subset_closedBall (by linarith) h3, ?_⟩
    have h4 : B (polePlane (-1) p) = 1 := B.one_of_mem_closedBall (EndMap.polePlane_mem h3)
    simp [β, h4]
  have hchi : ContDiff ℝ ∞ fun y => χ (planeSlice y) := h.smooth.comp planeSlice.contDiff
  have hK : ContDiff ℝ ∞ (planeDensity a b c d χ β q) :=
    (Complex.ofRealCLM.contDiff.comp
      ((h.contDiff_weight hT1).comp planeSlice.contDiff)).neg.mul
        ((hβs.comp hchi).mul (hq.comp ((contDiff_pi.mp hchi 0).prodMk (contDiff_pi.mp hchi 1))))
  have hKs : ∀ y, planeDensity a b c d χ β q y ≠ 0 →
      χ (planeSlice y) ∈ Metric.closedBall ![a, 0, 0] ρ := fun y hy => by
    by_contra h3
    exact hy (by simp [planeDensity, hβ _ h3])
  obtain ⟨δ, hδ, hsec⟩ := h.exists_section hc hT1 hL hf hs hn hnc hev
  have hphase (x : Plane × ℝ) (hx : χ x ∈ Metric.closedBall ![a, 0, 0] ρ) (y : Plane) (t : ℝ) :
      ⟪pullDir G (edgeDir e s ψ) (χ x) + closingDir e s φ (χ x), framePoint o' p₀ (y, t)⟫ +
        closingShift G e s ψ φ (χ x) =
          ⟪y, x.1⟫ + t * endSlope a d χ x + endLength a d X Y χ x := by
    have h3 := h.right x hx
    have h4 : endCross a b c d (χ x) 0 = x.1 0 := congrFun h3 0
    have h5 : endCross a b c d (χ x) 1 = x.1 1 := congrFun h3 1
    rw [closing_phase hf hs h0 h1 h2 y t (h.good x).1.1 (h.good x).1.2.1, h4, h5,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, endSlope, endLength]
    ring
  refine ⟨frameFlip o 2, frameFlip o 1, χ, endDensity a b c d χ n, planeDensity a b c d χ β q,
    endLength a d X Y χ, endSlope a d χ, δ,
    { outgoing := contDiff_pullDir G (contDiff_two e hs.1 ψ φ).1
      incoming := contDiff_closingDir e hs.1 φ
      shift := contDiff_closingShift G e hs.1 ψ φ
      chart := h.smooth
      first_fix := by rw [h0]; exact frameFlip_other o (by decide)
      second_fix := by rw [h0]; exact frameFlip_other o (by decide)
      pole := hsec
      plane := h.plane_phase hc hT1 hL hs hK hKs
      unit_near := fun y _ => norm_closingDir hs hT1 (h.good _).1.2.1
      slope_near := fun u hu => (h.phase_axis X Y (hu.trans_le hδ)).2
      phase := fun x hx => hphase x (hnc _ (right_ne_zero_of_mul hx))
      plane_phase := fun y hy => hphase _ (hKs y hy)
      change := fun F _ => h.change_pole hT1 (fun v hv => by
        by_contra h3
        exact hv (hnc v h3)) F
      plane_change := fun F _ => h.change_plane hc hT1 hβ hqb F }, fun M k _ => ?_⟩
  rw [poleEndValue, h0]
  simp only [h.first_amplitude hc hT1 hf hs hn hnb, h.second_amplitude hc hf hs hβ hqb,
    integral_neg]
  rw [endValue]
  ring

end HearingTetrahedra.Wave.PoleEnd
