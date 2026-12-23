import HearingTetrahedra.Wave.PoleMoment.MirrorPoleChart
import HearingTetrahedra.Wave.PoleMoment.PoleSection

/-!
# The chart across the pole for a directed two-mirror orbit

Two-mirror rows with an optical centre. The two sides of the orbit have equal and opposite
angular components on the closed directions, so the hyperplane `v 1 = v 2` of the pole meets the
closed directions only at the centre, transversally.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

variable {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point} {ν : Dir → Point}
  {M : Point × Dir → ℝ} {τ : ℝ} {a₀ : Dir} {ρ : ℝ} {χ : Plane × ℝ → Dir} {J : Plane × ℝ → ℂ}
  {Ψ ζ : Plane × ℝ → ℝ} {ε : ℝ}

/-- The chart may be used on a smaller ball. -/
theorem PoleSection.mono (h : PoleSection o p₀ ν M τ a₀ ρ χ J Ψ ζ ε) {ρ' : ℝ} (hρ : ρ' ≤ ρ) :
    PoleSection o p₀ ν M τ a₀ ρ' χ J Ψ ζ ε := by
  have hs : Metric.closedBall a₀ ρ' ⊆ Metric.closedBall a₀ ρ :=
    Metric.closedBall_subset_closedBall hρ
  obtain ⟨C, hC, hCx⟩ := h.compact
  exact
    { sign := h.sign
      centre := h.centre
      dir := h.dir
      shift := h.shift
      chart := h.chart
      jacobian := h.jacobian
      length := h.length
      slope := h.slope
      coord := fun x hx => h.coord x (hs hx)
      compact := ⟨C, hC, fun x hx => hCx x (hs hx)⟩
      change := fun F hF hF0 => h.change F hF fun d hd => hF0 d fun h1 => hd (hs h1)
      phase := fun x hx => h.phase x (hs hx)
      unit := fun d hd => h.unit d (hs hd)
      radius := h.radius
      unit_near := h.unit_near
      length_zero := h.length_zero
      slope_zero := h.slope_zero
      slope_closed := h.slope_closed }

variable {e G : Point ≃ᵃⁱ[ℝ] Point} {ψ φ a b c d X Y T : ℝ}

/-- The coordinates of a direction as a point of the plane and the line. -/
def crossPoint (a b c d : ℝ) (v : MirrorTriple) : Plane × ℝ :=
  (!₂[mirrorCross a b c d v 0, mirrorCross a b c d v 1], mirrorCross a b c d v 2)

/-- The developed longitudinal cosines are stationary at the central direction. -/
theorem hasFDerivAt_mirrorQ_center (hc : MirrorConstants a b c d) {j : Fin 3} (hj : j ≠ 0) :
    HasFDerivAt (mirrorQ a d j) (0 : MirrorTriple →L[ℝ] ℝ) ![a, 0, 0] := by
  have hd := hc.d_pos.ne'
  have h1 : (![a, 0, 0] : MirrorTriple) j = 0 := by
    fin_cases j
    · exact absurd rfl hj
    · rfl
    · rfl
  have h2 : 1 - a ^ 2 - (0 : ℝ) ^ 2 = d ^ 2 := by linear_combination -hc.unit
  have p0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) (![a, 0, 0] : MirrorTriple)
  have pj := hasFDerivAt_apply (𝕜 := ℝ) j (![a, 0, 0] : MirrorTriple)
  have h3 : 1 - (![a, 0, 0] : MirrorTriple) 0 ^ 2 - (![a, 0, 0] : MirrorTriple) j ^ 2 =
      d ^ 2 := by rw [h1, Matrix.cons_val_zero, h2]
  have h4 := (((p0.pow 2).const_sub 1).sub (pj.pow 2)).sqrt (by
    simp only [Pi.sub_apply, h3]
    positivity)
  have h5 := (p0.const_mul a).add (h4.const_mul d)
  refine (h5.congr_of_eventuallyEq (Eventually.of_forall fun v => rfl)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => ?_
  have h6 : Real.sqrt (1 - a ^ 2 - 0 ^ 2) = d := by rw [h2, Real.sqrt_sq hc.d_pos.le]
  simp only [Pi.sub_apply, h1, Matrix.cons_val_zero, h6, add_apply,
    smul_apply, sub_apply, neg_apply,
    ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- The outgoing direction is a unit vector, and its component along the orbit is the developed
longitudinal cosine. -/
theorem MirrorFrame.pull_facts (h : MirrorFrame e ψ φ a b c d X Y o p₀ G) (hT1 : T < 1)
    {s : ℝ → ℝ} (hs : SmoothCosineBelow s T) {v : Dir} (hv : v 0 ^ 2 + v 1 ^ 2 < T) :
    ‖pullDir G (edgeDir e s ψ) v‖ = 1 ∧ ⟪pullDir G (edgeDir e s ψ) v, o 0⟫ = mirrorQ a d 1 v := by
  constructor
  · rw [pullDir, LinearIsometryEquiv.norm_map, edgeDir, LinearIsometryEquiv.norm_map]
    exact norm_rayOut_below hs hT1 ψ hv
  · have h1 : ⟪pullDir G (edgeDir e s ψ) v, o 0⟫ =
        ⟪rayOut s ψ v, e.linearIsometryEquiv (G.linearIsometryEquiv (o 0))⟫ := by
      rw [pullDir, edgeDir]
      rw [← G.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
        ← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    have h2 : s (v 0 ^ 2 + v 1 ^ 2) = mirrorRad 1 v := by
      rw [hs.2 _ (by rwa [abs_of_nonneg (by positivity)]), mirrorRad, radialCosine, sub_sub]
    rw [h1, inner_rayOut, h.firstImage.1, h.firstImage.2.1, h.firstImage.2.2, h2, mirrorQ]
    ring

/-- **The chart across the pole of a directed two-mirror orbit.** The closed directions are
`mirrorClosed u` with the last coordinate `-2 b u / d`. -/
theorem MirrorFrame.exists_poleSection (h : MirrorFrame e ψ φ a b c d X Y o p₀ G)
    (hc : MirrorConstants a b c d) (hT : a ^ 2 < T) (hT1 : T < 1) {s : ℝ → ℝ}
    (hs : SmoothCosineBelow s T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ χ : Plane × ℝ → Dir, ∃ J : Plane × ℝ → ℂ, ∃ Ψ ζ : Plane × ℝ → ℝ, ∃ ε : ℝ,
      PoleSection o p₀ (pullDir G (edgeDir e s ψ))
        (pullShift G (edgeDir e s ψ) (twoShift e s ψ φ)) 1 ![a, 0, 0] ρ χ J Ψ ζ ε ∧
      ∀ u : ℝ, |u| < ε →
        χ (0, -(2 * b * u / d)) = mirrorClosed a b c d u ∧
        Ψ (0, -(2 * b * u / d)) = (X + Y) * Real.sqrt (1 - u ^ 2) ∧
        J (0, -(2 * b * u / d)) = ((d * (d * Real.sqrt (1 - u ^ 2) - a * c * u / d) ^ 2 /
          (4 * b ^ 2 * (1 - u ^ 2)) : ℝ) : ℂ) ∧
        ⟪pullDir G (edgeDir e s ψ) (mirrorClosed a b c d u), o 0⟫ = Real.sqrt (1 - u ^ 2) := by
  have hbp := hc.b_pos
  have hdp := hc.d_pos
  obtain ⟨χ, ρ, hρ, hχ, hgood, hJ, hleft, hright, hcomp, hchange⟩ :=
    exists_plane_chart (F := mirrorCross a b c d) (G := CrossGood a b c d T)
      (D := crossDet a b c d) (mirrorCross_center hc) (eventually_crossGood hc hT hT1)
      (fun v hv => contDiffAt_mirrorCross a b c d (hv.rad hT1).1 (hv.rad hT1).2)
      (fun v hv => contDiffAt_crossDet a b c d (hv.rad hT1).1 (hv.rad hT1).2)
      fun v hv => ⟨hv.2.2, by
        rw [det_mirrorCross a b c d (hv.rad hT1).1 (hv.rad hT1).2, abs_of_pos hv.2.2]⟩
  let Q : Fin 3 → Plane × ℝ → ℝ := fun j x => mirrorQ a d j (χ x)
  let Ψ : Plane × ℝ → ℝ := fun x => Y * Q 1 x + X * Q 2 x
  let ζ : Plane × ℝ → ℝ := fun x => Q 1 x - Q 2 x
  have hrad (x : Plane × ℝ) := (hgood x).rad hT1
  have hQ1 : ContDiff ℝ ∞ (Q 1) := contDiff_iff_contDiffAt.mpr fun x =>
    (contDiffAt_mirrorQ a d 1 (hrad x).1).comp x hχ.contDiffAt
  have hQ2 : ContDiff ℝ ∞ (Q 2) := contDiff_iff_contDiffAt.mpr fun x =>
    (contDiffAt_mirrorQ a d 2 (hrad x).2).comp x hχ.contDiffAt
  have hclosed : ∀ᶠ u in 𝓝 (0 : ℝ),
      χ (0, -(2 * b * u / d)) = mirrorClosed a b c d u ∧
      mirrorQ a d 1 (mirrorClosed a b c d u) = Real.sqrt (1 - u ^ 2) ∧
      mirrorQ a d 2 (mirrorClosed a b c d u) = Real.sqrt (1 - u ^ 2) ∧
      (crossDet a b c d (mirrorClosed a b c d u))⁻¹ =
        d * (d * Real.sqrt (1 - u ^ 2) - a * c * u / d) ^ 2 / (4 * b ^ 2 * (1 - u ^ 2)) := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), mirrorClosed a b c d u ∈ Metric.closedBall ![a, 0, 0] ρ := by
      have h2 := (continuous_mirrorClosed a b c d).tendsto 0
      rw [mirrorClosed_zero] at h2
      exact h2.eventually (Metric.closedBall_mem_nhds _ hρ)
    filter_upwards [h1, hc.closed_data, crossClosed_data hc] with u hu hd hx
    refine ⟨hleft _ hu _ (hx.1.trans ?_), hd.2.2.1, hd.2.2.2.1, hx.2⟩
    funext i
    fin_cases i <;> rfl
  have h00 : χ 0 = ![a, 0, 0] := by
    have h1 := hclosed.self_of_nhds.1
    rw [mirrorClosed_zero, mul_zero, zero_div, neg_zero] at h1
    exact h1
  have hDQ : ∀ j : Fin 3, j ≠ 0 → HasFDerivAt (Q j) (0 : Plane × ℝ →L[ℝ] ℝ) 0 := by
    intro j hj
    have h1 := (hχ.differentiable (by simp) 0).hasFDerivAt
    have h2 := hasFDerivAt_mirrorQ_center hc hj
    rw [← h00] at h2
    exact (h2.comp 0 h1).congr_fderiv (ContinuousLinearMap.zero_comp _)
  have hDΨ : fderiv ℝ Ψ 0 = 0 := by
    have h1 := ((hDQ 1 (by decide)).const_mul Y).add ((hDQ 2 (by decide)).const_mul X)
    rw [smul_zero, smul_zero, add_zero] at h1
    exact h1.fderiv
  have hDζ : fderiv ℝ ζ 0 = 0 := by
    have h1 := (hDQ 1 (by decide)).sub (hDQ 2 (by decide))
    rw [sub_zero] at h1
    exact h1.fderiv
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.mp hclosed
  -- one radius for the parameter and the last coordinate
  let m : ℝ := min 1 (2 * b / d)
  have hm : 0 < m := lt_min one_pos (by positivity)
  refine ⟨ρ, hρ, χ, _, Ψ, ζ, m * ε₁,
    { sign := Or.inl rfl
      centre := by simp [poleCoord]
      dir := contDiff_pullDir G (contDiff_two e hs.1 ψ φ).1
      shift := contDiff_pullShift G (contDiff_two e hs.1 ψ φ).1 (contDiff_two e hs.1 ψ φ).2
      chart := hχ
      jacobian := hJ
      length := (contDiff_const.mul hQ1).add (contDiff_const.mul hQ2)
      slope := hQ1.sub hQ2
      coord := fun x hx => ?_
      compact := hcomp
      change := hchange
      phase := fun x hx y t => ?_
      unit := fun v hv => ?_
      radius := mul_pos hm hε₁
      unit_near := fun x _ => (MirrorFrame.pull_facts h hT1 hs (hgood x).1).1
      length_zero := fun w => by rw [hDΨ]; rfl
      slope_zero := fun w => by rw [hDζ]; rfl
      slope_closed := fun v hv => ?_ }, fun u hu => ?_⟩
  · have h1 := congrFun (hright x hx) 2
    rw [poleCoord, one_mul]
    exact h1
  · have hm0 := congrFun (hright x hx) 0
    have hm1 := congrFun (hright x hx) 1
    change mirrorMatch a b c d (χ x) 0 = x.1 0 at hm0
    change mirrorMatch a b c d (χ x) 1 = x.1 1 at hm1
    rw [h.phase hs y t (hgood x).1 (hgood x).2.1, hm0, hm1, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    change y 0 * x.1 0 + y 1 * x.1 1 + t * ζ x + Ψ x = x.1 0 * y 0 + x.1 1 * y 1 + t * ζ x + Ψ x
    ring
  · have h1 : χ (crossPoint a b c d v) = v := hleft v hv _ (by
      funext i
      fin_cases i <;> rfl)
    exact h1 ▸ (MirrorFrame.pull_facts h hT1 hs (hgood (crossPoint a b c d v)).1).1
  · have h1 : |-(d * v / (2 * b))| < ε₁ := by
      rw [abs_neg, abs_div, abs_mul, abs_of_pos hdp, abs_of_pos (by positivity : 0 < 2 * b),
        div_lt_iff₀ (by positivity)]
      have h2 : m * ε₁ ≤ 2 * b / d * ε₁ := mul_le_mul_of_nonneg_right (min_le_right _ _) hε₁.le
      calc d * |v| < d * (2 * b / d * ε₁) := mul_lt_mul_of_pos_left (hv.trans_le h2) hdp
        _ = ε₁ * (2 * b) := by field_simp
    obtain ⟨c1, c2, c3, -⟩ := hball (y := -(d * v / (2 * b)))
      (by rw [dist_zero_right, Real.norm_eq_abs]; exact h1)
    have h3 : -(2 * b * -(d * v / (2 * b)) / d) = v := by field_simp
    rw [h3] at c1
    change mirrorQ a d 1 (χ (0, v)) - mirrorQ a d 2 (χ (0, v)) = 0
    rw [c1, c2, c3, sub_self]
  · have h1 : |u| < ε₁ := hu.trans_le (mul_le_of_le_one_left hε₁.le (min_le_left _ _))
    obtain ⟨c1, c2, c3, c4⟩ := hball (y := u) (by simpa using h1)
    refine ⟨c1, ?_, ?_, ?_⟩
    · change Y * mirrorQ a d 1 (χ (0, _)) + X * mirrorQ a d 2 (χ (0, _)) = _
      rw [c1, c2, c3]
      ring
    · beta_reduce
      rw [c1, c4]
    · have hg : CrossGood a b c d T (mirrorClosed a b c d u) := c1 ▸ hgood _
      rw [(MirrorFrame.pull_facts h hT1 hs hg.1).2, c2]

end HearingTetrahedra.Wave.PoleMoment
