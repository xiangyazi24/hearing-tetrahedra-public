import HearingTetrahedra.Wave.WedgeFrontKernel.SphericalKernel

/-!
# The critical direction of the broken line

The component of a broken line through the edge along a direction is at most the length of the
straight path. Near the straight path the only critical point, and the only maximum, is the
direction of the straight path at angle zero.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- If the zeros of a continuous function in a compact set lie in an open set for one value
of the parameter, the same holds for small values and nearby parameters. -/
theorem exists_level_radius {P Q E : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [NormedAddCommGroup E] {p₀ : P} {B V : Set Q} (hB : IsCompact B) (hV : IsOpen V)
    {F : P × Q → E} (hF : Continuous F) (h : ∀ q ∈ B, F (p₀, q) = 0 → q ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p in 𝓝 p₀, ∀ q ∈ B, ‖F (p, q)‖ < ε → q ∈ V := by
  have h1 : ∀ᶠ z : P × ℝ in 𝓝 (p₀, 0), ∀ q ∈ B, ‖F (z.1, q)‖ < z.2 → q ∈ V := by
    refine hB.eventually_forall_of_forall_eventually fun q hq => ?_
    by_cases hqV : q ∈ V
    · have h2 : Tendsto (fun w : (P × ℝ) × Q => w.2) (𝓝 ((p₀, 0), q)) (𝓝 q) := continuousAt_snd
      filter_upwards [h2.eventually (hV.mem_nhds hqV)] with w hw _ using hw
    · have h3 : 0 < ‖F (p₀, q)‖ := norm_pos_iff.mpr fun h0 => hqV (h q hq h0)
      have h4 : Continuous fun w : (P × ℝ) × Q => ‖F (w.1.1, w.2)‖ - w.1.2 :=
        (hF.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).norm.sub
          (continuous_snd.comp continuous_fst)
      have h5 : ∀ᶠ w : (P × ℝ) × Q in 𝓝 ((p₀, 0), q), 0 < ‖F (w.1.1, w.2)‖ - w.1.2 :=
        h4.continuousAt.eventually_const_lt (by simpa using h3)
      filter_upwards [h5] with w hw hlt
      linarith
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨a, ha, b, hb, hab⟩ := h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hb
  refine ⟨ε / 2, half_pos hε, ha.mono fun p hp => hab hp (hball _ ?_)⟩
  rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hε).le]
  exact half_lt_self hε

/-- The latitude of the straight path. -/
def straightLatitude (p : FrontParam) : ℝ := Real.arcsin (p.2.2.1 / straightLength p)

/-- The square of the length of the straight path. -/
theorem straightLength_sq (p : FrontParam) :
    straightLength p ^ 2 = (p.1 + p.2.1) ^ 2 + p.2.2.1 ^ 2 := by
  have h : lengthSquare p 1 = (p.1 + p.2.1) ^ 2 + p.2.2.1 ^ 2 := by
    unfold lengthSquare
    ring
  rw [straightLength, h, Real.sq_sqrt (by positivity)]

/-- The straight path has positive length. -/
theorem straightLength_pos {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1) :
    0 < straightLength p := Real.sqrt_pos.mpr (lengthSquare_pos hr hr' one_pos)

/-- The latitude of the straight path in terms of the radii and the height. -/
theorem straightLatitude_spec {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1) :
    straightLength p * Real.sin (straightLatitude p) = p.2.2.1 ∧
      straightLength p * Real.cos (straightLatitude p) = p.1 + p.2.1 ∧
      0 < Real.cos (straightLatitude p) := by
  have hl := straightLength_pos hr hr'
  have hsq := straightLength_sq p
  have h1 : |p.2.2.1 / straightLength p| ≤ 1 := by
    rw [abs_div, abs_of_pos hl, div_le_one hl]
    exact abs_le_of_sq_le_sq (by rw [hsq]; nlinarith [sq_nonneg (p.1 + p.2.1)]) hl.le
  have h2 := abs_le.mp h1
  have h3 : Real.sin (straightLatitude p) = p.2.2.1 / straightLength p :=
    Real.sin_arcsin h2.1 h2.2
  have h4 : straightLength p * Real.sin (straightLatitude p) = p.2.2.1 := by
    rw [h3]
    field_simp
  have h5 : 0 ≤ Real.cos (straightLatitude p) := Real.cos_arcsin_nonneg _
  have h6 : (straightLength p * Real.cos (straightLatitude p)) ^ 2 = (p.1 + p.2.1) ^ 2 := by
    have h7 := Real.sin_sq_add_cos_sq (straightLatitude p)
    have h8 : (straightLength p * Real.sin (straightLatitude p)) ^ 2 = p.2.2.1 ^ 2 := by rw [h4]
    linear_combination hsq - h8 + straightLength p ^ 2 * h7
  have h7 : straightLength p * Real.cos (straightLatitude p) = p.1 + p.2.1 :=
    (sq_eq_sq₀ (mul_nonneg hl.le h5) (add_pos hr hr').le).mp h6
  refine ⟨h4, h7, lt_of_le_of_ne h5 fun h0 => ?_⟩
  rw [← h0, mul_zero] at h7
  linarith

/-- The latitude of the straight path lies strictly between the poles. -/
theorem straightLatitude_mem {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1) :
    straightLatitude p ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have h1 := Real.arcsin_mem_Icc (p.2.2.1 / straightLength p)
  have h2 := (straightLatitude_spec hr hr').2.2
  refine ⟨lt_of_le_of_ne h1.1 fun h => ?_, lt_of_le_of_ne h1.2 fun h => ?_⟩
  · rw [← h, Real.cos_neg, Real.cos_pi_div_two] at h2
    exact lt_irrefl _ h2
  · rw [h, Real.cos_pi_div_two] at h2
    exact lt_irrefl _ h2

/-- The critical point of the component. -/
def criticalPoint (p : FrontParam) : ℝ × ℝ × ℝ := (0, straightLatitude p, 0)

/-- The component in terms of the straight path. -/
theorem directionPhase_eq {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1) (q : ℝ × ℝ × ℝ) :
    directionPhase p q = straightLength p * Real.cos (q.2.1 - straightLatitude p) -
      Real.cos q.2.1 * (p.1 * (1 - Real.cos q.2.2) + p.2.1 * (1 - Real.cos (q.2.2 - q.1))) := by
  obtain ⟨h1, h2, -⟩ := straightLatitude_spec hr hr'
  rw [directionPhase, Real.cos_sub q.2.1]
  linear_combination -Real.sin q.2.1 * h1 - Real.cos q.2.1 * h2

/-- The component at the critical point is the length of the straight path. -/
theorem directionPhase_critical {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1) :
    directionPhase p (criticalPoint p) = straightLength p := by
  rw [directionPhase_eq hr hr', criticalPoint]
  simp

/-- The angles of the broken lines and the directions near the straight path. -/
def directionBox : Set (ℝ × ℝ × ℝ) :=
  Icc (-1) 1 ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Icc (-Real.pi) Real.pi

/-- The box of angles is compact. -/
theorem isCompact_directionBox : IsCompact directionBox :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- The component takes the length of the straight path only at the critical point. -/
theorem eq_criticalPoint {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ directionBox) (h : directionPhase p q = straightLength p) :
    q = criticalPoint p := by
  obtain ⟨⟨hv1, hv2⟩, ⟨ht1, ht2⟩, ha1, ha2⟩ := hq
  have hπ := Real.pi_gt_three
  have hl := straightLength_pos hr hr'
  obtain ⟨hm1, hm2⟩ := straightLatitude_mem hr hr'
  have hc : 0 ≤ Real.cos q.2.1 := Real.cos_nonneg_of_mem_Icc ⟨ht1, ht2⟩
  rw [directionPhase_eq hr hr'] at h
  have b1 : 0 ≤ 1 - Real.cos q.2.2 := by linarith [Real.cos_le_one q.2.2]
  have b2 : 0 ≤ 1 - Real.cos (q.2.2 - q.1) := by linarith [Real.cos_le_one (q.2.2 - q.1)]
  have b3 : 0 ≤ p.1 * (1 - Real.cos q.2.2) := mul_nonneg hr.le b1
  have b4 : 0 ≤ p.2.1 * (1 - Real.cos (q.2.2 - q.1)) := mul_nonneg hr'.le b2
  have b5 := mul_nonneg hc (add_nonneg b3 b4)
  have b6 := Real.cos_le_one (q.2.1 - straightLatitude p)
  have h1 : Real.cos (q.2.1 - straightLatitude p) = 1 := by
    by_contra hne
    have := mul_lt_mul_of_pos_left (lt_of_le_of_ne b6 hne) hl
    linarith
  have h2 : q.2.1 = straightLatitude p := by
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp h1
    linarith
  have hc' : 0 < Real.cos q.2.1 := by
    rw [h2]
    exact (straightLatitude_spec hr hr').2.2
  have h3 : p.1 * (1 - Real.cos q.2.2) + p.2.1 * (1 - Real.cos (q.2.2 - q.1)) = 0 := by
    rw [h1, mul_one] at h
    have : Real.cos q.2.1 * (p.1 * (1 - Real.cos q.2.2) +
      p.2.1 * (1 - Real.cos (q.2.2 - q.1))) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hc'.ne'
  have h4 : 1 - Real.cos q.2.2 = 0 :=
    (mul_eq_zero.mp (by linarith : p.1 * (1 - Real.cos q.2.2) = 0)).resolve_left hr.ne'
  have h5 : 1 - Real.cos (q.2.2 - q.1) = 0 :=
    (mul_eq_zero.mp (by linarith : p.2.1 * (1 - Real.cos (q.2.2 - q.1)) = 0)).resolve_left hr'.ne'
  have h6 : q.2.2 = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp (by linarith)
  have h7 : q.2.2 - q.1 = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp (by linarith)
  exact Prod.ext (by change q.1 = 0; linarith) (Prod.ext h2 h6)

/-- The derivative along a curve in the second variable. -/
theorem fderiv_curve {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : P × Q → ℝ} {p : P} {c : ℝ → Q} {e : Q}
    {t d : ℝ} (hf : DifferentiableAt ℝ f (p, c t)) (hc : HasDerivAt c e t)
    (hd : HasDerivAt (fun t => f (p, c t)) d t) : fderiv ℝ f (p, c t) (0, e) = d := by
  have h1 : HasDerivAt (fun t : ℝ => (p, c t)) ((0 : P), e) t := (hasDerivAt_const t p).prodMk hc
  exact (hf.hasFDerivAt.comp_hasDerivAt t h1).unique hd

/-- The component has no other critical point near the straight path. -/
theorem exists_direction_derivative {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : P → FrontParam} {x : P} {p : FrontParam} (hx : m x = p) (hr : 0 < p.1) (hr' : 0 < p.2.1)
    {v θ α : ℝ} (hdiff : DifferentiableAt ℝ
      (fun z : P × (ℝ × ℝ × ℝ) => directionPhase (m z.1) z.2) (x, (v, θ, α)))
    (hθ : |θ| < Real.pi / 2) (hα : |α| < 1) (hv : |α - v| < 1)
    (hne : (v, θ, α) ≠ criticalPoint p) :
    ∃ e : ℝ × ℝ × ℝ, fderiv ℝ (fun z : P × (ℝ × ℝ × ℝ) => directionPhase (m z.1) z.2)
      (x, (v, θ, α)) (0, e) ≠ 0 := by
  subst hx
  have hπ := Real.pi_gt_three
  have hθ' := abs_lt.mp hθ
  have hα' := abs_lt.mp hα
  have hv' := abs_lt.mp hv
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ'
  -- The derivative in the angle of the broken line.
  have d1 : HasDerivAt (fun v => directionPhase (m x) (v, θ, α))
      (Real.cos θ * ((m x).2.1 * Real.sin (α - v))) v := by
    have h1 : HasDerivAt (fun v => α - v) (-1) v := (hasDerivAt_id v).const_sub α
    refine ((((h1.cos).const_mul (m x).2.1).const_add ((m x).1 * Real.cos α)).const_mul
      (Real.cos θ)).add_const
        ((m x).2.2.1 * Real.sin θ) |>.congr_deriv ?_
    ring
  have c1 : HasDerivAt (fun v : ℝ => (v, θ, α)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) v :=
    (hasDerivAt_id v).prodMk (hasDerivAt_const v (θ, α))
  -- The derivative in the longitude.
  have d2 : HasDerivAt (fun α => directionPhase (m x) (v, θ, α))
      (Real.cos θ * ((m x).1 * -Real.sin α + (m x).2.1 * -Real.sin (α - v))) α := by
    have h1 : HasDerivAt (fun α => α - v) 1 α := (hasDerivAt_id α).sub_const v
    refine ((((Real.hasDerivAt_cos α).const_mul (m x).1).add
      ((h1.cos).const_mul (m x).2.1)).const_mul (Real.cos θ)).add_const
        ((m x).2.2.1 * Real.sin θ) |>.congr_deriv ?_
    ring
  have c2 : HasDerivAt (fun α : ℝ => (v, θ, α)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) α :=
    (hasDerivAt_const α v).prodMk ((hasDerivAt_const α θ).prodMk (hasDerivAt_id α))
  -- The derivative in the latitude.
  have d3 : HasDerivAt (fun θ => directionPhase (m x) (v, θ, α))
      (-Real.sin θ * ((m x).1 * Real.cos α + (m x).2.1 * Real.cos (α - v)) +
        (m x).2.2.1 * Real.cos θ) θ := by
    have h1 := (Real.hasDerivAt_cos θ).mul_const
      ((m x).1 * Real.cos α + (m x).2.1 * Real.cos (α - v))
    have h2 := (Real.hasDerivAt_sin θ).const_mul (m x).2.2.1
    exact h1.add h2
  have c3 : HasDerivAt (fun θ : ℝ => (v, θ, α)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) θ :=
    (hasDerivAt_const θ v).prodMk ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ α))
  by_contra! hall
  have e1 := fderiv_curve (c := fun v : ℝ => (v, θ, α)) hdiff c1 d1
  have e2 := fderiv_curve (c := fun α : ℝ => (v, θ, α)) hdiff c2 d2
  have e3 := fderiv_curve (c := fun θ : ℝ => (v, θ, α)) hdiff c3 d3
  rw [hall] at e1 e2 e3
  have f1 : Real.sin (α - v) = 0 := by
    rcases mul_eq_zero.mp e1.symm with h | h
    · exact absurd h hc.ne'
    · exact (mul_eq_zero.mp h).resolve_left hr'.ne'
  have f2 : α - v = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp f1
  have f3 : Real.sin α = 0 := by
    rcases mul_eq_zero.mp e2.symm with h | h
    · exact absurd h hc.ne'
    · rw [f1, neg_zero, mul_zero, add_zero] at h
      exact neg_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hr.ne')
  have f4 : α = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp f3
  obtain ⟨g1, g2, -⟩ := straightLatitude_spec hr hr'
  obtain ⟨hm1, hm2⟩ := straightLatitude_mem hr hr'
  rw [f2, f4, Real.cos_zero, mul_one, mul_one, ← g1, ← g2] at e3
  have f5 : Real.sin (straightLatitude (m x) - θ) = 0 := by
    rw [Real.sin_sub]
    refine (mul_eq_zero.mp (?_ : straightLength (m x) * _ = 0)).resolve_left
      (straightLength_pos hr hr').ne'
    linear_combination -e3
  have f6 : straightLatitude (m x) - θ = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp f5
  apply hne
  rw [criticalPoint]
  exact Prod.ext (by change v = 0; linarith) (Prod.ext (by change θ = _; linarith) f4)

end HearingTetrahedra.Wave.WedgeFrontKernel
