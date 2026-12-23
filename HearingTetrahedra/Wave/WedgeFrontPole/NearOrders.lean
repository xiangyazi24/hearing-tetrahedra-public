import HearingTetrahedra.Wave.WedgeFrontPole.FiberIntegral

/-!
# Decay of the angular orders near the straight path

For small angles of the broken line the derivative of the phase in the directions vanishes only
near the direction of the straight path. The exponent of an angular order does not depend on the
directions. An oscillatory integral of one angular order whose amplitude vanishes near the
straight path therefore decays faster than every power of the sum of the frequency and the
order.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

section Real

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [MeasurableSpace Q]
  [BorelSpace Q]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] in
/-- The derivative of a complex form of a real function after a parameter is added. -/
theorem fderiv_ofReal_forget {f : P × Q → ℝ} {p : P} {q : Q} (hf : DifferentiableAt ℝ f (p, q))
    (t : ℝ) (e : Q) :
    fderiv ℝ (fun z : (P × ℝ) × Q => ((f (z.1.1, z.2) : ℝ) : ℂ)) ((p, t), q) (0, e) =
      ((fderiv ℝ f (p, q) (0, e) : ℝ) : ℂ) := by
  let L : (P × ℝ) × Q →L[ℝ] P × Q :=
    ((ContinuousLinearMap.fst ℝ P ℝ).comp (ContinuousLinearMap.fst ℝ (P × ℝ) Q)).prod
      (ContinuousLinearMap.snd ℝ (P × ℝ) Q)
  have h1 : HasFDerivAt (fun z : (P × ℝ) × Q => f (L z)) ((fderiv ℝ f (p, q)).comp L)
      ((p, t), q) := hf.hasFDerivAt.comp ((p, t), q) L.hasFDerivAt
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp ((p, t), q) h1).fderiv
  have h3 : fderiv ℝ (fun z : (P × ℝ) × Q => ((f (z.1.1, z.2) : ℝ) : ℂ)) ((p, t), q) = _ := h2
  rw [h3]
  simp [L]

/-- Decay of an oscillatory integral of one angular order with real phases. -/
theorem orderRapid_real (m : Measure Q) [m.IsAddHaarMeasure] {p₀ : P} {L : Set Q}
    (hL : IsCompact L) {f h g : P × Q → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hg : ContDiff ℝ ∞ g) (hs : ∀ p q, q ∉ L → g (p, q) = 0)
    (hn : ∀ q ∈ L, (∀ θ ∈ Icc (0 : ℝ) 1, ∃ e : Q,
      θ * fderiv ℝ f (p₀, q) (0, e) + (1 - θ) * fderiv ℝ h (p₀, q) (0, e) ≠ 0) ∨
        g =ᶠ[𝓝 (p₀, q)] 0) :
    OrderRapid p₀ fun p μ K => ∫ q, wave K (f (p, q)) * wave μ (h (p, q)) *
      ((g (p, q) : ℝ) : ℂ) ∂m := by
  let r : (P × ℝ) × Q → P × Q := fun z => (z.1.1, z.2)
  have hr : ContDiff ℝ ∞ r := by fun_prop
  have hc {u : P × Q → ℝ} (hu : ContDiff ℝ ∞ u) :
      ContDiffOn ℝ ∞ (fun z : (P × ℝ) × Q => ((u (r z) : ℝ) : ℂ)) univ :=
    (Complex.ofRealCLM.contDiff.comp (hu.comp hr)).contDiffOn
  obtain ⟨U, hU, h1⟩ := exists_order_decay m (p₀ := p₀) (isCompact_singleton (x := (0 : ℝ))) hL
    isOpen_univ (fun _ _ _ _ => mem_univ _) (hc hf) (hc hh) (hc hg)
    (fun ϑ _ => Eventually.of_forall fun z q hq => by
      simp only [r, hs z.1 q hq, Complex.ofReal_zero])
    (Eventually.of_forall fun p ϑ _ q _ =>
      ⟨(Complex.ofReal_im _).ge, (Complex.ofReal_im _).ge⟩)
    fun ϑ _ q hq θ hθ => by
      refine (hn q hq).imp (fun h2 => ?_) fun h2 => ?_
      · obtain ⟨e, he⟩ := h2 θ hθ
        refine ⟨e, ?_⟩
        rw [fderiv_ofReal_forget (hf.differentiable (by simp) _),
          fderiv_ofReal_forget (hh.differentiable (by simp) _)]
        exact_mod_cast he
      · have h3 : Tendsto r (𝓝 ((p₀, ϑ), q)) (𝓝 (p₀, q)) := hr.continuous.tendsto _
        filter_upwards [h3.eventually h2] with z hz
        rw [hz, Pi.zero_apply, Complex.ofReal_zero, Pi.zero_apply]
  refine ⟨U, hU, fun N => ?_⟩
  obtain ⟨C, hC, h2⟩ := h1 N
  refine ⟨C, hC, fun p hp μ hμ K hK => ?_⟩
  have h3 := h2 p hp 0 (mem_singleton 0) μ hμ K hK
  simp only [phaseExp_ofReal, r] at h3
  exact h3

end Real

/-- The derivative of the phase in the longitude. -/
def longitudeSlope (p : FrontParam) (q : Direction) : ℝ :=
  Real.cos q.2.1 * (p.1 * -Real.sin q.2.2 + p.2.1 * -Real.sin (q.2.2 - q.1))

/-- The derivative of the phase in the latitude. -/
def latitudeSlope (p : FrontParam) (q : Direction) : ℝ :=
  -Real.sin q.2.1 * (p.1 * Real.cos q.2.2 + p.2.1 * Real.cos (q.2.2 - q.1)) +
    p.2.2.1 * Real.cos q.2.1

/-- The derivatives of the phase in the directions. -/
theorem fderiv_linePhase (z : DirectionParam) (q : Direction) :
    fderiv ℝ linePhase (z, q) (0, ((0 : ℝ), (0 : ℝ), (1 : ℝ))) = longitudeSlope z.1 q ∧
      fderiv ℝ linePhase (z, q) (0, ((0 : ℝ), (1 : ℝ), (0 : ℝ))) = latitudeSlope z.1 q := by
  obtain ⟨v, θ, α⟩ := q
  have hd : DifferentiableAt ℝ linePhase (z, (v, θ, α)) :=
    contDiff_linePhase.differentiable (by simp) _
  constructor
  · have d2 : HasDerivAt (fun α => linePhase (z, (v, θ, α)))
        (Real.cos θ * (z.1.1 * -Real.sin α + z.1.2.1 * -Real.sin (α - v))) α := by
      have h1 : HasDerivAt (fun α => α - v) 1 α := (hasDerivAt_id α).sub_const v
      refine ((((Real.hasDerivAt_cos α).const_mul z.1.1).add
        ((h1.cos).const_mul z.1.2.1)).const_mul (Real.cos θ)).add_const
          (z.1.2.2.1 * Real.sin θ) |>.congr_deriv ?_
      ring
    have c2 : HasDerivAt (fun α : ℝ => (v, θ, α)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) α :=
      (hasDerivAt_const α v).prodMk ((hasDerivAt_const α θ).prodMk (hasDerivAt_id α))
    exact fderiv_curve (c := fun α : ℝ => (v, θ, α)) hd c2 d2
  · have d3 : HasDerivAt (fun θ => linePhase (z, (v, θ, α)))
        (-Real.sin θ * (z.1.1 * Real.cos α + z.1.2.1 * Real.cos (α - v)) +
          z.1.2.2.1 * Real.cos θ) θ := by
      have h1 := (Real.hasDerivAt_cos θ).mul_const
        (z.1.1 * Real.cos α + z.1.2.1 * Real.cos (α - v))
      have h2 := (Real.hasDerivAt_sin θ).const_mul z.1.2.2.1
      exact h1.add h2
    have c3 : HasDerivAt (fun θ : ℝ => (v, θ, α)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) θ :=
      (hasDerivAt_const θ v).prodMk ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ α))
    exact fderiv_curve (c := fun θ : ℝ => (v, θ, α)) hd c3 d3

/-- At the angle zero the phase is stationary in the directions only on the straight
path. -/
theorem eq_criticalPoint_of_slopes {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1)
    {q : Direction} (hv : q.1 = 0) (hθ : |q.2.1| < Real.pi / 2) (hα : |q.2.2| < 1)
    (h1 : longitudeSlope p q = 0) (h2 : latitudeSlope p q = 0) : q = criticalPoint p := by
  obtain ⟨v, θ, α⟩ := q
  simp only at hv hθ hα
  subst hv
  have hπ := Real.pi_gt_three
  have hθ' := abs_lt.mp hθ
  have hα' := abs_lt.mp hα
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ'
  simp only [longitudeSlope, latitudeSlope, sub_zero] at h1 h2
  have f3 : Real.sin α = 0 := by
    have h3 : Real.cos θ * (p.1 + p.2.1) * Real.sin α = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h3).resolve_left (by positivity)
  have f4 : α = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp f3
  obtain ⟨g1, g2, -⟩ := straightLatitude_spec hr hr'
  obtain ⟨hm1, hm2⟩ := straightLatitude_mem hr hr'
  rw [f4, Real.cos_zero, mul_one, mul_one, ← g1, ← g2] at h2
  have f5 : Real.sin (straightLatitude p - θ) = 0 := by
    rw [Real.sin_sub]
    refine (mul_eq_zero.mp (?_ : straightLength p * _ = 0)).resolve_left
      (straightLength_pos hr hr').ne'
    linear_combination h2
  have f6 : straightLatitude p - θ = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp f5
  rw [criticalPoint]
  exact Prod.ext rfl (Prod.ext (by change θ = _; linarith) f4)

/-- For small angles the phase is stationary in the directions only near the straight
path. -/
theorem exists_slope_radius {p₀ : FrontParam} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1)
    {B V : Set Direction} (hB : IsCompact B)
    (hBs : ∀ q ∈ B, |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1) (hV : IsOpen V)
    (hVc : criticalPoint p₀ ∈ V) :
    ∃ e : ℝ, 0 < e ∧ ∀ q ∈ B, |q.1| < e → longitudeSlope p₀ q = 0 → latitudeSlope p₀ q = 0 →
      q ∈ V := by
  have c1 : Continuous (longitudeSlope p₀) := by
    unfold longitudeSlope
    fun_prop
  have c2 : Continuous (latitudeSlope p₀) := by
    unfold latitudeSlope
    fun_prop
  have hF : Continuous fun z : Unit × Direction =>
      (z.2.1, longitudeSlope p₀ z.2, latitudeSlope p₀ z.2) :=
    (continuous_fst.comp continuous_snd).prodMk
      ((c1.comp continuous_snd).prodMk (c2.comp continuous_snd))
  obtain ⟨e, he, h1⟩ := exists_level_radius (p₀ := ()) hB hV hF fun q hq h => by
    have h2 : q.1 = 0 := congrArg Prod.fst h
    have h3 : longitudeSlope p₀ q = 0 := congrArg (fun t : ℝ × ℝ × ℝ => t.2.1) h
    have h4 : latitudeSlope p₀ q = 0 := congrArg (fun t : ℝ × ℝ × ℝ => t.2.2) h
    rw [eq_criticalPoint_of_slopes hr hr' h2 (hBs q hq).1 (hBs q hq).2 h3 h4]
    exact hVc
  refine ⟨e, he, fun q hq h2 h3 h4 => h1.self_of_nhds q hq ?_⟩
  simp only [h3, h4, Prod.norm_def, norm_zero, max_self, Real.norm_eq_abs]
  exact max_lt h2 he

/-- The amplitude of one order over broken lines and directions. -/
def orderAmplitude (κ : Direction → ℝ) (η : ℝ → ℝ) (H : DirectionParam × Direction → ℝ)
    (z : DirectionParam × Direction) : ℝ := η z.2.1 * (κ z.2 * (Real.cos z.2.2.1 * H z))

/-- The amplitude is smooth. -/
theorem contDiff_orderAmplitude {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) {H : DirectionParam × Direction → ℝ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (orderAmplitude κ η H) := by
  have h1 : ContDiff ℝ ∞ fun z : DirectionParam × Direction => z.2.1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun z : DirectionParam × Direction => z.2.2.1 := by fun_prop
  exact (hη.comp h1).mul ((hκ.comp contDiff_snd).mul ((Real.contDiff_cos.comp h2).mul hH))

/-- Decay of the integrals of one angular order over broken lines with small angles. -/
theorem exists_orderRapid {p₀ : FrontParam} {m₀ : ℝ × ℝ} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1)
    {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hs : ∀ q ∈ tsupport κ, |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1)
    {O : Set (DirectionParam × Direction)} (hO : IsOpen O)
    (hO0 : ((p₀, m₀), criticalPoint p₀) ∈ O) :
    ∃ e : ℝ, 0 < e ∧ ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo (-e) e →
      ∀ H : DirectionParam × Direction → ℝ, ContDiff ℝ ∞ H → (∀ z ∈ O, H z = 0) →
        ∀ σ : ℝ, σ ≠ 0 → OrderRapid (p₀, m₀) fun z μ K => ∫ q : Direction,
          wave K (linePhase (z, q)) * wave μ (σ * q.1) *
            ((orderAmplitude κ η H (z, q) : ℝ) : ℂ) := by
  have hsl : Continuous fun q : Direction => (((p₀, m₀) : DirectionParam), q) := by fun_prop
  obtain ⟨e, he, h1⟩ := exists_slope_radius hr hr' hc.isCompact hs (hO.preimage hsl) hO0
  refine ⟨e, he, fun η hη hηs H hH hH0 σ hσ => ?_⟩
  have := isAddHaarMeasure_direction
  have hψ : ContDiff ℝ ∞ fun z : DirectionParam × Direction => σ * z.2.1 := by fun_prop
  have hηc : IsClosed ((fun q : Direction => q.1) ⁻¹' tsupport η) :=
    (isClosed_tsupport η).preimage continuous_fst
  refine orderRapid_real (h := fun z : DirectionParam × Direction => σ * z.2.1) volume
    (hc.isCompact.inter_right hηc) contDiff_linePhase hψ (contDiff_orderAmplitude hκ hη hH)
      (fun z q hq => ?_) fun q hq => ?_
  · by_cases h2 : q ∈ tsupport κ
    · have h3 : η q.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => hq ⟨h2, h⟩
      simp only [orderAmplitude, h3, zero_mul]
    · simp only [orderAmplitude, image_eq_zero_of_notMem_tsupport h2, zero_mul, mul_zero]
  · obtain ⟨hq1, hq2⟩ := hq
    by_cases hqO : ((p₀, m₀), q) ∈ O
    · right
      filter_upwards [hO.mem_nhds hqO] with z hz
      rw [orderAmplitude, hH0 z hz, mul_zero, mul_zero, mul_zero, Pi.zero_apply]
    · left
      intro θ hθ
      obtain ⟨g1, g2⟩ := fderiv_linePhase (p₀, m₀) q
      have k (e : Direction) (d : ℝ) (hd : HasDerivAt (fun t : ℝ => σ * (q + t • e).1) d 0) :
          fderiv ℝ (fun z : DirectionParam × Direction => σ * z.2.1) ((p₀, m₀), q) (0, e) = d :=
        (hasDerivAt_line (hψ.differentiable (by simp) _) e).unique hd
      by_cases hθ0 : θ = 0
      · refine ⟨((1 : ℝ), (0 : ℝ), (0 : ℝ)), ?_⟩
        rw [k _ σ (by simpa using ((hasDerivAt_id (0 : ℝ)).const_add q.1).const_mul σ), hθ0]
        simpa using hσ
      · by_contra! hall
        refine hqO (h1 q hq1 (abs_lt.mpr (hηs hq2)) ?_ ?_)
        · have h3 := hall ((0 : ℝ), (0 : ℝ), (1 : ℝ))
          rw [k _ 0 (by simpa using hasDerivAt_const (0 : ℝ) (σ * q.1)), g1, mul_zero,
            add_zero] at h3
          exact (mul_eq_zero.mp h3).resolve_left hθ0
        · have h3 := hall ((0 : ℝ), (1 : ℝ), (0 : ℝ))
          rw [k _ 0 (by simpa using hasDerivAt_const (0 : ℝ) (σ * q.1)), g2, mul_zero,
            add_zero] at h3
          exact (mul_eq_zero.mp h3).resolve_left hθ0

end HearingTetrahedra.Wave.WedgeFrontPole
