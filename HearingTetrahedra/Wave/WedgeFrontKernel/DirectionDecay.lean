import HearingTetrahedra.Wave.WedgeFrontKernel.DirectionGeometry

/-!
# Decay of the integrals over directions

An integral over broken lines and directions with the component as phase decays faster than
every power of the frequency if its amplitude vanishes near the direction of the straight path.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The parameters of a broken line together with the two azimuths relative to the
reference azimuths. -/
abbrev DirectionParam : Type := FrontParam × (ℝ × ℝ)

/-- The angle of the broken line, the latitude and the longitude. -/
abbrev Direction : Type := ℝ × ℝ × ℝ

/-- The phase of the integrals over directions. -/
def linePhase (z : DirectionParam × Direction) : ℝ := directionPhase z.1.1 z.2

/-- The phase depends smoothly on smooth coordinates. -/
theorem contDiff_directionPhase_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → FrontParam} {g : E → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun z => directionPhase (f z) (g z) := by
  have h := contDiff_directionPhase.comp (hf.prodMk hg)
  exact h

/-- The phase is smooth. -/
theorem contDiff_linePhase : ContDiff ℝ ∞ linePhase := by
  have h1 : ContDiff ℝ ∞ fun z : DirectionParam × Direction => z.1.1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun z : DirectionParam × Direction => z.2 := by fun_prop
  have h3 := contDiff_directionPhase_comp h1 h2
  unfold linePhase
  exact h3

/-- The angular density with a cutoff. -/
def cutDensity (ν : ℝ) (κ : Direction → ℝ) (p : FrontParam) (q : Direction) : ℝ :=
  κ q * (Real.cos q.2.1 * angularKernel ν (p.2.2.2 + q.1))

/-- The regular domain of the angular density. -/
def densityDomain (ν : ℝ) : Set (DirectionParam × Direction) :=
  {z | RegularAzimuth ν (z.1.1.2.2.2 + z.2.1)}

/-- The regular domain of the angular density is open. -/
theorem isOpen_densityDomain (ν : ℝ) : IsOpen (densityDomain ν) := by
  have h1 : Continuous fun z : DirectionParam × Direction => z.1.1.2.2.2 + z.2.1 := by fun_prop
  exact (isOpen_regularAzimuth ν).preimage h1

/-- The angular density with a cutoff is smooth on its regular domain. -/
theorem contDiffOn_cutDensity (ν : ℝ) {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ) :
    ContDiffOn ℝ ∞ (fun z : DirectionParam × Direction => cutDensity ν κ z.1.1 z.2)
      (densityDomain ν) := by
  have h1 : ContDiff ℝ ∞ fun z : DirectionParam × Direction => z.1.1.2.2.2 + z.2.1 := by fun_prop
  have h2 : ContDiffOn ℝ ∞ (fun z : DirectionParam × Direction =>
      angularKernel ν (z.1.1.2.2.2 + z.2.1)) (densityDomain ν) :=
    (contDiffOn_angularKernel ν).comp h1.contDiffOn fun _ hz => hz
  have h3 : ContDiff ℝ ∞ fun z : DirectionParam × Direction => Real.cos z.2.2.1 :=
    Real.contDiff_cos.comp (by fun_prop)
  have h4 : ContDiff ℝ ∞ fun z : DirectionParam × Direction => κ z.2 := hκ.comp contDiff_snd
  exact h4.contDiffOn.mul (h3.contDiffOn.mul h2)

/-- The angles near the straight path on which the cutoff may live. -/
def cutoffRegion (ν : ℝ) (p : FrontParam) : Set Direction :=
  {q | |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1 ∧ |q.2.2 - q.1| < 1 ∧
    RegularAzimuth ν (p.2.2.2 + q.1)}

/-- The complex form of a smooth real function. -/
theorem contDiffOn_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {s : Set E} (hf : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ ∞ (fun z => ((f z : ℝ) : ℂ)) s :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn hf

/-- On the region of the cutoff the phase is stationary only at the critical point. -/
theorem exists_line_derivative {ν : ℝ} {p₀ : FrontParam} (m₀ : ℝ × ℝ) (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) {q : Direction} (hq : q ∈ cutoffRegion ν p₀) (hq0 : q ≠ criticalPoint p₀) :
    ∃ e : Direction, fderiv ℝ linePhase ((p₀, m₀), q) (0, e) ≠ 0 := by
  obtain ⟨h1, h2, h3, -⟩ := hq
  obtain ⟨v, θ, α⟩ := q
  have h4 : DifferentiableAt ℝ linePhase ((p₀, m₀), (v, θ, α)) :=
    contDiff_linePhase.differentiable (by simp) _
  unfold linePhase at h4 ⊢
  exact exists_direction_derivative (P := DirectionParam) (m := Prod.fst) (x := (p₀, m₀))
    rfl hr hr' h4 h1 h2 h3 hq0

/-- Local decay of an oscillatory integral as rapid decay near a parameter. -/
theorem rapidNear_of_decay {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [μ.IsAddHaarMeasure] {p₀ : P} {L : Set Q} (hL : IsCompact L)
    {O : Set (P × Q)} (hO : IsOpen O) (hLO : ∀ q ∈ L, (p₀, q) ∈ O) {φ : P × Q → ℝ}
    {g : P × Q → ℝ} (hφ : ContDiff ℝ ∞ φ) (hg : ContDiffOn ℝ ∞ g O)
    (hs : ∀ p q, q ∉ L → g (p, q) = 0)
    (hn : ∀ q ∈ L, (∃ e : Q, fderiv ℝ φ (p₀, q) (0, e) ≠ 0) ∨ g =ᶠ[𝓝 (p₀, q)] 0) :
    RapidNear p₀ fun p K => ∫ q, wave K (φ (p, q)) * ((g (p, q) : ℝ) : ℂ) ∂μ := by
  have h := exists_real_decay (g := fun z => ((g z : ℝ) : ℂ)) μ hL hO hLO hφ.contDiffOn
    (contDiffOn_ofReal hg)
    (Eventually.of_forall fun p q hq => by rw [hs p q hq, Complex.ofReal_zero])
    fun q hq => (hn q hq).imp_right fun h0 => by
      filter_upwards [h0] with z hz
      rw [hz, Pi.zero_apply, Complex.ofReal_zero]
      rfl
  exact h

/-- The amplitude of an integral over directions. -/
def pieceDensity (ν : ℝ) (κ : Direction → ℝ) (H : DirectionParam × Direction → ℝ)
    (z : DirectionParam × Direction) : ℝ := cutDensity ν κ z.1.1 z.2 * H z

/-- The amplitude of an integral over directions is smooth. -/
theorem contDiffOn_pieceDensity (ν : ℝ) {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ)
    {H : DirectionParam × Direction → ℝ} (hH : ContDiff ℝ ∞ H) :
    ContDiffOn ℝ ∞ (pieceDensity ν κ H) (densityDomain ν) :=
  (contDiffOn_cutDensity ν hκ).mul hH.contDiffOn

/-- The amplitude vanishes off the support of the angle cutoff. -/
theorem pieceDensity_eq_zero {ν : ℝ} {κ : Direction → ℝ} (H : DirectionParam × Direction → ℝ)
    (z : DirectionParam) {q : Direction} (hq : q ∉ tsupport κ) : pieceDensity ν κ H (z, q) = 0 := by
  have h : κ q = 0 := image_eq_zero_of_notMem_tsupport hq
  simp only [pieceDensity, cutDensity, h, zero_mul]

/-- The amplitude vanishes near every stationary point in the support of the cutoff. -/
theorem piece_stationary {ν : ℝ} {p₀ : FrontParam} {m₀ : ℝ × ℝ} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) {κ : Direction → ℝ} {H : DirectionParam × Direction → ℝ}
    (h0 : H =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0) {q : Direction} (hq : q ∈ cutoffRegion ν p₀) :
    (∃ e : Direction, fderiv ℝ linePhase ((p₀, m₀), q) (0, e) ≠ 0) ∨
      pieceDensity ν κ H =ᶠ[𝓝 ((p₀, m₀), q)] 0 := by
  by_cases hq0 : q = criticalPoint p₀
  · right
    rw [hq0]
    refine h0.mono fun z hz => ?_
    rw [pieceDensity, hz, Pi.zero_apply, mul_zero]
  · exact Or.inl (exists_line_derivative m₀ hr hr' hq hq0)

/-- The region of the cutoff lies in the regular domain. -/
theorem mem_densityDomain {ν : ℝ} {p₀ : FrontParam} (m₀ : ℝ × ℝ) {q : Direction}
    (hq : q ∈ cutoffRegion ν p₀) : ((p₀, m₀), q) ∈ densityDomain ν := by
  obtain ⟨-, -, -, h⟩ := hq
  exact h

/-- Lebesgue measure on the angles is invariant under translations. -/
theorem isAddHaarMeasure_direction : (volume : Measure Direction).IsAddHaarMeasure := by
  have h : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- Decay of the integral of an amplitude over directions. -/
theorem rapidNear_pieceDensity {ν : ℝ} {p₀ : FrontParam} {m₀ : ℝ × ℝ} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hs : tsupport κ ⊆ cutoffRegion ν p₀) {H : DirectionParam × Direction → ℝ}
    (hH : ContDiff ℝ ∞ H) (h0 : H =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0) :
    RapidNear (p₀, m₀) fun z K => ∫ q, wave K (linePhase (z, q)) *
      ((pieceDensity ν κ H (z, q) : ℝ) : ℂ) := by
  have := isAddHaarMeasure_direction
  exact rapidNear_of_decay (φ := linePhase) (g := pieceDensity ν κ H) volume hc.isCompact
    (isOpen_densityDomain ν) (fun _ hq => mem_densityDomain m₀ (hs hq)) contDiff_linePhase
      (contDiffOn_pieceDensity ν hκ hH) (fun z _ hq => pieceDensity_eq_zero H z hq)
        (fun _ hq => piece_stationary hr hr' h0 (hs hq))

/-- Decay of an integral over directions whose amplitude vanishes near the straight path. -/
theorem rapidNear_piece {ν : ℝ} {p₀ : FrontParam} {m₀ : ℝ × ℝ} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hs : tsupport κ ⊆ cutoffRegion ν p₀) {H : DirectionParam × Direction → ℝ}
    (hH : ContDiff ℝ ∞ H) (h0 : H =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0) :
    RapidNear (p₀, m₀) fun z K => ∫ q, wave K (linePhase (z, q)) *
      ((cutDensity ν κ z.1 q * H (z, q) : ℝ) : ℂ) := by
  have h := rapidNear_pieceDensity (m₀ := m₀) hr hr' hκ hc hs hH h0
  simp only [pieceDensity] at h
  exact h

/-- The integral over directions with the time cutoff `σ` and the angle cutoff `χ`. -/
def timePiece (ν : ℝ) (κ : Direction → ℝ) (χ σ : ℝ → ℝ) (z : DirectionParam) (K : ℝ) : ℂ :=
  ∫ q, wave K (linePhase (z, q)) *
    ((cutDensity ν κ z.1 q * (χ q.1 * σ (linePhase (z, q))) : ℝ) : ℂ)

/-- The integral over directions with a cutoff `B` in the directions. -/
def directionPiece (ν : ℝ) (κ : Direction → ℝ) (B : DirectionParam × Direction → ℝ)
    (z : DirectionParam) (K : ℝ) : ℂ :=
  ∫ q, wave K (linePhase (z, q)) * ((cutDensity ν κ z.1 q * B (z, q) : ℝ) : ℂ)

/-- The integrands over directions are continuous with compact support for parameters near
`p₀`. -/
theorem eventually_integrable_piece {ν : ℝ} {p₀ : FrontParam} {m₀ : ℝ × ℝ}
    {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hs : tsupport κ ⊆ cutoffRegion ν p₀) :
    ∀ᶠ z in 𝓝 (p₀, m₀), ∀ (K : ℝ) (H : Direction → ℝ), Continuous H →
      Continuous (fun q => wave K (linePhase (z, q)) * ((cutDensity ν κ z.1 q * H q : ℝ) : ℂ)) ∧
      Integrable fun q => wave K (linePhase (z, q)) * ((cutDensity ν κ z.1 q * H q : ℝ) : ℂ) := by
  have h1 : ∀ᶠ z in 𝓝 (p₀, m₀), ∀ q ∈ tsupport κ, (z, q) ∈ densityDomain ν :=
    hc.isCompact.eventually_forall_of_forall_eventually fun q hq =>
      (isOpen_densityDomain ν).mem_nhds (hs hq).2.2.2
  filter_upwards [h1] with z hz K H hH
  have hd : Continuous fun q => cutDensity ν κ z.1 q := by
    refine continuous_iff_continuousAt.mpr fun q => ?_
    by_cases hq : q ∈ tsupport κ
    · have h2 := (contDiffOn_cutDensity ν hκ).continuousOn.continuousAt
        ((isOpen_densityDomain ν).mem_nhds (hz q hq))
      exact ContinuousAt.comp (f := fun q : Direction => (z, q)) h2
        (continuous_const.prodMk continuous_id).continuousAt
    · have h2 : (fun q => cutDensity ν κ z.1 q) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hq] with y hy
        rw [cutDensity, hy, Pi.zero_apply, zero_mul]
      exact continuousAt_const.congr h2.symm
  have hl : Continuous fun q => linePhase (z, q) :=
    contDiff_linePhase.continuous.comp (continuous_const.prodMk continuous_id)
  have h3 : Continuous fun q => wave K (linePhase (z, q)) *
      ((cutDensity ν κ z.1 q * H q : ℝ) : ℂ) :=
    ((contDiff_wave K).continuous.comp hl).mul (Complex.continuous_ofReal.comp (hd.mul hH))
  refine ⟨h3, h3.integrable_of_hasCompactSupport (HasCompactSupport.intro hc.isCompact
    fun q hq => ?_)⟩
  rw [cutDensity, image_eq_zero_of_notMem_tsupport hq, zero_mul, zero_mul, Complex.ofReal_zero,
    mul_zero]

/-- The integrals with a cutoff in time and with a cutoff in the directions agree up to a
rapidly decaying term. -/
theorem rapidNear_comparison {ν : ℝ} {p₀ : FrontParam} {m₀ : ℝ × ℝ} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hs : tsupport κ ⊆ cutoffRegion ν p₀) {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hχ : ContDiff ℝ ∞ χ) (hρ1 : ρ =ᶠ[𝓝 (straightLength p₀)] 1) (hχ1 : χ =ᶠ[𝓝 0] 1)
    {B : DirectionParam × Direction → ℝ} (hB : ContDiff ℝ ∞ B)
    (hB1 : B =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 1) :
    RapidNear (p₀, m₀) fun z K => timePiece ν κ χ (deriv (deriv ρ)) z K +
      2 * (Complex.I * K) * timePiece ν κ χ (deriv ρ) z K -
        (K : ℂ) ^ 2 * timePiece ν κ χ ρ z K + (K : ℂ) ^ 2 * directionPiece ν κ B z K := by
  have d1 : ContDiff ℝ ∞ (deriv ρ) := by simpa using hρ.iterate_deriv 1
  have d2 : ContDiff ℝ ∞ (deriv (deriv ρ)) := by simpa using d1.iterate_deriv 1
  have hX : ContDiff ℝ ∞ fun z : DirectionParam × Direction => χ z.2.1 :=
    hχ.comp (contDiff_fst.comp contDiff_snd)
  have hP (σ : ℝ → ℝ) (hσ : ContDiff ℝ ∞ σ) :
      ContDiff ℝ ∞ fun z : DirectionParam × Direction => χ z.2.1 * σ (linePhase z) :=
    hX.mul (hσ.comp contDiff_linePhase)
  -- Near the critical point both cutoffs are one.
  have hl : Tendsto linePhase (𝓝 ((p₀, m₀), criticalPoint p₀)) (𝓝 (straightLength p₀)) := by
    have h1 := contDiff_linePhase.continuous.tendsto ((p₀, m₀), criticalPoint p₀)
    have h2 : linePhase ((p₀, m₀), criticalPoint p₀) = straightLength p₀ :=
      directionPhase_critical hr hr'
    rwa [h2] at h1
  have hv : Tendsto (fun z : DirectionParam × Direction => z.2.1)
      (𝓝 ((p₀, m₀), criticalPoint p₀)) (𝓝 0) := by
    have h1 : Continuous fun z : DirectionParam × Direction => z.2.1 := by fun_prop
    exact h1.tendsto ((p₀, m₀), criticalPoint p₀)
  have e1 := hl.eventually hρ1.eventuallyEq_nhds
  have z1 : (fun z : DirectionParam × Direction => χ z.2.1 * deriv ρ (linePhase z))
      =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0 := by
    filter_upwards [e1] with z hz
    rw [hz.deriv_eq]
    simp
  have z2 : (fun z : DirectionParam × Direction => χ z.2.1 * deriv (deriv ρ) (linePhase z))
      =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0 := by
    filter_upwards [e1] with z hz
    have h1 : deriv ρ =ᶠ[𝓝 (linePhase z)] fun _ => 0 := by
      filter_upwards [hz.eventuallyEq_nhds] with t ht
      rw [ht.deriv_eq]
      simp
    rw [h1.deriv_eq]
    simp
  have z0 : (fun z : DirectionParam × Direction => B z - χ z.2.1 * ρ (linePhase z))
      =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0 := by
    filter_upwards [hl.eventually hρ1, hv.eventually hχ1, hB1] with z h1 h2 h3
    rw [h1, h2, h3]
    simp
  have a1 := rapidNear_piece hr hr' hκ hc hs (hP _ d1) z1
  have a2 := rapidNear_piece hr hr' hκ hc hs (hP _ d2) z2
  have a0 := rapidNear_piece hr hr' hκ hc hs (hB.sub (hP _ hρ)) z0
  have b1 := a1.mul_growth (c := fun K => 2 * (Complex.I * K)) (D := 2) (m := 1) fun K hK => by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hK.le, Complex.norm_ofNat, pow_one]
  have b0 := a0.mul_growth (c := fun K => (K : ℂ) ^ 2) (D := 1) (m := 2) fun K hK => by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hK.le, one_mul]
  refine ((a2.add b1).add b0).congr ?_
  filter_upwards [eventually_integrable_piece (m₀ := m₀) hκ hc hs] with z hz K _
  have hline : Continuous fun q : Direction => (z, q) := continuous_const.prodMk continuous_id
  have i1 := (hz K (fun q => B (z, q)) (hB.continuous.comp hline)).2
  have i2 := (hz K (fun q => χ q.1 * ρ (linePhase (z, q)))
    ((hP ρ hρ).continuous.comp hline)).2
  have h1 : ∫ q, wave K (linePhase (z, q)) * ((cutDensity ν κ z.1 q *
      (B (z, q) - χ q.1 * ρ (linePhase (z, q))) : ℝ) : ℂ) =
        directionPiece ν κ B z K - timePiece ν κ χ ρ z K := by
    rw [directionPiece, timePiece, ← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    beta_reduce
    push_cast
    ring
  rw [h1]
  simp only [timePiece]
  ring

end HearingTetrahedra.Wave.WedgeFrontKernel
