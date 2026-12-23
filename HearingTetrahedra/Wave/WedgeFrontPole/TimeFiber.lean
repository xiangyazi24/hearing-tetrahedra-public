import HearingTetrahedra.Wave.WedgeFrontPole.OrderComparison
import HearingTetrahedra.Wave.WedgeFrontPole.OrderKernel

/-!
# From the time cutoff to the direction cutoff under the sum over the orders

The free kernel along the circular paths is an integral over the directions with a cutoff in
time. Under the sum over the angular orders, also at an optical azimuth, the cutoff in time may
be replaced by a cutoff in the directions.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- A cutoff in the angle of the broken line and in time. -/
def timeCut (χ σ : ℝ → ℝ) (z : DirectionParam × Direction) : ℝ := χ z.2.1 * σ (linePhase z)

/-- The cutoff in the angle and in time is smooth. -/
theorem contDiff_timeCut {χ σ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ (timeCut χ σ) :=
  (hχ.comp (contDiff_fst.comp contDiff_snd)).mul (hσ.comp contDiff_linePhase)

/-- The free kernel along the circular paths as an integral over the directions. -/
theorem cutWave_eq_fiber {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hs : ∀ q ∈ tsupport κ, |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1) {χ ρ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Icc (-1) 1) (hρ : ContDiff ℝ ∞ ρ)
    (h0 : tsupport ρ ⊆ Ioi 0) {z : DirectionParam} (hreg : TimeRegular κ χ ρ z.1) (K v : ℝ) :
    -(4 * Real.pi ^ 2) * cutWave ρ χ z.1 K v =
      fiberIntegral (tripleSlice κ (timeCut χ (deriv (deriv ρ))) (timeCut χ (deriv ρ))
        (fun q => -timeCut χ ρ q) z K) v := by
  have d1 : ContDiff ℝ ∞ (deriv ρ) := by simpa using hρ.iterate_deriv 1
  have d2 : ContDiff ℝ ∞ (deriv (deriv ρ)) := by simpa using d1.iterate_deriv 1
  obtain ⟨a, b⟩ := contDiff_tripleSlice hκ hc (contDiff_timeCut hχ d2) (contDiff_timeCut hχ d1)
    (contDiff_timeCut hχ hρ).neg z K
  have hline : Continuous fun w : ℝ × ℝ => (v, w) := by fun_prop
  have h1 : fiberIntegral (tripleSlice κ (timeCut χ (deriv (deriv ρ))) (timeCut χ (deriv ρ))
      (fun q => -timeCut χ ρ q) z K) v = ∫ θ : ℝ, ∫ α : ℝ, tripleSlice κ
        (timeCut χ (deriv (deriv ρ))) (timeCut χ (deriv ρ)) (fun q => -timeCut χ ρ q) z K
          (v, θ, α) :=
    integral_prod (fun w : ℝ × ℝ => tripleSlice κ (timeCut χ (deriv (deriv ρ)))
      (timeCut χ (deriv ρ)) (fun q => -timeCut χ ρ q) z K (v, w))
        ((a.continuous.comp hline).integrable_of_hasCompactSupport (hasCompactSupport_slice b v))
  have h2 (θ α : ℝ) : tripleSlice κ (timeCut χ (deriv (deriv ρ))) (timeCut χ (deriv ρ))
      (fun q => -timeCut χ ρ q) z K (v, θ, α) = (χ v : ℂ) * ((κ (v, θ, α) : ℂ) *
        ((Real.cos θ : ℂ) *
          deriv (deriv (WedgeFrontKernel.timeTest ρ K)) (directionPhase z.1 (v, θ, α)))) := by
    rw [deriv_deriv_timeTest hρ]
    simp only [tripleSlice, phaseSlice, timeCut, linePhase]
    push_cast
    ring
  rw [h1]
  simp only [h2, integral_const_mul]
  by_cases hv : v ∈ tsupport χ
  · rw [integral_directions_eq hreg hρ h0 hχs hs hv K, cutWave, circleWave]
    ring
  · rw [cutWave, image_eq_zero_of_notMem_tsupport hv, Complex.ofReal_zero, zero_mul, zero_mul,
      mul_zero]

/-- The sum over the orders is homogeneous. -/
theorem orderSum_const_mul (ν s : ℝ) (c : ℂ) (h : ℝ → ℂ) :
    orderSum ν s (fun v => c * h v) = c * orderSum ν s h := by
  have h1 (j : ℕ) : orderTerm ν s (fun v => c * h v) j = c * orderTerm ν s h j := by
    have h2 : ∫ v, (Real.cos (((j : ℝ) + 1) * ν * (s + v)) : ℂ) * (c * h v) =
        c * ∫ v, (Real.cos (((j : ℝ) + 1) * ν * (s + v)) : ℂ) * h v := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      beta_reduce
      ring
    rw [orderTerm, orderTerm, h2]
    ring
  simp only [orderSum, h1, integral_const_mul, tsum_mul_left]
  ring

/-- Near the direction of the straight path the cutoffs in time equal one. -/
theorem timeCut_near {χ ρ : ℝ → ℝ} {p₀ : FrontParam} (m₀ : ℝ × ℝ) (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) (hρ1 : ρ =ᶠ[𝓝 (straightLength p₀)] 1) (hχ1 : χ =ᶠ[𝓝 0] 1) :
    timeCut χ (deriv (deriv ρ)) =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0 ∧
      timeCut χ (deriv ρ) =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0 ∧
        timeCut χ ρ =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 1 := by
  have hl : Tendsto linePhase (𝓝 ((p₀, m₀), criticalPoint p₀)) (𝓝 (straightLength p₀)) := by
    have h1 := contDiff_linePhase.continuous.tendsto ((p₀, m₀), criticalPoint p₀)
    have h2 : linePhase ((p₀, m₀), criticalPoint p₀) = straightLength p₀ :=
      directionPhase_critical hr hr'
    rwa [h2] at h1
  have hv : Tendsto (fun z : DirectionParam × Direction => z.2.1)
      (𝓝 ((p₀, m₀), criticalPoint p₀)) (𝓝 0) := by
    have h1 : Continuous fun z : DirectionParam × Direction => z.2.1 := by fun_prop
    exact h1.tendsto ((p₀, m₀), criticalPoint p₀)
  have e1 : deriv ρ =ᶠ[𝓝 (straightLength p₀)] 0 := by
    filter_upwards [hρ1.eventuallyEq_nhds] with t ht
    rw [ht.deriv_eq]
    simp
  have e2 : deriv (deriv ρ) =ᶠ[𝓝 (straightLength p₀)] 0 := by
    filter_upwards [e1.eventuallyEq_nhds] with t ht
    rw [ht.deriv_eq]
    simp
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hl.eventually e2] with z hz
    rw [timeCut, hz, Pi.zero_apply, mul_zero, Pi.zero_apply]
  · filter_upwards [hl.eventually e1] with z hz
    rw [timeCut, hz, Pi.zero_apply, mul_zero, Pi.zero_apply]
  · filter_upwards [hl.eventually hρ1, hv.eventually hχ1] with z hz hz'
    rw [timeCut, hz, hz', Pi.one_apply, Pi.one_apply, mul_one, Pi.one_apply]

/-- The decay of the sum over the orders of the oscillations over the directions whose
amplitudes vanish near the direction of the straight path. -/
def OrdersDecay (ν : ℝ) (p₀ : FrontParam) (m₀ : ℝ × ℝ) (κ : Direction → ℝ) : Prop :=
  ∀ H₂ H₁ H₀ : DirectionParam × Direction → ℝ, ContDiff ℝ ∞ H₂ → ContDiff ℝ ∞ H₁ →
    ContDiff ℝ ∞ H₀ → H₂ =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0 →
      H₁ =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0 → H₀ =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0 →
        RapidNear (p₀, m₀) fun z K => orderSum ν z.1.2.2.2
          (fiberIntegral (tripleSlice κ H₂ H₁ H₀ z K))

/-- The sum over the orders of the free kernel along the circular paths agrees with the sum
of an integral over the directions with a direction cutoff. -/
theorem OrdersDecay.time_direction {ν : ℝ} (hν : 0 < ν) {p₀ : FrontParam} {m₀ : ℝ × ℝ}
    (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1) {κ : Direction → ℝ} (hdec : OrdersDecay ν p₀ m₀ κ)
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hs : ∀ q ∈ tsupport κ, |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1) {χ ρ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Icc (-1) 1) (hχ1 : χ =ᶠ[𝓝 0] 1)
    (hρ : ContDiff ℝ ∞ ρ) (h0 : tsupport ρ ⊆ Ioi 0) (hρ1 : ρ =ᶠ[𝓝 (straightLength p₀)] 1)
    (hκ1 : ∀ᶠ p in 𝓝 p₀, ∀ q ∈ directionBox, directionPhase p q ∈ tsupport ρ → κ q = 1)
    {B : DirectionParam × Direction → ℝ} (hB : ContDiff ℝ ∞ B)
    (hB1 : B =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 1) :
    RapidNear (p₀, m₀) fun z K => orderSum ν z.1.2.2.2 (cutWave ρ χ z.1 K) -
      ((K ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
        orderSum ν z.1.2.2.2 (fiberIntegral (phaseSlice κ B z K)) := by
  have hπ := Real.pi_gt_three
  have d1 : ContDiff ℝ ∞ (deriv ρ) := by simpa using hρ.iterate_deriv 1
  have d2 : ContDiff ℝ ∞ (deriv (deriv ρ)) := by simpa using d1.iterate_deriv 1
  have t2 := contDiff_timeCut hχ d2
  have t1 := contDiff_timeCut hχ d1
  have t0 := contDiff_timeCut hχ hρ
  obtain ⟨n2, n1, n0⟩ := timeCut_near m₀ hr hr' hρ1 hχ1
  have n0' : (fun q => B q - timeCut χ ρ q) =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0 := by
    filter_upwards [n0, hB1] with z hz hz'
    rw [hz, hz', sub_self, Pi.zero_apply]
  have h1 := hdec _ _ _ t2 t1 (hB.sub t0) n2 n1 n0'
  have k1 : ContinuousAt (fun p : FrontParam => p.1) p₀ := by fun_prop
  have k2 : ContinuousAt (fun p : FrontParam => p.2.1) p₀ := by fun_prop
  have hreg : ∀ᶠ p in 𝓝 p₀, TimeRegular κ χ ρ p ∧ 0 < p.1 ∧ 0 < p.2.1 := by
    filter_upwards [hκ1, k1.eventually_const_lt hr, k2.eventually_const_lt hr'] with p hp h2 h3
    refine ⟨⟨hp, fun v hv => lengthSquare_pos h2 h3 (Real.cos_pos_of_mem_Ioo ?_)⟩, h2, h3⟩
    have h4 := hχs hv
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have hfst : Tendsto (Prod.fst : DirectionParam → FrontParam) (𝓝 (p₀, m₀)) (𝓝 p₀) :=
    continuousAt_fst
  refine (h1.const_mul (-(1 / (4 * Real.pi ^ 2)))).congr ?_
  filter_upwards [hfst.eventually hreg] with z hz K _
  obtain ⟨hz1, hz2, hz3⟩ := hz
  obtain ⟨a, b⟩ := contDiff_cutWave hρ h0 hχ hχs hz2 hz3 K
  obtain ⟨a1, b1⟩ := contDiff_phaseSlice hκ hc hB z K
  obtain ⟨a2, b2⟩ := contDiff_fiberIntegral a1 b1
  obtain ⟨a3, b3⟩ := contDiff_tripleSlice hκ hc t2 t1 t0.neg z K
  have h9 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have e1 (v : ℝ) : fiberIntegral (tripleSlice κ (timeCut χ (deriv (deriv ρ)))
      (timeCut χ (deriv ρ)) (fun q => B q - timeCut χ ρ q) z K) v =
        -(4 * Real.pi ^ 2) * cutWave ρ χ z.1 K v +
          (K : ℂ) ^ 2 * fiberIntegral (phaseSlice κ B z K) v := by
    rw [cutWave_eq_fiber hκ hc hs hχ hχs hρ h0 hz1]
    have e2 : (K : ℂ) ^ 2 * fiberIntegral (phaseSlice κ B z K) v =
        fiberIntegral (fun q => (K : ℂ) ^ 2 * phaseSlice κ B z K q) v :=
      (integral_const_mul _ _).symm
    have a4 : Continuous fun q => (K : ℂ) ^ 2 * phaseSlice κ B z K q :=
      continuous_const.mul a1.continuous
    have b4 : HasCompactSupport fun q => (K : ℂ) ^ 2 * phaseSlice κ B z K q := b1.mul_left
    have e3 := fiberIntegral_add a3.continuous b3 a4 b4 v
    rw [e2]
    refine Eq.trans ?_ e3
    congr 1
    funext q
    simp only [tripleSlice, phaseSlice]
    push_cast
    ring
  have e3 : (fun v => cutWave ρ χ z.1 K v - ((K ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
      fiberIntegral (phaseSlice κ B z K) v) = fun v => -(1 / (4 * Real.pi ^ 2)) *
        fiberIntegral (tripleSlice κ (timeCut χ (deriv (deriv ρ))) (timeCut χ (deriv ρ))
          (fun q => B q - timeCut χ ρ q) z K) v := by
    funext v
    rw [e1]
    push_cast
    field_simp
    ring
  rw [← orderSum_const_mul, ← orderSum_const_mul, ← e3]
  exact (orderSum_sub a b (contDiff_const.mul a2) b2.mul_left hν _).symm

end HearingTetrahedra.Wave.WedgeFrontPole
