import HearingTetrahedra.Wave.WedgeFrontPole.NearOrders
import HearingTetrahedra.Wave.WedgeFrontPole.PoleSum

/-!
# Exchange of cutoffs under the sum over the angular orders

An integral over the directions whose amplitude vanishes near the direction of the straight path
is summed over the angular orders at an azimuth near an optical one. The sum decays faster than
every power of the frequency: for small angles of the broken line every order decays, and for
the other angles the sum is an integral against the regular angular kernel.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The oscillation over the directions with an angle cutoff and an amplitude. -/
def phaseSlice (κ : Direction → ℝ) (H : DirectionParam × Direction → ℝ) (z : DirectionParam)
    (K : ℝ) (q : Direction) : ℂ :=
  wave K (linePhase (z, q)) * ((κ q * (Real.cos q.2.1 * H (z, q)) : ℝ) : ℂ)

/-- The oscillation with an amplitude of second order in the frequency. -/
def tripleSlice (κ : Direction → ℝ) (H₂ H₁ H₀ : DirectionParam × Direction → ℝ)
    (z : DirectionParam) (K : ℝ) (q : Direction) : ℂ :=
  phaseSlice κ H₂ z K q + 2 * (Complex.I * K) * phaseSlice κ H₁ z K q +
    (K : ℂ) ^ 2 * phaseSlice κ H₀ z K q

/-- The oscillation over the directions is smooth with compact support. -/
theorem contDiff_phaseSlice {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    {H : DirectionParam × Direction → ℝ} (hH : ContDiff ℝ ∞ H) (z : DirectionParam) (K : ℝ) :
    ContDiff ℝ ∞ (phaseSlice κ H z K) ∧ HasCompactSupport (phaseSlice κ H z K) := by
  have h1 : ContDiff ℝ ∞ fun q : Direction => (z, q) := contDiff_const.prodMk contDiff_id
  have h2 : ContDiff ℝ ∞ fun q : Direction => q.2.1 := by fun_prop
  constructor
  · exact ((contDiff_wave K).comp (contDiff_linePhase.comp h1)).mul
      (Complex.ofRealCLM.contDiff.comp (hκ.mul ((Real.contDiff_cos.comp h2).mul (hH.comp h1))))
  · refine HasCompactSupport.intro hc.isCompact fun q hq => ?_
    rw [phaseSlice, image_eq_zero_of_notMem_tsupport hq, zero_mul, Complex.ofReal_zero, mul_zero]

/-- The oscillation with an amplitude of second order is smooth with compact support. -/
theorem contDiff_tripleSlice {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    {H₂ H₁ H₀ : DirectionParam × Direction → ℝ} (h2 : ContDiff ℝ ∞ H₂) (h1 : ContDiff ℝ ∞ H₁)
    (h0 : ContDiff ℝ ∞ H₀) (z : DirectionParam) (K : ℝ) :
    ContDiff ℝ ∞ (tripleSlice κ H₂ H₁ H₀ z K) ∧
      HasCompactSupport (tripleSlice κ H₂ H₁ H₀ z K) := by
  obtain ⟨a2, b2⟩ := contDiff_phaseSlice hκ hc h2 z K
  obtain ⟨a1, b1⟩ := contDiff_phaseSlice hκ hc h1 z K
  obtain ⟨a0, b0⟩ := contDiff_phaseSlice hκ hc h0 z K
  exact ⟨(a2.add (contDiff_const.mul a1)).add (contDiff_const.mul a0),
    (b2.add b1.mul_left).add b0.mul_left⟩

/-- The integral of the oscillation against a weight in the angle. -/
theorem integral_mul_triple {κ : Direction → ℝ} {H₂ H₁ H₀ : DirectionParam × Direction → ℝ}
    {z : DirectionParam} {K : ℝ} {w : Direction → ℂ}
    (i2 : Integrable fun q => w q * phaseSlice κ H₂ z K q)
    (i1 : Integrable fun q => w q * phaseSlice κ H₁ z K q)
    (i0 : Integrable fun q => w q * phaseSlice κ H₀ z K q) :
    ∫ q, w q * tripleSlice κ H₂ H₁ H₀ z K q = (∫ q, w q * phaseSlice κ H₂ z K q) +
      (2 * (Complex.I * K) * (∫ q, w q * phaseSlice κ H₁ z K q) +
        (K : ℂ) ^ 2 * ∫ q, w q * phaseSlice κ H₀ z K q) := by
  have h := integral_combination i2 i1 i0 (2 * (Complex.I * K)) (-(K : ℂ) ^ 2)
  rw [neg_mul, sub_neg_eq_add, add_assoc] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  beta_reduce
  rw [tripleSlice]
  ring

/-- The coefficients of the amplitude have polynomial growth. -/
theorem norm_coefficients {K : ℝ} (hK : 0 < K) :
    ‖2 * (Complex.I * (K : ℂ))‖ ≤ 2 * K ^ 1 ∧ ‖(K : ℂ) ^ 2‖ ≤ 1 * K ^ 2 := by
  constructor
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hK.le, Complex.norm_ofNat, pow_one]
  · rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hK.le, one_mul]

/-- If every order of an integral over the directions decays rapidly, so does the sum. -/
theorem rapidNear_orderSum_of_orders {ν : ℝ} (hν : 0 < ν) {z₀ : DirectionParam}
    {G : DirectionParam → ℝ → Direction → ℂ} (hG : ∀ z K, Continuous (G z K))
    (hc : ∀ z K, HasCompactSupport (G z K))
    (h : ∀ σ : ℝ, σ ≠ 0 → OrderRapid z₀ fun z μ K => ∫ q, wave μ (σ * q.1) * G z K q) :
    RapidNear z₀ fun z K => orderSum ν z.1.2.2.2 (fiberIntegral (G z K)) := by
  have hn (μ : ℝ) : ‖phaseExp μ (-Real.pi)‖ = 1 := by
    rw [← Complex.ofReal_neg, phaseExp_ofReal, RowEvaluation.norm_wave]
  have hb (s : DirectionParam → ℝ) (z : DirectionParam) (j : ℕ) :
      ‖phaseExp (((j : ℝ) + 1) * ν) (-Real.pi) / 2 * wave (((j : ℝ) + 1) * ν) (s z)‖ ≤ 1 := by
    rw [norm_mul, norm_div, hn, RowEvaluation.norm_wave, Complex.norm_ofNat]
    norm_num
  obtain ⟨s1, r1⟩ := (h 1 one_ne_zero).tsum hν zero_le_one (hb fun z => z.1.2.2.2)
  obtain ⟨s2, r2⟩ := (h (-1) (neg_ne_zero.mpr one_ne_zero)).tsum hν zero_le_one
    (hb fun z => -z.1.2.2.2)
  have r0 := (h 1 one_ne_zero).zero_order
  refine (((r0.const_mul (1 / 2)).add (r1.add r2)).const_mul ((ν / Real.pi : ℝ) : ℂ)).congr ?_
  filter_upwards [s1, s2] with z z1 z2 K hK
  have e1 (j : ℕ) : orderTerm ν z.1.2.2.2 (fiberIntegral (G z K)) j =
      phaseExp (((j : ℝ) + 1) * ν) (-Real.pi) / 2 * wave (((j : ℝ) + 1) * ν) z.1.2.2.2 *
        (∫ q, wave (((j : ℝ) + 1) * ν) (1 * q.1) * G z K q) +
          phaseExp (((j : ℝ) + 1) * ν) (-Real.pi) / 2 * wave (((j : ℝ) + 1) * ν) (-z.1.2.2.2) *
            ∫ q, wave (((j : ℝ) + 1) * ν) (-1 * q.1) * G z K q := by
    rw [orderTerm_fiber (hG z K) (hc z K)]
    ring
  have e0 : ∫ q, wave 0 (1 * q.1) * G z K q = ∫ q, G z K q := by
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp [wave]
  rw [orderSum, integral_fiber (hG z K) (hc z K), e0]
  simp only [e1]
  rw [(z1 K hK).tsum_add (z2 K hK)]

/-- The angles near the straight path on which the cutoff may live at an optical azimuth. -/
def opticalRegion (e : ℝ) : Set Direction :=
  {q | |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1 ∧ |q.2.2 - q.1| < 1 ∧ |q.1| < e}

/-- Decay of the sum over the orders for small angles of the broken line. -/
theorem exists_near_decay {ν : ℝ} (hν : 0 < ν) {p₀ : FrontParam} {m₀ : ℝ × ℝ} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    {e₀ : ℝ} (hs : tsupport κ ⊆ opticalRegion e₀) {H₂ H₁ H₀ : DirectionParam × Direction → ℝ}
    (h2 : ContDiff ℝ ∞ H₂) (h1 : ContDiff ℝ ∞ H₁) (h0 : ContDiff ℝ ∞ H₀)
    (z2 : H₂ =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0) (z1 : H₁ =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0)
    (z0 : H₀ =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo (-e) e →
      RapidNear (p₀, m₀) fun z K => orderSum ν z.1.2.2.2
        (fiberIntegral (tripleSlice (fun q => η q.1 * κ q) H₂ H₁ H₀ z K)) := by
  obtain ⟨O, hO1, hO, hO0⟩ := eventually_nhds_iff.mp (z2.and (z1.and z0))
  obtain ⟨e, he, h⟩ := exists_orderRapid (m₀ := m₀) hr hr' hκ hc
    (fun q hq => ⟨(hs hq).1, (hs hq).2.1⟩) hO hO0
  refine ⟨e, he, fun η hη hηs => ?_⟩
  have hκ1 : ContDiff ℝ ∞ fun q : Direction => η q.1 * κ q := (hη.comp contDiff_fst).mul hκ
  have hc1 : HasCompactSupport fun q : Direction => η q.1 * κ q := hc.mul_left
  refine rapidNear_orderSum_of_orders hν
    (fun z K => (contDiff_tripleSlice hκ1 hc1 h2 h1 h0 z K).1.continuous)
    (fun z K => (contDiff_tripleSlice hκ1 hc1 h2 h1 h0 z K).2) fun σ hσ => ?_
  have r2 := h η hη hηs H₂ h2 (fun z hz => (hO1 z hz).1) σ hσ
  have r1 := (h η hη hηs H₁ h1 (fun z hz => (hO1 z hz).2.1) σ hσ).mul_growth
    (c := fun _ _ K => 2 * (Complex.I * K)) fun _ _ _ K hK => (norm_coefficients hK).1
  have r0 := (h η hη hηs H₀ h0 (fun z hz => (hO1 z hz).2.2) σ hσ).mul_growth
    (c := fun _ _ K => (K : ℂ) ^ 2) fun _ _ _ K hK => (norm_coefficients hK).2
  refine (r2.add (r1.add r0)).congr (Eventually.of_forall fun z μ _ K _ => ?_)
  have hw : Continuous fun q : Direction => wave μ (σ * q.1) := by
    have h3 : Continuous fun q : Direction => σ * q.1 := by fun_prop
    exact (contDiff_wave μ).continuous.comp h3
  have hi {H : DirectionParam × Direction → ℝ} (hH : ContDiff ℝ ∞ H) :
      Integrable fun q : Direction =>
        wave μ (σ * q.1) * phaseSlice (fun q => η q.1 * κ q) H z K q := by
    obtain ⟨a, b⟩ := contDiff_phaseSlice hκ1 hc1 hH z K
    exact (hw.mul a.continuous).integrable_of_hasCompactSupport b.mul_left
  have hq (H : DirectionParam × Direction → ℝ) :
      ∫ q : Direction, wave μ (σ * q.1) * phaseSlice (fun q => η q.1 * κ q) H z K q =
        ∫ q : Direction, wave K (linePhase (z, q)) * wave μ (σ * q.1) *
          ((orderAmplitude κ η H (z, q) : ℝ) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    beta_reduce
    rw [phaseSlice, orderAmplitude]
    push_cast
    ring
  rw [integral_mul_triple (w := fun q : Direction => wave μ (σ * q.1)) (hi h2) (hi h1) (hi h0),
    hq, hq, hq]

/-- The support of an integral over the directions in the angle. -/
theorem fiber_triple_eq_zero {κ : Direction → ℝ} {H₂ H₁ H₀ : DirectionParam × Direction → ℝ}
    {z : DirectionParam} {K v : ℝ} (h : ∀ w : ℝ × ℝ, κ (v, w) = 0) :
    fiberIntegral (tripleSlice κ H₂ H₁ H₀ z K) v = 0 := by
  have h1 (w : ℝ × ℝ) : tripleSlice κ H₂ H₁ H₀ z K (v, w) = 0 := by
    simp only [tripleSlice, phaseSlice, h, zero_mul, Complex.ofReal_zero, mul_zero, add_zero]
  simp only [fiberIntegral, h1, integral_zero]

/-- Decay of the sum over the orders for angles away from the optical one. -/
theorem rapidNear_far {ν : ℝ} (hν : 0 < ν) (hsin : Real.sin (Real.pi * ν) ≠ 0) {p₀ : FrontParam}
    {m₀ : ℝ × ℝ} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1) {ℓ e₀ : ℝ} (he₀ : e₀ < ℓ)
    (hopt : IsolatedOptical ν p₀.2.2.2 ℓ) {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (hs : tsupport κ ⊆ opticalRegion e₀) {e₁ : ℝ} (he₁ : 0 < e₁)
    (hκ0 : ∀ q : Direction, |q.1| < e₁ → κ q = 0) {H₂ H₁ H₀ : DirectionParam × Direction → ℝ}
    (h2 : ContDiff ℝ ∞ H₂) (h1 : ContDiff ℝ ∞ H₁) (h0 : ContDiff ℝ ∞ H₀)
    (z2 : H₂ =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0) (z1 : H₁ =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0)
    (z0 : H₀ =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0) :
    RapidNear (p₀, m₀) fun z K => orderSum ν z.1.2.2.2
      (fiberIntegral (tripleSlice κ H₂ H₁ H₀ z K)) := by
  have hreg : tsupport κ ⊆ cutoffRegion ν p₀ := fun q hq => by
    obtain ⟨a1, a2, a3, a4⟩ := hs hq
    refine ⟨a1, a2, a3, hopt.regular q.1 (fun h => ?_) (a4.le.trans he₀.le)⟩
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hq
    have c1 : Continuous fun q : Direction => |q.1| := by fun_prop
    have h3 : |q.1| < e₁ := by rwa [h, abs_zero]
    filter_upwards [c1.continuousAt.eventually_lt_const h3] with y hy using hκ0 y hy
  have r2 := rapidNear_piece (m₀ := m₀) hr hr' hκ hc hreg h2 z2
  have r1 := (rapidNear_piece (m₀ := m₀) hr hr' hκ hc hreg h1 z1).mul_growth
    (c := fun K => 2 * (Complex.I * K)) fun K hK => (norm_coefficients hK).1
  have r0 := (rapidNear_piece (m₀ := m₀) hr hr' hκ hc hreg h0 z0).mul_growth
    (c := fun K => (K : ℂ) ^ 2) fun K hK => (norm_coefficients hK).2
  refine ((r2.add (r1.add r0)).const_mul Complex.I).congr ?_
  have c2 : Continuous fun z : DirectionParam => |p₀.2.2.2 - z.1.2.2.2| := by fun_prop
  have k1 : ∀ᶠ z : DirectionParam in 𝓝 (p₀, m₀), |p₀.2.2.2 - z.1.2.2.2| < min e₁ (ℓ - e₀) :=
    c2.continuousAt.eventually_lt_const (by
      simp only [sub_self, abs_zero]
      exact lt_min he₁ (by linarith))
  filter_upwards [k1, eventually_integrable_piece (m₀ := m₀) hκ hc hreg] with z hz hzi K _
  obtain ⟨a, b⟩ := contDiff_tripleSlice hκ hc h2 h1 h0 z K
  obtain ⟨a', b'⟩ := contDiff_fiberIntegral a b
  have hz1 := hz.trans_le (min_le_left _ _)
  have hz2 := hz.trans_le (min_le_right _ _)
  have c3 : Continuous fun v : ℝ => |v| := by fun_prop
  rw [hopt.orderSum_regular hν hsin z.1.2.2.2 a' b' (fun q hq => ?_) ?_]
  · have hline : Continuous fun q : Direction => (z, q) := continuous_const.prodMk continuous_id
    have hslice (H : DirectionParam × Direction → ℝ) (q : Direction) :
        (angularKernel ν (z.1.2.2.2 + q.1) : ℂ) * phaseSlice κ H z K q =
          wave K (linePhase (z, q)) * ((cutDensity ν κ z.1 q * H (z, q) : ℝ) : ℂ) := by
      rw [phaseSlice, cutDensity]
      push_cast
      ring
    have hi {H : DirectionParam × Direction → ℝ} (hH : ContDiff ℝ ∞ H) : Integrable fun q =>
        (angularKernel ν (z.1.2.2.2 + q.1) : ℂ) * phaseSlice κ H z K q := by
      simp only [hslice]
      exact (hzi K (fun q => H (z, q)) (hH.continuous.comp hline)).2
    have ht : Integrable fun q : Direction =>
        (angularKernel ν (z.1.2.2.2 + q.1) : ℂ) * tripleSlice κ H₂ H₁ H₀ z K q := by
      have h3 := ((hi h2).add ((hi h1).const_mul (2 * (Complex.I * K)))).add
        ((hi h0).const_mul ((K : ℂ) ^ 2))
      refine h3.congr (ae_of_all _ fun q => ?_)
      simp only [Pi.add_apply]
      rw [tripleSlice]
      ring
    rw [integral_const_mul, integral_mul_fiber
      (w := fun v => (angularKernel ν (z.1.2.2.2 + v) : ℂ)) ht,
      integral_mul_triple (w := fun q : Direction => (angularKernel ν (z.1.2.2.2 + q.1) : ℂ))
        (hi h2) (hi h1) (hi h0)]
    simp only [hslice]
  · filter_upwards [c3.continuousAt.eventually_lt_const hz1] with v hv
    exact fiber_triple_eq_zero fun w => hκ0 (v, w) hv
  · refine fiber_triple_eq_zero fun w => image_eq_zero_of_notMem_tsupport fun h => ?_
    have h3 : |p₀.2.2.2 - z.1.2.2.2 + q| < e₀ := (hs h).2.2.2
    have h4 := abs_sub_abs_le_abs_sub q (-(p₀.2.2.2 - z.1.2.2.2))
    rw [abs_neg, sub_neg_eq_add, add_comm q] at h4
    linarith

/-- The exchange of cutoffs under the sum over the angular orders. -/
theorem rapidNear_orderSum {ν : ℝ} (hν : 0 < ν) (hsin : Real.sin (Real.pi * ν) ≠ 0)
    {p₀ : FrontParam} {m₀ : ℝ × ℝ} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1) {ℓ e₀ : ℝ} (he₀ : e₀ < ℓ)
    (hopt : IsolatedOptical ν p₀.2.2.2 ℓ) {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (hs : tsupport κ ⊆ opticalRegion e₀)
    {H₂ H₁ H₀ : DirectionParam × Direction → ℝ} (h2 : ContDiff ℝ ∞ H₂) (h1 : ContDiff ℝ ∞ H₁)
    (h0 : ContDiff ℝ ∞ H₀) (z2 : H₂ =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0)
    (z1 : H₁ =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0)
    (z0 : H₀ =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 0) :
    RapidNear (p₀, m₀) fun z K => orderSum ν z.1.2.2.2
      (fiberIntegral (tripleSlice κ H₂ H₁ H₀ z K)) := by
  obtain ⟨e, he, hnear⟩ := exists_near_decay (m₀ := m₀) hν hr hr' hκ hc hs h2 h1 h0 z2 z1 z0
  let η : ContDiffBump (0 : ℝ) := ⟨e / 4, e / 2, by linarith, by linarith⟩
  have hηs : tsupport η ⊆ Ioo (-e) e := by
    rw [η.tsupport_eq]
    intro v hv
    rw [mem_closedBall_zero_iff] at hv
    have h3 : |v| ≤ e / 2 := hv
    exact abs_lt.mp (by linarith)
  let κ₂ : Direction → ℝ := fun q => (1 - η q.1) * κ q
  have hη1 : ContDiff ℝ ∞ fun q : Direction => η q.1 := η.contDiff.comp contDiff_fst
  have hκ1 : ContDiff ℝ ∞ fun q : Direction => η q.1 * κ q := hη1.mul hκ
  have hc1 : HasCompactSupport fun q : Direction => η q.1 * κ q := hc.mul_left
  have hκ2 : ContDiff ℝ ∞ κ₂ := (contDiff_const.sub hη1).mul hκ
  have hc2 : HasCompactSupport κ₂ := hc.mul_left
  have hs2 : tsupport κ₂ ⊆ tsupport κ := tsupport_mul_subset_right
  have hfar := rapidNear_far (m₀ := m₀) hν hsin hr hr' he₀ hopt hκ2 hc2 (hs2.trans hs)
    (by linarith : 0 < e / 4) (fun q hq => by
      have h3 : η q.1 = 1 := η.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff]
        exact hq.le)
      simp only [κ₂, h3, sub_self, zero_mul]) h2 h1 h0 z2 z1 z0
  refine ((hnear η η.contDiff hηs).add hfar).congr (Eventually.of_forall fun z K _ => ?_)
  obtain ⟨a, b⟩ := contDiff_tripleSlice hκ hc h2 h1 h0 z K
  obtain ⟨a1, b1⟩ := contDiff_tripleSlice hκ1 hc1 h2 h1 h0 z K
  obtain ⟨a2, b2⟩ := contDiff_tripleSlice hκ2 hc2 h2 h1 h0 z K
  obtain ⟨f, g⟩ := contDiff_fiberIntegral a b
  obtain ⟨f2, g2⟩ := contDiff_fiberIntegral a2 b2
  have e1 : fiberIntegral (tripleSlice (fun q => η q.1 * κ q) H₂ H₁ H₀ z K) = fun v =>
      fiberIntegral (tripleSlice κ H₂ H₁ H₀ z K) v -
        fiberIntegral (tripleSlice κ₂ H₂ H₁ H₀ z K) v := by
    funext v
    rw [eq_sub_iff_add_eq, ← fiberIntegral_add a1.continuous b1 a2.continuous b2]
    congr 1
    funext q
    simp only [tripleSlice, phaseSlice, κ₂]
    push_cast
    ring
  rw [e1, orderSum_sub f g f2 g2 hν]
  ring

end HearingTetrahedra.Wave.WedgeFrontPole
