import HearingTetrahedra.Wave.WedgeFrontPole.TimeFiber

/-!
# The sum over the angular orders at a regular azimuth

If all azimuths on the support of a function are regular, the sum over the angular orders is the
integral against the angular kernel. The exchange of cutoffs for the sheet that is not optical
follows from the decay over broken lines and directions.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The means over the angular orders are bounded at a positive distance from the optical
azimuths. -/
theorem norm_abelDensity_le {ν a c y : ℝ} (hν : 0 < ν) (ha : 0 ≤ a) (ha1 : a < 1) (hc : 0 < c)
    (h1 : c ≤ 1 - Real.cos (ν * (y - Real.pi))) (h2 : c ≤ 1 - Real.cos (ν * (y + Real.pi))) :
    ‖abelDensity ν a y‖ ≤ ν / (2 * Real.pi) * (1 + 12 / c) := by
  have hπ := Real.pi_pos
  have n0 (x : ℝ) : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have p (x : ℝ) (hx : c ≤ 1 - Real.cos x) : |poissonHalf a x| ≤ 1 / 2 + 4 / c := by
    rw [poissonHalf_eq ha ha1]
    refine (abs_add_le _ _).trans (add_le_add (by norm_num) (abs_cosSum_le ha ha1.le hc hx))
  have s (x : ℝ) (hx : c ≤ 1 - Real.cos x) : |sinSum a x| ≤ 2 / c :=
    (abs_sinSum_le ha hc hx).trans (mul_le_of_le_one_right (by positivity) ha1.le)
  rw [abelDensity, norm_mul, n0, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, n0, n0]
  have k1 := (abs_add_le (poissonHalf a (ν * (y - Real.pi)))
    (poissonHalf a (ν * (y + Real.pi)))).trans (add_le_add (p _ h1) (p _ h2))
  have k2 := (abs_sub (sinSum a (ν * (y - Real.pi)))
    (sinSum a (ν * (y + Real.pi)))).trans (add_le_add (s _ h1) (s _ h2))
  have k3 : 1 + 12 / c = 1 / 2 + 4 / c + (1 / 2 + 4 / c) + (2 / c + 2 / c) := by ring
  rw [k3]
  exact add_le_add k1 k2

/-- The sum over the angular orders of a function supported on regular azimuths. -/
theorem orderSum_of_regular {ν : ℝ} (hν : 0 < ν) (s : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hreg : ∀ v ∈ tsupport f, RegularAzimuth ν (s + v)) :
    orderSum ν s f = ∫ v, Complex.I * ((angularKernel ν (s + v) : ℂ) * f v) := by
  let g : ℝ → ℝ := fun v =>
    min (1 - Real.cos (ν * (s + v - Real.pi))) (1 - Real.cos (ν * (s + v + Real.pi)))
  have hg : Continuous g := by fun_prop
  have hg0 : ∀ v ∈ tsupport f, 0 < g v := fun v hv => by
    obtain ⟨h1, h2⟩ := (hreg v hv).one_sub_cos_pos
    have e1 : Real.cos (ν * (s + v - Real.pi)) = Real.cos (ν * (Real.pi - (s + v))) := by
      rw [← Real.cos_neg]
      congr 1
      ring
    refine lt_min ?_ ?_
    · rwa [e1]
    · rwa [add_comm (s + v)]
  obtain ⟨c, hc0, hgc⟩ := hc.isCompact.exists_forall_le' hg.continuousOn hg0
  have hev : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a ∧ a < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)).and self_mem_nhdsWithin
  refine tendsto_nhds_unique (tendsto_abel_mean hν s hf hc) ?_
  have hl : Continuous fun v : ℝ => s + v := by fun_prop
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v => ν / (2 * Real.pi) * (1 + 12 / c) * ‖f v‖) ?_ ?_ ?_ ?_
  · filter_upwards [hev] with a ha
    exact (((continuous_abelDensity ha.1 ha.2 ν).comp hl).mul hf.continuous).aestronglyMeasurable
  · filter_upwards [hev] with a ha
    refine ae_of_all _ fun v => ?_
    rw [norm_mul]
    by_cases hv : v ∈ tsupport f
    · have h1 := hgc v hv
      exact mul_le_mul_of_nonneg_right (norm_abelDensity_le hν ha.1.le ha.2 hc0
        (h1.trans (min_le_left _ _)) (h1.trans (min_le_right _ _))) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hv, norm_zero, mul_zero, mul_zero]
  · exact ((hf.continuous.integrable_of_hasCompactSupport hc).norm).const_mul _
  · refine ae_of_all _ fun v => ?_
    by_cases hv : v ∈ tsupport f
    · rw [← mul_assoc]
      exact (tendsto_abelDensity (hreg v hv)).mul_const (f v)
    · simp only [image_eq_zero_of_notMem_tsupport hv, mul_zero]
      exact tendsto_const_nhds

/-- Near the reference parameters the sum over the orders of an integral over the
directions is an integral against the angular kernel. -/
theorem eventually_orderSum_fiber {ν : ℝ} (hν : 0 < ν) {p₀ : FrontParam} (m₀ : ℝ × ℝ)
    {κ : Direction → ℝ} (hc : HasCompactSupport κ) (hs : tsupport κ ⊆ cutoffRegion ν p₀) :
    ∀ᶠ z in 𝓝 ((p₀, m₀) : DirectionParam), ∀ G : Direction → ℂ, ContDiff ℝ ∞ G →
      (∀ q, κ q = 0 → G q = 0) →
      (Integrable fun q : Direction => (angularKernel ν (z.1.2.2.2 + q.1) : ℂ) * G q) →
        orderSum ν z.1.2.2.2 (fiberIntegral G) =
          Complex.I * ∫ q : Direction, (angularKernel ν (z.1.2.2.2 + q.1) : ℂ) * G q := by
  have c1 : Continuous fun y : DirectionParam × Direction => y.1.1.2.2.2 + y.2.1 := by fun_prop
  have h1 : ∀ᶠ z in 𝓝 ((p₀, m₀) : DirectionParam), ∀ q ∈ tsupport κ,
      RegularAzimuth ν (z.1.2.2.2 + q.1) :=
    hc.isCompact.eventually_forall_of_forall_eventually fun q hq =>
      ((isOpen_regularAzimuth ν).preimage c1).mem_nhds (hs hq).2.2.2
  filter_upwards [h1] with z hz G hG hG0 hi
  have hGt : tsupport G ⊆ tsupport κ := closure_mono fun q hq h => hq (hG0 q h)
  have hGc : HasCompactSupport G := hc.of_isClosed_subset (isClosed_tsupport G) hGt
  obtain ⟨a, b⟩ := contDiff_fiberIntegral hG hGc
  have h2 : tsupport (fiberIntegral G) ⊆ (fun q : Direction => q.1) '' tsupport κ := by
    refine closure_minimal (fun v hv => ?_) (hc.isCompact.image continuous_fst).isClosed
    by_contra h
    refine hv ?_
    have h3 (w : ℝ × ℝ) : G (v, w) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' => h ⟨_, hGt h', rfl⟩
    simp only [fiberIntegral, h3, integral_zero]
  rw [orderSum_of_regular hν _ a b fun v hv => ?_, integral_const_mul,
    integral_mul_fiber (w := fun v => (angularKernel ν (z.1.2.2.2 + v) : ℂ)) hi]
  obtain ⟨q, hq, rfl⟩ := h2 hv
  exact hz q hq

/-- The product of the oscillation over the directions with the angular kernel. -/
theorem kernel_mul_phaseSlice (ν : ℝ) (κ : Direction → ℝ) (H : DirectionParam × Direction → ℝ)
    (z : DirectionParam) (K : ℝ) (q : Direction) :
    (angularKernel ν (z.1.2.2.2 + q.1) : ℂ) * phaseSlice κ H z K q =
      wave K (linePhase (z, q)) * ((cutDensity ν κ z.1 q * H (z, q) : ℝ) : ℂ) := by
  rw [phaseSlice, cutDensity]
  push_cast
  ring

/-- The exchange of cutoffs under the sum over the angular orders at regular azimuths. -/
theorem ordersDecay_regular {ν : ℝ} (hν : 0 < ν) {p₀ : FrontParam} {m₀ : ℝ × ℝ} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hs : tsupport κ ⊆ cutoffRegion ν p₀) : OrdersDecay ν p₀ m₀ κ := by
  intro H₂ H₁ H₀ h2 h1 h0 z2 z1 z0
  have r2 := rapidNear_piece (m₀ := m₀) hr hr' hκ hc hs h2 z2
  have r1 := (rapidNear_piece (m₀ := m₀) hr hr' hκ hc hs h1 z1).mul_growth
    (c := fun K => 2 * (Complex.I * K)) fun K hK => (norm_coefficients hK).1
  have r0 := (rapidNear_piece (m₀ := m₀) hr hr' hκ hc hs h0 z0).mul_growth
    (c := fun K => (K : ℂ) ^ 2) fun K hK => (norm_coefficients hK).2
  refine ((r2.add (r1.add r0)).const_mul Complex.I).congr ?_
  filter_upwards [eventually_orderSum_fiber hν m₀ hc hs,
    eventually_integrable_piece (m₀ := m₀) hκ hc hs] with z hz hzi K _
  have hline : Continuous fun q : Direction => (z, q) := continuous_const.prodMk continuous_id
  have hi {H : DirectionParam × Direction → ℝ} (hH : ContDiff ℝ ∞ H) : Integrable fun q =>
      (angularKernel ν (z.1.2.2.2 + q.1) : ℂ) * phaseSlice κ H z K q := by
    simp only [kernel_mul_phaseSlice]
    exact (hzi K (fun q => H (z, q)) (hH.continuous.comp hline)).2
  have ht : Integrable fun q : Direction =>
      (angularKernel ν (z.1.2.2.2 + q.1) : ℂ) * tripleSlice κ H₂ H₁ H₀ z K q := by
    have h3 := ((hi h2).add ((hi h1).const_mul (2 * (Complex.I * K)))).add
      ((hi h0).const_mul ((K : ℂ) ^ 2))
    refine h3.congr (ae_of_all _ fun q => ?_)
    simp only [Pi.add_apply]
    rw [tripleSlice]
    ring
  rw [hz _ (contDiff_tripleSlice hκ hc h2 h1 h0 z K).1 (fun q hq => ?_) ht,
    integral_mul_triple (w := fun q : Direction => (angularKernel ν (z.1.2.2.2 + q.1) : ℂ))
      (hi h2) (hi h1) (hi h0)]
  · simp only [kernel_mul_phaseSlice]
  · simp only [tripleSlice, phaseSlice, hq, zero_mul, Complex.ofReal_zero, mul_zero, add_zero]

/-- The sum over the orders of the sheet that is not optical is the integral over broken
lines and directions. -/
theorem eventually_orderSum_piece {ν : ℝ} (hν : 0 < ν) {p₀ : FrontParam} (m₀ : ℝ × ℝ)
    {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hs : tsupport κ ⊆ cutoffRegion ν p₀) {B : DirectionParam × Direction → ℝ}
    (hB : ContDiff ℝ ∞ B) :
    ∀ᶠ z in 𝓝 ((p₀, m₀) : DirectionParam), ∀ K : ℝ,
      orderSum ν z.1.2.2.2 (fiberIntegral (phaseSlice κ B z K)) =
        Complex.I * directionPiece ν κ B z K := by
  filter_upwards [eventually_orderSum_fiber hν m₀ hc hs,
    eventually_integrable_piece (m₀ := m₀) hκ hc hs] with z hz hzi K
  have hline : Continuous fun q : Direction => (z, q) := continuous_const.prodMk continuous_id
  have hi : Integrable fun q : Direction =>
      (angularKernel ν (z.1.2.2.2 + q.1) : ℂ) * phaseSlice κ B z K q := by
    simp only [kernel_mul_phaseSlice]
    exact (hzi K (fun q => B (z, q)) (hB.continuous.comp hline)).2
  rw [hz _ (contDiff_phaseSlice hκ hc hB z K).1 (fun q hq => ?_) hi]
  · simp only [kernel_mul_phaseSlice]
    rfl
  · simp only [phaseSlice, hq, zero_mul, Complex.ofReal_zero, mul_zero]

/-- The exchange of cutoffs under the sum over the angular orders at an optical azimuth. -/
theorem ordersDecay_optical {ν : ℝ} (hν : 0 < ν) (hsin : Real.sin (Real.pi * ν) ≠ 0)
    {p₀ : FrontParam} {m₀ : ℝ × ℝ} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1) {ℓ e₀ : ℝ} (he₀ : e₀ < ℓ)
    (hopt : IsolatedOptical ν p₀.2.2.2 ℓ) {κ : Direction → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (hs : tsupport κ ⊆ opticalRegion e₀) : OrdersDecay ν p₀ m₀ κ :=
  fun _ _ _ h2 h1 h0 z2 z1 z0 =>
    rapidNear_orderSum hν hsin hr hr' he₀ hopt hκ hc hs h2 h1 h0 z2 z1 z0

end HearingTetrahedra.Wave.WedgeFrontPole
