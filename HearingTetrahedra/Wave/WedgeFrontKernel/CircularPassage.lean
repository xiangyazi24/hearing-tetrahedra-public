import HearingTetrahedra.Wave.WedgeFrontKernel.CircularKernel

/-!
# The passage to the circular paths

The integral over the hyperbolic paths is cut off near the straight path, the contour is
rotated, and the wedge function at imaginary angles is expressed by the angular kernel.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The length of the straight path through the edge. -/
def straightLength (p : FrontParam) : ℝ := Real.sqrt (lengthSquare p 1)

/-- The conditions on parameters and angles near the straight path. -/
def PassageRegular (ν : ℝ) (ρ : ℝ → ℝ) (p : FrontParam) (w : ℂ) : Prop :=
  (p, w) ∈ frontDomain ν ∧ 0 < p.1 ∧ 0 < p.2.1 ∧
    ρ =ᶠ[𝓝 (Real.sqrt (lengthSquare p (Real.cosh w.re)))] 1 ∧
    ρ =ᶠ[𝓝 (Real.sqrt (lengthSquare p (Real.cos w.re)))] 1 ∧
    0 < lengthSquare p (Real.cos w.re) ∧ RegularAzimuth ν (p.2.2.2 + w.re) ∧
    RegularAzimuth ν (p.2.2.2 - w.re)

/-- The conditions hold near the straight path. -/
theorem eventually_passageRegular {ν : ℝ} {ρ : ℝ → ℝ} {p₀ : FrontParam} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) (hs : RegularAzimuth ν p₀.2.2.2) (hρ : ρ =ᶠ[𝓝 (straightLength p₀)] 1) :
    ∀ᶠ z in 𝓝 (p₀, (0 : ℂ)), PassageRegular ν ρ z.1 z.2 := by
  have hre : Continuous fun z : FrontParam × ℂ => z.2.re := Complex.continuous_re.comp
    continuous_snd
  have hc1 : Continuous fun z : FrontParam × ℂ => lengthSquare z.1 (Real.cosh z.2.re) := by
    have h1 := Real.continuous_cosh.comp hre
    unfold lengthSquare
    fun_prop
  have hc2 : Continuous fun z : FrontParam × ℂ => lengthSquare z.1 (Real.cos z.2.re) := by
    have h1 := Real.continuous_cos.comp hre
    unfold lengthSquare
    fun_prop
  have hρ' := hρ.eventuallyEq_nhds
  have e1 := (isOpen_frontDomain ν).mem_nhds (origin_mem_frontDomain hr hr' hs)
  have a2 : ContinuousAt (fun z : FrontParam × ℂ => z.1.1) (p₀, 0) := by fun_prop
  have a3 : ContinuousAt (fun z : FrontParam × ℂ => z.1.2.1) (p₀, 0) := by fun_prop
  have a4 : ContinuousAt (fun z : FrontParam × ℂ => z.1.2.2.2 + z.2.re) (p₀, 0) :=
    ContinuousAt.add (by fun_prop) hre.continuousAt
  have a5 : ContinuousAt (fun z : FrontParam × ℂ => z.1.2.2.2 - z.2.re) (p₀, 0) :=
    ContinuousAt.sub (by fun_prop) hre.continuousAt
  have e2 := a2.eventually_const_lt hr
  have e3 := a3.eventually_const_lt hr'
  have e4 : ∀ᶠ z in 𝓝 (p₀, (0 : ℂ)),
      ρ =ᶠ[𝓝 (Real.sqrt (lengthSquare z.1 (Real.cosh z.2.re)))] 1 := by
    have h2 : ContinuousAt (fun z : FrontParam × ℂ =>
        Real.sqrt (lengthSquare z.1 (Real.cosh z.2.re))) (p₀, 0) :=
      (Real.continuous_sqrt.comp hc1).continuousAt
    have h3 : Real.sqrt (lengthSquare p₀ (Real.cosh (0 : ℂ).re)) = straightLength p₀ := by
      simp [straightLength]
    rw [← h3] at hρ'
    exact h2.eventually hρ'
  have e5 : ∀ᶠ z in 𝓝 (p₀, (0 : ℂ)),
      ρ =ᶠ[𝓝 (Real.sqrt (lengthSquare z.1 (Real.cos z.2.re)))] 1 := by
    have h2 : ContinuousAt (fun z : FrontParam × ℂ =>
        Real.sqrt (lengthSquare z.1 (Real.cos z.2.re))) (p₀, 0) :=
      (Real.continuous_sqrt.comp hc2).continuousAt
    have h3 : Real.sqrt (lengthSquare p₀ (Real.cos (0 : ℂ).re)) = straightLength p₀ := by
      simp [straightLength]
    rw [← h3] at hρ'
    exact h2.eventually hρ'
  have e6 : ∀ᶠ z in 𝓝 (p₀, (0 : ℂ)), 0 < lengthSquare z.1 (Real.cos z.2.re) := by
    refine hc2.continuousAt.eventually_const_lt ?_
    simpa using lengthSquare_pos hr hr' one_pos
  have e7 : ∀ᶠ z in 𝓝 (p₀, (0 : ℂ)), RegularAzimuth ν (z.1.2.2.2 + z.2.re) := by
    refine a4.eventually ((isOpen_regularAzimuth ν).mem_nhds ?_)
    simpa using hs
  have e8 : ∀ᶠ z in 𝓝 (p₀, (0 : ℂ)), RegularAzimuth ν (z.1.2.2.2 - z.2.re) := by
    refine a5.eventually ((isOpen_regularAzimuth ν).mem_nhds ?_)
    simpa using hs
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8] with z h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The free kernel at the hyperbolic paths is even, continuous and of compact support. -/
theorem hyperbolic_integrand_regular {ν : ℝ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (h0 : tsupport ρ ⊆ Ioi 0) {p : FrontParam} (hr : 0 < p.1)
    (hr' : 0 < p.2.1) (hs : RegularAzimuth ν p.2.2.2) (K : ℝ) :
    Continuous (fun u : ℝ => hyperKernel ν p.2.2.2 u *
      rayKernel (timeTest ρ K) (Real.sqrt (lengthSquare p (Real.cosh u)))) ∧
    HasCompactSupport (fun u : ℝ => hyperKernel ν p.2.2.2 u *
      rayKernel (timeTest ρ K) (Real.sqrt (lengthSquare p (Real.cosh u)))) := by
  have hts : tsupport (timeTest ρ K) ⊆ Ioi 0 := (tsupport_timeTest_subset ρ K).trans h0
  constructor
  · have h1 : Continuous fun u : ℝ => hyperKernel ν p.2.2.2 u := by
      refine continuous_iff_continuousAt.mpr fun u => ?_
      have h2 := ((contDiffOn_hyperKernel ν).continuousOn.continuousAt
        ((isOpen_hyperDomain ν).mem_nhds (hs.mem_hyperDomain u)))
      exact ContinuousAt.comp (f := fun u : ℝ => (p.2.2.2, (u : ℂ))) h2
        (continuous_const.prodMk Complex.continuous_ofReal).continuousAt
    have h3 : Continuous fun u : ℝ => Real.sqrt (lengthSquare p (Real.cosh u)) := by
      have h4 := Real.continuous_cosh
      unfold lengthSquare
      fun_prop
    exact h1.mul ((contDiff_rayKernel (contDiff_timeTest hρ K) hts).continuous.comp h3)
  · obtain ⟨M, hM⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
    have h1 (t : ℝ) (ht : max M 0 + 1 ≤ t) : rayKernel (timeTest ρ K) t = 0 := by
      apply rayKernel_eq_zero
      intro h2
      have h3 := hM (tsupport_timeTest_subset ρ K h2)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h3
      linarith [le_abs_self t, le_max_left M 0]
    obtain ⟨U, -, hU⟩ := eventually_cutoff_zero (σ := fun t => ‖rayKernel (timeTest ρ K) t‖)
      hr hr' (T := max M 0 + 1) fun t ht => by rw [h1 t ht, norm_zero]
    refine HasCompactSupport.intro (isCompact_Icc (a := -U) (b := U)) fun u hu => ?_
    have h2 : U < |u| := by
      by_contra! h
      exact hu (abs_le.mp h)
    rw [norm_eq_zero.mp (hU.self_of_nhds u h2), mul_zero]

/-- The contribution of the paths away from the straight one, with the full time test. -/
theorem rapidNear_far_side {ν : ℝ} {p₀ : FrontParam} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1)
    (hs : RegularAzimuth ν p₀.2.2.2) {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (hχ : ContDiff ℝ ∞ χ)
    (hone : χ =ᶠ[𝓝 0] 1) :
    RapidNear p₀ fun p K => ∫ u : ℝ, ((1 - χ u : ℝ) : ℂ) * (hyperKernel ν p.2.2.2 u *
      rayKernel (timeTest ρ K) (Real.sqrt (lengthSquare p (Real.cosh u)))) := by
  obtain ⟨M, hM⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hz (t : ℝ) (ht : max M 0 + 1 ≤ t) : t ∉ tsupport ρ := by
    intro h2
    have h3 := hM h2
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h3
    linarith [le_abs_self t, le_max_left M 0]
  have hdρ : ContDiff ℝ ∞ (deriv ρ) := by simpa using hρ.iterate_deriv 1
  have a1 := rapidNear_far hr hr' hs hχ hone hdρ (T := max M 0 + 1) fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => hz t ht (tsupport_deriv_subset h)
  have a2 := rapidNear_far hr hr' hs hχ hone hρ (T := max M 0 + 1) fun t ht =>
    image_eq_zero_of_notMem_tsupport (hz t ht)
  have a3 := (a1.const_mul (-(1 / (2 * Real.pi)))).add
    (a2.mul_growth (c := fun K => -(Complex.I * K / (2 * Real.pi))) (D := 1 / (2 * Real.pi))
      (m := 1) fun K hK => by
        have hπ := Real.pi_pos
        rw [norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hK.le, Real.norm_of_nonneg hπ.le, pow_one,
          Complex.norm_ofNat]
        exact le_of_eq (by ring))
  have k1 : ContinuousAt (fun p : FrontParam => p.1) p₀ := by fun_prop
  have k2 : ContinuousAt (fun p : FrontParam => p.2.1) p₀ := by fun_prop
  have k3 : ContinuousAt (fun p : FrontParam => p.2.2.2) p₀ := by fun_prop
  have hpos : ∀ᶠ p : FrontParam in 𝓝 p₀, 0 < p.1 ∧ 0 < p.2.1 ∧ RegularAzimuth ν p.2.2.2 :=
    (k1.eventually_const_lt hr).and ((k2.eventually_const_lt hr').and
      (k3.eventually ((isOpen_regularAzimuth ν).mem_nhds hs)))
  refine a3.congr ?_
  filter_upwards [hpos] with p hp K _
  -- Both integrands are continuous with compact support.
  have hint (σ : ℝ → ℝ) (hσ : Continuous σ) (hσz : ∀ t, max M 0 + 1 ≤ t → σ t = 0) :
      Integrable fun u : ℝ => wave K (Real.sqrt (lengthSquare p (Real.cosh u))) *
        farAmplitude ν χ σ (p, u) := by
    have hq : Continuous fun u : ℝ => Real.sqrt (lengthSquare p (Real.cosh u)) := by
      have h4 := Real.continuous_cosh
      unfold lengthSquare
      fun_prop
    have h1 : Continuous fun u : ℝ => hyperKernel ν p.2.2.2 u := by
      refine continuous_iff_continuousAt.mpr fun u => ?_
      have h2 := ((contDiffOn_hyperKernel ν).continuousOn.continuousAt
        ((isOpen_hyperDomain ν).mem_nhds (hp.2.2.mem_hyperDomain u)))
      exact ContinuousAt.comp (f := fun u : ℝ => (p.2.2.2, (u : ℂ))) h2
        (continuous_const.prodMk Complex.continuous_ofReal).continuousAt
    have h3 : Continuous fun u : ℝ => wave K (Real.sqrt (lengthSquare p (Real.cosh u))) *
        farAmplitude ν χ σ (p, u) := by
      refine ((contDiff_wave K).continuous.comp hq).mul ?_
      unfold farAmplitude
      refine (Complex.continuous_ofReal.comp (continuous_const.sub hχ.continuous)).mul
        (h1.mul (Complex.continuous_ofReal.comp ((hσ.comp hq).div hq fun u => ?_)))
      exact (Real.sqrt_pos.mpr (lengthSquare_pos hp.1 hp.2.1 (Real.cosh_pos u))).ne'
    obtain ⟨U, -, hU⟩ := eventually_cutoff_zero hp.1 hp.2.1 hσz
    refine h3.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := -U) (b := U)) fun u hu => ?_)
    have h2 : U < |u| := by
      by_contra! h
      exact hu (abs_le.mp h)
    simp only [farAmplitude, hU.self_of_nhds u h2, zero_div, Complex.ofReal_zero, mul_zero]
  have i1 := hint (deriv ρ) hdρ.continuous fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => hz t ht (tsupport_deriv_subset h)
  have i2 := hint ρ hρ.continuous fun t ht => image_eq_zero_of_notMem_tsupport (hz t ht)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul _) (i2.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [farAmplitude]
  rw [rayKernel_timeTest hρ]
  push_cast
  ring

/-- The integral over the hyperbolic paths is an integral over the circular paths up to a
rapidly decaying term. -/
theorem hyperbolic_to_circular {ν : ℝ} {p₀ : FrontParam} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1)
    (hs : RegularAzimuth ν p₀.2.2.2) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (h0 : tsupport ρ ⊆ Ioi 0) (h1 : ρ =ᶠ[𝓝 (straightLength p₀)] 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ Ioo (-η) η → (∀ v, χ (-v) = χ v) → χ =ᶠ[𝓝 0] 1 →
        RapidNear p₀ fun p K => hyperbolicSide ν ρ p K - Complex.I * circularSide ν ρ χ p K := by
  obtain ⟨η', hη', hreg'⟩ := exists_uniform_ball (eventually_passageRegular hr hr' hs h1)
  refine ⟨min η' 1, lt_min hη' one_pos, fun χ hχ hχc hχs hχe hχ1 => ?_⟩
  have hreg : ∀ᶠ p in 𝓝 p₀, ∀ w : ℂ, ‖w‖ < min η' 1 → PassageRegular ν ρ p w := by
    filter_upwards [hreg'] with p hp w hw using hp w (hw.trans_le (min_le_left _ _))
  let X : ℝ → ℂ := fun t => (χ t : ℂ)
  have hX : ContDiff ℝ ∞ X := Complex.ofRealCLM.contDiff.comp hχ
  have hXt : tsupport X ⊆ tsupport χ := by
    apply closure_mono
    intro t ht h
    exact ht (by simp [X, h])
  have hXc : HasCompactSupport X := hχc.isCompact.of_isClosed_subset (isClosed_tsupport _) hXt
  have hX1 : X =ᶠ[𝓝 0] 1 := by
    filter_upwards [hχ1] with t ht
    simp [X, ht]
  have b1 := rapidNear_rotation (ν := ν) (min_le_right η' 1) hr hr'
    (fun w hw => (hreg.self_of_nhds w hw).1) (hreg.mono fun p hp w hw => (hp w hw).1)
    hX hXc (hXt.trans hχs) hX1
  have b2 := (rapidNear_far_side hr hr' hs hρ hc hχ hχ1).add
    (b1.mul_growth (c := fun K => -(Complex.I * K / (2 * Real.pi))) (D := 1 / (2 * Real.pi))
      (m := 1) fun K hK => by
        have hπ := Real.pi_pos
        rw [norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hK.le, Real.norm_of_nonneg hπ.le, pow_one,
          Complex.norm_ofNat]
        exact le_of_eq (by ring))
  refine b2.congr ?_
  filter_upwards [hreg] with p hp K _
  obtain ⟨-, hpr, hpr', -, -, -, hps, -⟩ := hp 0 (by simpa using hη')
  have hps' : RegularAzimuth ν p.2.2.2 := by simpa using hps
  have hsmall (t : ℝ) (ht : t ∈ tsupport χ) : PassageRegular ν ρ p t := by
    refine hp t ?_
    rw [Complex.norm_real]
    exact abs_lt.mpr (hχs ht)
  let f : ℝ → ℂ := fun u => hyperKernel ν p.2.2.2 u *
    rayKernel (timeTest ρ K) (Real.sqrt (lengthSquare p (Real.cosh u)))
  obtain ⟨hfc, hfs⟩ := hyperbolic_integrand_regular hρ hc h0 hpr hpr' hps' K
  have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hfs
  have hfe (u : ℝ) : f (-u) = f u := by
    simp only [f]
    rw [Complex.ofReal_neg, hyperKernel_neg, Real.cosh_neg]
  have c1 : hyperbolicSide ν ρ p K = ∫ u, f u := integral_even hfe hfi
  have i1 : Integrable fun u : ℝ => ((1 - χ u : ℝ) : ℂ) * f u :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub hχ.continuous)).mul
      hfc).integrable_of_hasCompactSupport hfs.mul_left
  have i2 : Integrable fun u : ℝ => X u * f u :=
    (hX.continuous.mul hfc).integrable_of_hasCompactSupport hfs.mul_left
  have c2 : ∫ u, f u = (∫ u : ℝ, ((1 - χ u : ℝ) : ℂ) * f u) + ∫ u : ℝ, X u * f u := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [X]
    push_cast
    ring
  have c3 : ∫ u : ℝ, X u * f u = -(Complex.I * K / (2 * Real.pi)) *
      ∫ t : ℝ, X t * frontIntegrandAt ν p K t := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    beta_reduce
    by_cases ht : t ∈ tsupport χ
    · have h2 := (hsmall t ht).2.2.2.1
      rw [Complex.ofReal_re] at h2
      simp only [f, frontIntegrandAt, frontAmplitude]
      rw [rayKernel_of_one hρ h2, frontRoot_ofReal hpr hpr']
      ring
    · have h2 : X t = 0 := by simp only [X, image_eq_zero_of_notMem_tsupport ht,
        Complex.ofReal_zero]
      rw [h2, zero_mul, zero_mul, mul_zero]
  -- The imaginary axis carries the mean of two angular kernels.
  let G : ℝ → ℂ := fun v => X v * rayKernel (timeTest ρ K)
    (Real.sqrt (lengthSquare p (Real.cos v)))
  have hGe (v : ℝ) : G (-v) = G v := by
    simp only [G, X]
    rw [hχe, Real.cos_neg]
  have hφs : tsupport (timeTest ρ K) ⊆ Ioi 0 := (tsupport_timeTest_subset ρ K).trans h0
  have hGc : Continuous G := by
    have h4 : Continuous fun v : ℝ => Real.sqrt (lengthSquare p (Real.cos v)) := by
      have h5 := Real.continuous_cos
      unfold lengthSquare
      fun_prop
    exact hX.continuous.mul
      ((contDiff_rayKernel (contDiff_timeTest hρ K) hφs).continuous.comp h4)
  have hGs : tsupport G ⊆ tsupport χ := by
    apply closure_mono
    intro t ht h
    exact ht (by simp [G, X, h])
  have hKi (a : ℝ → ℝ) (ha : Continuous a) (hreg2 : ∀ v ∈ tsupport χ, RegularAzimuth ν (a v)) :
      Integrable fun v : ℝ => (angularKernel ν (a v) : ℂ) * G v := by
    have h5 : Continuous fun v : ℝ => (angularKernel ν (a v) : ℂ) * G v := by
      refine continuous_iff_continuousAt.mpr fun v => ?_
      by_cases hv : v ∈ tsupport χ
      · have h6 : ContinuousAt (fun v => angularKernel ν (a v)) v :=
          ContinuousAt.comp (f := a) ((contDiffOn_angularKernel ν).continuousOn.continuousAt
            ((isOpen_regularAzimuth ν).mem_nhds (hreg2 v hv))) ha.continuousAt
        exact (Complex.continuous_ofReal.continuousAt.comp h6).mul hGc.continuousAt
      · have h6 := notMem_tsupport_iff_eventuallyEq.mp fun h => hv (hGs h)
        have h7 : (fun v : ℝ => (angularKernel ν (a v) : ℂ) * G v) =ᶠ[𝓝 v] fun _ => 0 := by
          filter_upwards [h6] with y hy
          rw [hy]
          simp
        exact continuousAt_const.congr h7.symm
    refine h5.integrable_of_hasCompactSupport (HasCompactSupport.mul_left ?_)
    exact hχc.isCompact.of_isClosed_subset (isClosed_tsupport _) hGs
  have j1 := hKi (fun v => p.2.2.2 + v) (by fun_prop) fun v hv => by
    simpa using (hsmall v hv).2.2.2.2.2.2.1
  have j2 := hKi (fun v => p.2.2.2 - v) (by fun_prop) fun v hv => by
    simpa using (hsmall v hv).2.2.2.2.2.2.2
  have c4 : ∫ v : ℝ, (angularKernel ν (p.2.2.2 - v) : ℂ) * G v =
      ∫ v : ℝ, (angularKernel ν (p.2.2.2 + v) : ℂ) * G v := by
    rw [← integral_neg_eq_self fun v : ℝ => (angularKernel ν (p.2.2.2 + v) : ℂ) * G v]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    beta_reduce
    rw [hGe, sub_eq_add_neg]
  have c5 : Complex.I * circularSide ν ρ χ p K = -(Complex.I * K / (2 * Real.pi)) *
      ∫ t : ℝ, X t * (Complex.I * frontIntegrandAt ν p K (Complex.I * t)) := by
    have d1 : circularSide ν ρ χ p K = ∫ v : ℝ, (angularKernel ν (p.2.2.2 + v) : ℂ) * G v := by
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [G, X]
      ring
    have d2 : ∫ v : ℝ, (angularKernel ν (p.2.2.2 + v) : ℂ) * G v =
        ∫ v : ℝ, ((1 / 2 * (angularKernel ν (p.2.2.2 + v) + angularKernel ν (p.2.2.2 - v)) : ℝ)
          : ℂ) * G v := by
      have d3 : ∫ v : ℝ, ((1 / 2 * (angularKernel ν (p.2.2.2 + v) +
          angularKernel ν (p.2.2.2 - v)) : ℝ) : ℂ) * G v =
          ∫ v : ℝ, (1 / 2 : ℂ) * ((angularKernel ν (p.2.2.2 + v) : ℂ) * G v +
            (angularKernel ν (p.2.2.2 - v) : ℂ) * G v) := by
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        beta_reduce
        push_cast
        ring
      rw [d3, integral_const_mul, integral_add j1 j2, c4]
      ring
    rw [d1, d2, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    beta_reduce
    by_cases hv : v ∈ tsupport χ
    · obtain ⟨-, -, -, -, e1, e2, e3, e4⟩ := hsmall v hv
      rw [Complex.ofReal_re] at e1 e2 e3 e4
      simp only [G, frontIntegrandAt, frontAmplitude]
      rw [rayKernel_of_one hρ e1, frontRoot_imaginary e2, mul_comm Complex.I (v : ℂ),
        hyperKernel_imaginary e3 e4]
      ring
    · have h2 : X v = 0 := by simp only [X, image_eq_zero_of_notMem_tsupport hv,
        Complex.ofReal_zero]
      simp only [G, h2, zero_mul, mul_zero]
  rw [c1, c2, c3, c5]
  simp only [f]
  ring

end HearingTetrahedra.Wave.WedgeFrontKernel
