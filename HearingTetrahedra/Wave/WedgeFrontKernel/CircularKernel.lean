import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements
import HearingTetrahedra.Wave.WedgeFrontKernel.RotationError

/-!
# From hyperbolic to circular paths through the edge

For a time cutoff near the length of the path through the edge, the integral of the free kernels
over the hyperbolic paths equals an integral over nearby circular paths with the angular kernel
as density, up to every power of the frequency and uniformly near one value of the parameters.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- A time cutoff with the phase of frequency `K`. -/
def timeTest (ρ : ℝ → ℝ) (K t : ℝ) : ℂ := (ρ t : ℂ) * wave K t

/-- The time test is smooth. -/
theorem contDiff_timeTest {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (K : ℝ) :
    ContDiff ℝ ∞ (timeTest ρ K) :=
  (Complex.ofRealCLM.contDiff.comp hρ).mul (contDiff_wave K)

/-- The time test does not enlarge the support of the cutoff. -/
theorem tsupport_timeTest_subset (ρ : ℝ → ℝ) (K : ℝ) : tsupport (timeTest ρ K) ⊆ tsupport ρ := by
  apply closure_mono
  intro t ht h
  exact ht (by simp [timeTest, h])

/-- The free kernel of a time test. -/
theorem rayKernel_timeTest {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (K R : ℝ) :
    rayKernel (timeTest ρ K) R =
      -(((deriv ρ R : ℝ) : ℂ) + Complex.I * K * ρ R) * wave K R / (2 * Real.pi * R) := by
  have h1 : HasDerivAt (fun t => ((ρ t : ℝ) : ℂ)) ((deriv ρ R : ℝ) : ℂ) R :=
    ((hρ.differentiable (by simp) R).hasDerivAt).ofReal_comp
  have h2 : HasDerivAt (timeTest ρ K) (((deriv ρ R : ℝ) : ℂ) * wave K R +
      (ρ R : ℂ) * (Complex.I * K * wave K R)) R := h1.mul (hasDerivAt_wave K R)
  rw [rayKernel, h2.deriv]
  ring

/-- The integral over the hyperbolic paths. -/
def hyperbolicSide (ν : ℝ) (ρ : ℝ → ℝ) (p : FrontParam) (K : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), 2 * (hyperKernel ν p.2.2.2 u *
    rayKernel (timeTest ρ K) (Real.sqrt (lengthSquare p (Real.cosh u))))

/-- The integral over the circular paths near the straight one. -/
def circularSide (ν : ℝ) (ρ χ : ℝ → ℝ) (p : FrontParam) (K : ℝ) : ℂ :=
  ∫ v : ℝ, (χ v : ℂ) * ((angularKernel ν (p.2.2.2 + v) : ℂ) *
    rayKernel (timeTest ρ K) (Real.sqrt (lengthSquare p (Real.cos v))))

/-- The squared length is positive at positive cosines. -/
theorem lengthSquare_pos {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1) {c : ℝ} (hc : 0 < c) :
    0 < lengthSquare p c := by
  unfold lengthSquare
  positivity

/-- The complex length at a real angle. -/
theorem frontRoot_ofReal {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1) (u : ℝ) :
    frontRoot p u = (Real.sqrt (lengthSquare p (Real.cosh u)) : ℂ) := by
  rw [frontRoot, ← Complex.ofReal_cosh, complexSquare_ofReal,
    croot_ofReal (lengthSquare_pos hr hr' (Real.cosh_pos u))]

/-- The complex length at an imaginary angle. -/
theorem frontRoot_imaginary {p : FrontParam} {v : ℝ} (h : 0 < lengthSquare p (Real.cos v)) :
    frontRoot p (Complex.I * v) = (Real.sqrt (lengthSquare p (Real.cos v)) : ℂ) := by
  rw [frontRoot, mul_comm, Complex.cosh_mul_I, ← Complex.ofReal_cos, complexSquare_ofReal,
    croot_ofReal h]

/-- The oscillation at a real phase. -/
theorem phaseExp_ofReal (K t : ℝ) : phaseExp K t = wave K t := by
  rw [phaseExp, wave]
  push_cast
  ring_nf

/-- Where the cutoff equals one near the length, the free kernel is the oscillation divided
by the length. -/
theorem rayKernel_of_one {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {R : ℝ} (h : ρ =ᶠ[𝓝 R] 1) (K : ℝ) :
    rayKernel (timeTest ρ K) R =
      -(Complex.I * K / (2 * Real.pi)) * (phaseExp K R * (R : ℂ)⁻¹) := by
  rw [rayKernel_timeTest hρ, h.deriv_eq, h.self_of_nhds, phaseExp_ofReal]
  have h1 : deriv (1 : ℝ → ℝ) R = 0 := by simp
  rw [h1, Pi.one_apply, Complex.ofReal_zero, Complex.ofReal_one]
  ring

/-- The amplitude of the hyperbolic paths away from the straight one, for one factor of the
time cutoff. -/
def farAmplitude (ν : ℝ) (χ σ : ℝ → ℝ) (z : FrontParam × ℝ) : ℂ :=
  ((1 - χ z.2 : ℝ) : ℂ) * (hyperKernel ν z.1.2.2.2 z.2 *
    ((σ (Real.sqrt (lengthSquare z.1 (Real.cosh z.2))) /
      Real.sqrt (lengthSquare z.1 (Real.cosh z.2)) : ℝ) : ℂ))

/-- Long hyperbolic paths lie beyond the support of the time cutoff. -/
theorem eventually_cutoff_zero {p₀ : FrontParam} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1) {σ : ℝ → ℝ}
    {T : ℝ} (hσ : ∀ t, T ≤ t → σ t = 0) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ p : FrontParam in 𝓝 p₀, ∀ u : ℝ, U < |u| →
      σ (Real.sqrt (lengthSquare p (Real.cosh u))) = 0 := by
  have hb : 0 < p₀.1 * p₀.2.1 := mul_pos hr hr'
  refine ⟨(T ^ 2 + 1) / (p₀.1 * p₀.2.1) * 2, by positivity, ?_⟩
  have a1 : ContinuousAt (fun p : FrontParam => p.1 * p.2.1) p₀ := by fun_prop
  have h1 : ∀ᶠ p : FrontParam in 𝓝 p₀, p₀.1 * p₀.2.1 / 2 < p.1 * p.2.1 :=
    a1.eventually_const_lt (half_lt_self hb)
  filter_upwards [h1] with p hp u hu
  refine hσ _ (Real.le_sqrt_of_sq_le ?_)
  have h2 : |u| / 2 ≤ Real.cosh u := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.add_one_le_exp |u|, Real.exp_pos (-|u|)]
  have h3 : T ^ 2 + 1 < p₀.1 * p₀.2.1 / 2 * |u| := by
    have h4 := mul_lt_mul_of_pos_left hu (half_pos hb)
    refine lt_of_eq_of_lt ?_ h4
    field_simp
  have h5 : p₀.1 * p₀.2.1 / 2 * |u| ≤ 2 * (p.1 * p.2.1) * Real.cosh u := by
    have h6 := mul_le_mul hp.le h2 (by positivity) ((half_pos hb).le.trans hp.le)
    linarith
  unfold lengthSquare
  linarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2.1]

/-- The length of the hyperbolic paths. -/
def farPhase (z : FrontParam × ℝ) : ℝ := Real.sqrt (lengthSquare z.1 (Real.cosh z.2))

/-- The parameters where the hyperbolic paths are regular. -/
def farDomain (ν : ℝ) : Set (FrontParam × ℝ) :=
  {z | 0 < lengthSquare z.1 (Real.cosh z.2) ∧ RegularAzimuth ν z.1.2.2.2}

/-- The squared length of the hyperbolic paths is smooth. -/
theorem contDiff_farSquare :
    ContDiff ℝ ∞ fun z : FrontParam × ℝ => lengthSquare z.1 (Real.cosh z.2) := by
  have h1 : ContDiff ℝ ∞ fun z : FrontParam × ℝ => Real.cosh z.2 :=
    Real.contDiff_cosh.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun z : FrontParam × ℝ => z.1.1 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2.1 ^ 2 := by
    fun_prop
  have h3 : ContDiff ℝ ∞ fun z : FrontParam × ℝ => 2 * (z.1.1 * z.1.2.1) := by fun_prop
  exact h2.add (h3.mul h1)

/-- The regular parameters are open. -/
theorem isOpen_farDomain (ν : ℝ) : IsOpen (farDomain ν) := by
  have h1 : Continuous fun z : FrontParam × ℝ => z.1.2.2.2 := by fun_prop
  exact (isOpen_lt continuous_const contDiff_farSquare.continuous).inter
    ((isOpen_regularAzimuth ν).preimage h1)

/-- The length of the hyperbolic paths is smooth. -/
theorem contDiffOn_farPhase (ν : ℝ) : ContDiffOn ℝ ∞ farPhase (farDomain ν) :=
  contDiff_farSquare.contDiffOn.sqrt fun _ hz => hz.1.ne'

/-- The wedge function of the hyperbolic paths is smooth. -/
theorem contDiffOn_farKernel (ν : ℝ) :
    ContDiffOn ℝ ∞ (fun z : FrontParam × ℝ => hyperKernel ν z.1.2.2.2 (z.2 : ℂ))
      (farDomain ν) := by
  have h1 : ContDiff ℝ ∞ fun z : FrontParam × ℝ => z.1.2.2.2 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun z : FrontParam × ℝ => (z.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun z : FrontParam × ℝ => (z.1.2.2.2, (z.2 : ℂ)) := h1.prodMk h2
  have h4 : MapsTo (fun z : FrontParam × ℝ => (z.1.2.2.2, (z.2 : ℂ))) (farDomain ν)
      (hyperDomain ν) := fun z hz => RegularAzimuth.mem_hyperDomain hz.2 z.2
  have h5 := (contDiffOn_hyperKernel ν).comp h3.contDiffOn h4
  exact h5

/-- The amplitude of the hyperbolic paths is smooth. -/
theorem contDiffOn_farAmplitude (ν : ℝ) {χ σ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hσ : ContDiff ℝ ∞ σ) : ContDiffOn ℝ ∞ (farAmplitude ν χ σ) (farDomain ν) := by
  have h1 : ContDiff ℝ ∞ fun z : FrontParam × ℝ => 1 - χ z.2 :=
    contDiff_const.sub (hχ.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun z : FrontParam × ℝ => ((1 - χ z.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp h1
  have h3 : ContDiffOn ℝ ∞ (fun z => σ (farPhase z) / farPhase z) (farDomain ν) :=
    (hσ.comp_contDiffOn (contDiffOn_farPhase ν)).div (contDiffOn_farPhase ν)
      fun z hz => (Real.sqrt_pos.mpr hz.1).ne'
  have h4 : ContDiffOn ℝ ∞ (fun z => ((σ (farPhase z) / farPhase z : ℝ) : ℂ)) (farDomain ν) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn h3
  exact h2.contDiffOn.mul ((contDiffOn_farKernel ν).mul h4)

/-- The length of the hyperbolic paths has no critical point except the straight path. -/
theorem fderiv_farPhase_ne_zero {ν : ℝ} {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1)
    {u : ℝ} (h : (p, u) ∈ farDomain ν) (hu : u ≠ 0) : fderiv ℝ farPhase (p, u) (0, 1) ≠ 0 := by
  have h0 : 0 < lengthSquare p (Real.cosh u) := h.1
  have h1 : HasDerivAt (fun u => lengthSquare p (Real.cosh u))
      (2 * (p.1 * p.2.1) * Real.sinh u) u :=
    ((Real.hasDerivAt_cosh u).const_mul _).const_add _
  have h2 : HasDerivAt (fun u => farPhase (p, u)) (2 * (p.1 * p.2.1) * Real.sinh u /
      (2 * Real.sqrt (lengthSquare p (Real.cosh u)))) u := h1.sqrt h0.ne'
  have h3 : DifferentiableAt ℝ farPhase (p, u) :=
    ((contDiffOn_farPhase ν).contDiffAt ((isOpen_farDomain ν).mem_nhds h)).differentiableAt
      (by simp)
  rw [fderiv_real_slice h3 h2]
  have h4 : Real.sinh u ≠ 0 := fun h => hu (Real.sinh_eq_zero.mp h)
  have h5 := (Real.sqrt_pos.mpr h0).ne'
  positivity

/-- The hyperbolic paths away from the straight one contribute a rapidly decaying term. -/
theorem rapidNear_far {ν : ℝ} {p₀ : FrontParam} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1)
    (hs : RegularAzimuth ν p₀.2.2.2) {χ σ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hone : χ =ᶠ[𝓝 0] 1)
    (hσ : ContDiff ℝ ∞ σ) {T : ℝ} (hT : ∀ t, T ≤ t → σ t = 0) :
    RapidNear p₀ fun p K => ∫ u : ℝ, wave K (Real.sqrt (lengthSquare p (Real.cosh u))) *
      farAmplitude ν χ σ (p, u) := by
  obtain ⟨U, -, hU⟩ := eventually_cutoff_zero hr hr' hT
  have hmem (u : ℝ) : (p₀, u) ∈ farDomain ν := ⟨lengthSquare_pos hr hr' (Real.cosh_pos u), hs⟩
  have hsupp : ∀ᶠ p in 𝓝 p₀, ∀ u, u ∉ Icc (-U) U → farAmplitude ν χ σ (p, u) = 0 := by
    filter_upwards [hU] with p hp u hu
    have h1 : U < |u| := by
      by_contra! h
      exact hu (abs_le.mp h)
    simp only [farAmplitude, hp u h1, zero_div, Complex.ofReal_zero, mul_zero]
  have hn : ∀ u ∈ Icc (-U) U, (∃ e : ℝ, fderiv ℝ farPhase (p₀, u) (0, e) ≠ 0) ∨
      farAmplitude ν χ σ =ᶠ[𝓝 (p₀, u)] 0 := by
    intro u _
    by_cases hu : u = 0
    · right
      subst hu
      have h1 : Tendsto (fun z : FrontParam × ℝ => z.2) (𝓝 (p₀, 0)) (𝓝 0) :=
        continuousAt_snd
      filter_upwards [h1.eventually hone] with z hz
      simp [farAmplitude, hz]
    · exact Or.inl ⟨1, fderiv_farPhase_ne_zero hr hr' (hmem u) hu⟩
  exact exists_real_decay volume (isCompact_Icc (a := -U) (b := U)) (isOpen_farDomain ν)
    (fun u _ => hmem u) (contDiffOn_farPhase ν) (contDiffOn_farAmplitude ν hχ hσ) hsupp hn

/-- The integral of an even function over the line. -/
theorem integral_even {f : ℝ → ℂ} (hf : ∀ u, f (-u) = f u) (hi : Integrable f) :
    ∫ u in Ioi (0 : ℝ), 2 * f u = ∫ u, f u := by
  have h1 := integral_comp_neg_Ioi (0 : ℝ) f
  simp only [hf, neg_zero] at h1
  have h2 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hi.integrableOn hi.integrableOn
  rw [integral_const_mul, ← h2, ← h1]
  ring

end HearingTetrahedra.Wave.WedgeFrontKernel
