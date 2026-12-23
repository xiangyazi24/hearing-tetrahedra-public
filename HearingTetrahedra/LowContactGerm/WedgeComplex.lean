import HearingTetrahedra.LowContact.Reduction
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The angular kernel of a wedge in the complex domain

The kernel `U_ν` extends to complex arguments. It is analytic on the half strip
`0 < Im y ≤ 1` without the point `i`, and at real points between its two real
poles. At the positive pole `p` it is `(1 + p²) / 2 / (y - p)` plus an analytic
function, and at `i (1 - x)` it is `x ^ ν` times a function with a negative limit.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open HearingTetrahedra.HeatPairs (wedgeDenominator wedgeKernel)
open Filter Set LowContact
open scoped Topology Real

/-- The denominator of the angular kernel at a complex argument. -/
def complexDenominator (ν : ℝ) (y : ℂ) : ℂ :=
  Complex.cos (2 * ν * Complex.arctan y) - Complex.cos (π * ν)

/-- The angular kernel `U_ν` at a complex argument. -/
def complexKernel (ν : ℝ) (y : ℂ) : ℂ := ν * Complex.sin (π * ν) / complexDenominator ν y

theorem complexDenominator_ofReal (ν y : ℝ) :
    complexDenominator ν y = (wedgeDenominator ν y : ℝ) := by
  unfold complexDenominator wedgeDenominator
  rw [← Complex.ofReal_arctan]
  push_cast
  rfl

/-- On the real line the kernel is the real angular kernel. -/
theorem complexKernel_ofReal (ν y : ℝ) : complexKernel ν y = (wedgeKernel ν y : ℝ) := by
  unfold complexKernel wedgeKernel
  rw [complexDenominator_ofReal]
  push_cast
  rfl

/-- The point `i` and the lower points are outside the domain of the arctangent used here. -/
private theorem factor_mem {y : ℂ} (h1 : -1 < y.im) (h2 : y.im ≤ 1) (h3 : y ≠ Complex.I) :
    1 - y * Complex.I ≠ 0 ∧ (1 + y * Complex.I) / (1 - y * Complex.I) ∈ Complex.slitPlane := by
  have hb : (1 - y * Complex.I).re = 1 + y.im := by simp
  have ha : (1 + y * Complex.I).re = 1 - y.im := by simp [sub_eq_add_neg]
  have hb0 : 1 - y * Complex.I ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hb
    linarith
  refine ⟨hb0, ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + y * Complex.I) / (1 - y * Complex.I) := ⟨_, rfl⟩
  have hqa : q * (1 - y * Complex.I) = 1 + y * Complex.I := by rw [hq, div_mul_cancel₀ _ hb0]
  rw [← hq, Complex.mem_slitPlane_iff]
  by_contra hn
  push Not at hn
  have hre := congrArg Complex.re hqa
  rw [Complex.mul_re, hn.2, zero_mul, sub_zero, ha, hb] at hre
  have hy1 : y.im = 1 := by nlinarith
  have hq0 : q.re = 0 := by nlinarith
  have hq1 : q = 0 := Complex.ext hq0 hn.2
  rw [hq1, zero_mul] at hqa
  apply h3
  have := congrArg (fun z => z * Complex.I) hqa
  simp only [zero_mul, add_mul, one_mul, mul_assoc, Complex.I_mul_I] at this
  linear_combination this

private theorem arctan_analyticAt {y : ℂ} (h1 : -1 < y.im) (h2 : y.im ≤ 1) (h3 : y ≠ Complex.I) :
    AnalyticAt ℂ Complex.arctan y := by
  obtain ⟨h4, h5⟩ := factor_mem h1 h2 h3
  unfold Complex.arctan
  exact analyticAt_const.mul (((analyticAt_const.add (analyticAt_id.mul analyticAt_const)).div
    (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)) h4).clog h5)

theorem complexDenominator_analyticAt (ν : ℝ) {y : ℂ} (h1 : -1 < y.im) (h2 : y.im ≤ 1)
    (h3 : y ≠ Complex.I) : AnalyticAt ℂ (complexDenominator ν) y := by
  unfold complexDenominator
  have h := (analyticAt_const (v := (2 * ν : ℂ))).mul (arctan_analyticAt h1 h2 h3)
  exact (Complex.differentiable_cos.analyticAt _ |>.comp h).sub analyticAt_const

/-- The kernel is analytic wherever its denominator does not vanish. -/
private theorem kernel_analyticAt (ν : ℝ) {y : ℂ} (h1 : -1 < y.im) (h2 : y.im ≤ 1)
    (h3 : y ≠ Complex.I) (h4 : complexDenominator ν y ≠ 0) : AnalyticAt ℂ (complexKernel ν) y :=
  analyticAt_const.div (complexDenominator_analyticAt ν h1 h2 h3) h4

/-- Above the real line the arctangent is not real. -/
private theorem arctan_im_pos {y : ℂ} (h0 : 0 < y.im) (h2 : y.im ≤ 1) (h3 : y ≠ Complex.I) :
    0 < (Complex.arctan y).im := by
  obtain ⟨h4, h5⟩ := factor_mem (by linarith) h2 h3
  have h6 := Complex.slitPlane_ne_zero h5
  have hn : ‖(1 + y * Complex.I) / (1 - y * Complex.I)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h4)]
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    nlinarith
  have hl := Real.log_neg (norm_pos_iff.mpr h6) hn
  have he : (Complex.arctan y).im =
      -(1 / 2) * Real.log ‖(1 + y * Complex.I) / (1 - y * Complex.I)‖ := by
    unfold Complex.arctan
    rw [← Complex.log_re, Complex.mul_im]
    simp
    ring
  rw [he]
  linarith

/-- The kernel is analytic on the closed half strip without the point `i`. -/
theorem complexKernel_analyticAt_upper {ν : ℝ} (hν : 0 < ν) {y : ℂ} (h0 : 0 < y.im)
    (h2 : y.im ≤ 1) (h3 : y ≠ Complex.I) : AnalyticAt ℂ (complexKernel ν) y := by
  refine kernel_analyticAt ν (by linarith) h2 h3 fun h => ?_
  have hi := arctan_im_pos h0 h2 h3
  obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.mp (sub_eq_zero.mp h)
  all_goals
    have := congrArg Complex.im hk
    simp [Complex.mul_im] at this
    rcases this with h | h <;> linarith

/-- The kernel is even on the real line and near it. -/
theorem complexKernel_neg (ν : ℝ) {y : ℂ} (h1 : -1 < y.im) (h2 : y.im < 1) :
    complexKernel ν (-y) = complexKernel ν y := by
  have h3 : y ≠ Complex.I := by
    rintro rfl
    simp at h2
  obtain ⟨h4, h5⟩ := factor_mem h1 h2.le h3
  have h6 : Complex.arctan (-y) = -Complex.arctan y := by
    unfold Complex.arctan
    rw [show (1 + -y * Complex.I) / (1 - -y * Complex.I) =
        ((1 + y * Complex.I) / (1 - y * Complex.I))⁻¹ by
          rw [inv_div]; ring, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi h5)]
    ring
  unfold complexKernel complexDenominator
  rw [h6, mul_neg, Complex.cos_neg]

/-! ### Real points -/

theorem sine_neg {ν : ℝ} (h1 : 1 < ν) (h2 : ν < 2) : Real.sin (π * ν) < 0 := by
  have hπ := Real.pi_pos
  have h : 0 < Real.sin (π * ν - π) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  rw [Real.sin_sub_pi] at h
  linarith

private theorem angle_mem {ν : ℝ} (h1 : 1 < ν) (h2 : ν < 2) :
    0 < π / ν - π / 2 ∧ π / ν - π / 2 < π / 2 := by
  have hπ := Real.pi_pos
  have a : π / 2 < π / ν := div_lt_div_of_pos_left hπ (by linarith) h2
  have b : π / ν < π := div_lt_self hπ h1
  constructor <;> linarith

theorem arctan_pole {ν : ℝ} (h1 : 1 < ν) (h2 : ν < 2) :
    Real.arctan (wedgePole ν) = π / ν - π / 2 := by
  obtain ⟨a, b⟩ := angle_mem h1 h2
  exact Real.arctan_tan (by linarith) b

theorem pole_pos {ν : ℝ} (h1 : 1 < ν) (h2 : ν < 2) : 0 < wedgePole ν := by
  obtain ⟨a, b⟩ := angle_mem h1 h2
  exact Real.tan_pos_of_pos_of_lt_pi_div_two a b

/-- The pole determines the reciprocal opening. -/
theorem pole_injective {ν μ : ℝ} (h1 : 1 < ν) (h2 : ν < 2) (k1 : 1 < μ) (k2 : μ < 2)
    (h : wedgePole ν = wedgePole μ) : ν = μ := by
  have e := congrArg Real.arctan h
  rw [arctan_pole h1 h2, arctan_pole k1 k2, sub_left_inj, div_eq_div_iff
    (by linarith) (by linarith)] at e
  exact (mul_left_cancel₀ Real.pi_pos.ne' e).symm

/-- Between the poles the real denominator is positive. -/
theorem denominator_pos_of_abs_lt {ν y : ℝ} (h1 : 1 < ν) (h2 : ν < 2) (hy : |y| < wedgePole ν) :
    0 < wedgeDenominator ν y := by
  have hπ := Real.pi_pos
  have ha : Real.arctan |y| < π / ν - π / 2 := by
    rw [← arctan_pole h1 h2]
    exact Real.arctan_strictMono hy
  have ha0 : 0 ≤ Real.arctan |y| := Real.arctan_nonneg.mpr (abs_nonneg y)
  have hc : Real.cos (2 * ν * Real.arctan y) = Real.cos (2 * ν * Real.arctan |y|) := by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    rw [Real.arctan_neg, mul_neg, Real.cos_neg]
  have hν : 0 < ν := by linarith
  have hlt : 2 * ν * Real.arctan |y| < 2 * π - π * ν := by
    have := mul_lt_mul_of_pos_left ha (by linarith : 0 < 2 * ν)
    have e : 2 * ν * (π / ν - π / 2) = 2 * π - π * ν := by field_simp
    linarith
  have := Real.strictAntiOn_cos (a := 2 * ν * Real.arctan |y|) (b := 2 * π - π * ν)
    ⟨by positivity, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ hlt
  rw [Real.cos_two_pi_sub] at this
  unfold wedgeDenominator
  rw [hc]
  linarith

/-- The kernel is analytic at the real points between its poles. -/
theorem complexKernel_analyticAt_real {ν y : ℝ} (h1 : 1 < ν) (h2 : ν < 2)
    (hy : |y| < wedgePole ν) : AnalyticAt ℂ (complexKernel ν) y := by
  refine kernel_analyticAt ν (by simp) (by simp) (fun h => ?_) ?_
  · have := congrArg Complex.im h
    simp at this
  · rw [complexDenominator_ofReal]
    exact Complex.ofReal_ne_zero.mpr (denominator_pos_of_abs_lt h1 h2 hy).ne'

/-- The divided slope of an analytic function is analytic. -/
theorem dslope_analyticAt {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (dslope f a) a := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [hf.eventually_analyticAt] with z hz hne
    exact (differentiableAt_dslope_of_ne hne).mpr hz.differentiableAt
  · exact continuousAt_dslope_same.mpr hf.differentiableAt

/-- The simple pole of the kernel. -/
theorem complexKernel_pole {ν : ℝ} (h1 : 1 < ν) (h2 : ν < 2) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (wedgePole ν) ∧ ∀ᶠ y : ℂ in 𝓝 ((wedgePole ν : ℝ) : ℂ),
      y ≠ (wedgePole ν : ℝ) →
        complexKernel ν y = (((1 + wedgePole ν ^ 2) / 2 : ℝ) : ℂ) / (y - (wedgePole ν : ℝ)) + g y := by
  obtain ⟨p, hp⟩ : ∃ p, p = wedgePole ν := ⟨_, rfl⟩
  rw [← hp]
  have hν : ν ≠ 0 := by linarith
  have hs := (sine_neg h1 h2).ne
  have hpp : (1 + p ^ 2 : ℝ) ≠ 0 := by positivity
  have hI : (p : ℂ) ≠ Complex.I := fun h => by
    have := congrArg Complex.im h
    simp at this
  have hD := complexDenominator_analyticAt ν (y := p) (by simp) (by simp) hI
  have h0 : complexDenominator ν p = 0 := by
    rw [complexDenominator_ofReal, hp]
    unfold wedgeDenominator
    rw [arctan_pole h1 h2, show 2 * ν * (π / ν - π / 2) = 2 * π - π * ν by field_simp,
      Real.cos_two_pi_sub, sub_self, Complex.ofReal_zero]
  have hreal : HasDerivAt (wedgeDenominator ν) (2 * ν * Real.sin (π * ν) / (1 + p ^ 2)) p := by
    have h := (((Real.hasDerivAt_arctan p).const_mul (2 * ν)).cos).sub_const (Real.cos (π * ν))
    refine h.congr_deriv ?_
    rw [hp, arctan_pole h1 h2, show 2 * ν * (π / ν - π / 2) = 2 * π - π * ν by field_simp,
      Real.sin_two_pi_sub]
    ring
  have hder : deriv (complexDenominator ν) p = ((2 * ν * Real.sin (π * ν) / (1 + p ^ 2) : ℝ) : ℂ) := by
    have a := hD.differentiableAt.hasDerivAt.comp_ofReal
    have b := hreal.ofReal_comp
    have e : (fun y : ℝ => complexDenominator ν y) = fun y : ℝ => ((wedgeDenominator ν y : ℝ) : ℂ) :=
      funext (complexDenominator_ofReal ν)
    rw [e] at a
    exact a.unique b
  have hne : dslope (complexDenominator ν) p p ≠ 0 := by
    rw [dslope_same, hder]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  obtain ⟨V, hV⟩ : ∃ V : ℂ → ℂ, V = fun y =>
      ν * Complex.sin (π * ν) / dslope (complexDenominator ν) p y := ⟨_, rfl⟩
  have aV : AnalyticAt ℂ V p := by
    rw [hV]
    exact analyticAt_const.div (dslope_analyticAt hD) hne
  have eV : V p = (((1 + p ^ 2) / 2 : ℝ) : ℂ) := by
    rw [hV]
    dsimp only
    rw [dslope_same, hder]
    have : ν * Real.sin (π * ν) / (2 * ν * Real.sin (π * ν) / (1 + p ^ 2)) = (1 + p ^ 2) / 2 := by
      generalize Real.sin (π * ν) = x at hs
      field_simp
    rw [← this]
    push_cast
    rfl
  refine ⟨dslope V p, dslope_analyticAt aV, Eventually.of_forall fun y hy => ?_⟩
  have hy' : y - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hy
  have a := sub_smul_dslope V (p : ℂ) y
  have b := sub_smul_dslope (complexDenominator ν) (p : ℂ) y
  rw [h0, sub_zero, smul_eq_mul] at b
  rw [smul_eq_mul, eV] at a
  have c : complexKernel ν y = V y / (y - p) := by
    rw [hV]
    unfold complexKernel
    dsimp only
    rw [← b, div_div, mul_comm (y - (p : ℂ))]
  rw [c, div_add' _ _ _ hy', mul_comm, a]
  ring

/-! ### The branch point `i` -/

/-- The kernel on the segment from the origin to `i`. -/
private theorem kernel_segment {ν σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    complexKernel ν (σ * Complex.I) =
      ((2 * ν * Real.sin (π * ν) * ((1 - σ) / (1 + σ)) ^ ν /
        ((((1 - σ) / (1 + σ)) ^ ν) ^ 2 - 2 * Real.cos (π * ν) * ((1 - σ) / (1 + σ)) ^ ν + 1) : ℝ) :
          ℂ) := by
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - σ) / (1 + σ) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ div_pos (by linarith) (by linarith)
  have harc : 2 * (ν : ℂ) * Complex.arctan (σ * Complex.I) =
      -(((ν * Real.log r : ℝ) : ℂ) * Complex.I) := by
    unfold Complex.arctan
    have h2 : (1 + (σ : ℂ) * Complex.I * Complex.I) / (1 - σ * Complex.I * Complex.I) =
        (r : ℂ) := by
      rw [hr, mul_assoc, Complex.I_mul_I]
      push_cast
      ring
    rw [h2, ← Complex.ofReal_log hr0.le]
    push_cast
    ring
  have hX : r ^ ν = Real.exp (ν * Real.log r) := by rw [Real.rpow_def_of_pos hr0, mul_comm]
  rw [← hr, hX]
  have hden : complexDenominator ν (σ * Complex.I) =
      ((Real.cosh (ν * Real.log r) - Real.cos (π * ν) : ℝ) : ℂ) := by
    unfold complexDenominator
    rw [harc, Complex.cos_neg, Complex.cos_mul_I]
    push_cast
    rfl
  unfold complexKernel
  rw [hden, Real.cosh_eq, Real.exp_neg]
  have hpos := Real.exp_pos (ν * Real.log r)
  generalize Real.exp (ν * Real.log r) = X at hpos
  rw [show Complex.sin (π * ν) = ((Real.sin (π * ν) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  have e : (X + X⁻¹) / 2 - Real.cos (π * ν) = (X ^ 2 - 2 * Real.cos (π * ν) * X + 1) / (2 * X) := by
    field_simp
    ring
  rw [e, div_div_eq_mul_div]
  ring

/-- Near `i` the kernel is a power with exponent `ν` times a function with a negative limit. -/
theorem complexKernel_branch {ν D : ℝ} (hν : 0 < ν) (hD : 0 < D) :
    ∃ c : ℝ → ℝ, Tendsto c (𝓝[>] 0) (𝓝 (2 * ν * Real.sin (π * ν) * (D / 2) ^ ν)) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, complexKernel ν (((1 - D * ε : ℝ) : ℂ) * Complex.I) =
        ((ε ^ ν * c ε : ℝ) : ℂ) := by
  have hX : Tendsto (fun ε : ℝ => (D * ε / (2 - D * ε)) ^ ν) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun ε : ℝ => (D * ε / (2 - D * ε)) ^ ν) 0 := by
      refine ContinuousAt.rpow_const (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)) ?_
      exact Or.inr hν.le
    have h2 := h1.tendsto
    rw [mul_zero, sub_zero, zero_div, Real.zero_rpow hν.ne'] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hY : Tendsto (fun ε : ℝ => (D / (2 - D * ε)) ^ ν) (𝓝[>] 0) (𝓝 ((D / 2) ^ ν)) := by
    have h1 : ContinuousAt (fun ε : ℝ => (D / (2 - D * ε)) ^ ν) 0 := by
      refine ContinuousAt.rpow_const (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)) ?_
      exact Or.inr hν.le
    have h2 := h1.tendsto
    rw [mul_zero, sub_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ⟨fun ε => 2 * ν * Real.sin (π * ν) * (D / (2 - D * ε)) ^ ν /
    (((D * ε / (2 - D * ε)) ^ ν) ^ 2 - 2 * Real.cos (π * ν) * (D * ε / (2 - D * ε)) ^ ν + 1),
    ?_, ?_⟩
  · have := (hY.const_mul (2 * ν * Real.sin (π * ν))).div
      (((hX.pow 2).sub (hX.const_mul (2 * Real.cos (π * ν)))).add_const 1) (by norm_num)
    rw [mul_zero, zero_pow two_ne_zero, sub_zero, zero_add, div_one] at this
    exact this
  · have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, D * ε < 1 := by
      have : Tendsto (fun ε : ℝ => D * ε) (𝓝[>] 0) (𝓝 0) := by
        have h : Continuous fun ε : ℝ => D * ε := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      exact this.eventually_lt_const one_pos
    filter_upwards [hsmall, self_mem_nhdsWithin] with ε h1 h2
    have h2' : 0 < ε := h2
    have h3 : 0 < D * ε := mul_pos hD h2'
    rw [kernel_segment (by linarith) (by linarith), show 1 - (1 - D * ε) = D * ε by ring,
      show 1 + (1 - D * ε) = 2 - D * ε by ring]
    have h4 : (D * ε / (2 - D * ε)) ^ ν = ε ^ ν * (D / (2 - D * ε)) ^ ν := by
      rw [← Real.mul_rpow h2'.le (div_pos hD (by linarith)).le]
      congr 1
      ring
    congr 1
    rw [← mul_div_assoc]
    congr 1
    rw [h4]
    ring

end HearingTetrahedra.LowContactGerm
