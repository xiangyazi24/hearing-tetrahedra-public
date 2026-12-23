import HearingTetrahedra.CrossMoment.OUSpectralSum
import HearingTetrahedra.CrossMoment.CartesianFace
import HearingTetrahedra.CrossMoment.DoubleExit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The corner term from one trace identity -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace HearingTetrahedra.CrossMoment.BridgeCorner

def cartesianArea (A lam : ℝ) : ℝ := (1/(4*Real.pi)) *
  ∫ u in Ioi (0:ℝ), ∫ v in Ioi (u*A), Real.exp (-lam*(u^2+v^2))

private lemma radial {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioi (0:ℝ), u*Real.exp (-b*u^2)) = (2*b)⁻¹ := by
  have H (u : ℝ) : HasDerivAt (fun x : ℝ ↦ -(2*b)⁻¹*Real.exp (-b*x^2))
      (u*Real.exp (-b*u^2)) u := by
    refine (((hasDerivAt_pow 2 u).const_mul (-b)).exp.const_mul (-(2*b)⁻¹)).congr_deriv ?_
    push_cast
    field_simp [hb.ne']
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-b*x^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
  have hlim' : Tendsto (fun x : ℝ ↦ -(2*b)⁻¹*Real.exp (-b*x^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (-(2*b)⁻¹)
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ))
    (fun x _ ↦ H x) (integrable_mul_exp_neg_mul_sq hb).integrableOn hlim'

/-- z=v/u, Jacobian u. The same signed cutoff works also in obtuse wedges. -/
theorem cartesianArea_eq {θ lam : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (hl : 0 < lam) :
    cartesianArea (Real.cos θ / Real.sin θ) lam = θ/(8*Real.pi*lam) := by
  let A := Real.cos θ / Real.sin θ
  let μ := volume.restrict (Ioi (0:ℝ))
  let ν := volume.restrict (Ioi A)
  let K := fun z u : ℝ ↦ u*Real.exp (-(lam*(1+z^2))*u^2)
  have hr (z : ℝ) : (∫ u, K z u ∂μ) = (1/(2*lam))*(1+z^2)⁻¹ := by
    dsimp only [μ,K]
    rw [radial (by positivity : 0 < lam*(1+z^2))]
    field_simp [hl.ne',(by positivity : (1+z^2:ℝ) ≠ 0)]
  have hnr (z : ℝ) : (∫ u, ‖K z u‖ ∂μ) = (1/(2*lam))*(1+z^2)⁻¹ := by
    rw [← hr]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
    exact Real.norm_of_nonneg (mul_nonneg (show 0 < u from hu).le (Real.exp_pos _).le)
  have hki : Integrable (Function.uncurry K) (ν.prod μ) := by
    have hk : Continuous (Function.uncurry K) := by dsimp [Function.uncurry,K]; fun_prop
    apply (integrable_prod_iff hk.aestronglyMeasurable).2
    constructor
    · exact Eventually.of_forall fun z ↦ (integrable_mul_exp_neg_mul_sq
        (by positivity : 0 < lam*(1+z^2))).integrableOn
    · change Integrable (fun z ↦ ∫ u, ‖K z u‖ ∂μ) ν
      simp_rw [hnr]
      exact (integrable_inv_one_add_sq.integrableOn (s := Ioi A)).const_mul _
  have hslice (u : ℝ) (hu : 0 < u) : (∫ v in Ioi (u*A), Real.exp (-lam*(u^2+v^2))) =
      ∫ z, K z u ∂ν := by
    rw [← integral_comp_mul_left_Ioi' (fun v : ℝ ↦ Real.exp (-lam*(u^2+v^2))) A hu,
      smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [K]
    rw [show -lam*(u^2+(u*z)^2) = -(lam*(1+z^2))*u^2 by ring]
  have hatan : Real.pi/2 - Real.arctan A = θ := by
    have ha : A = Real.tan (Real.pi/2-θ) := by
      rw [Real.tan_eq_sin_div_cos,Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub]
    rw [ha,Real.arctan_tan (by linarith) (by linarith)]
    ring
  have harea : (∫ u, (∫ v in Ioi (u*A), Real.exp (-lam*(u^2+v^2))) ∂μ) =
      (1/(2*lam))*θ := by
    calc
      _ = ∫ u, (∫ z, K z u ∂ν) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
        exact hslice u hu
      _ = ∫ z, (∫ u, K z u ∂μ) ∂ν := (integral_integral_swap hki).symm
      _ = _ := by
        simp_rw [hr]
        rw [integral_const_mul]
        dsimp only [ν]
        rw [integral_Ioi_inv_one_add_sq,hatan]
  change (1/(4*Real.pi))*(∫ u, (∫ v in Ioi (u*A), Real.exp (-lam*(u^2+v^2))) ∂μ) = _
  rw [harea]
  field_simp [Real.pi_pos.ne',hl.ne']; ring

def regulator (τ : ℝ) : ℝ := (Real.cosh τ - 1)/2

private theorem regulator_pos {τ : ℝ} (hτ : 0 < τ) : 0 < regulator τ := by
  have e := Real.exp_pos τ
  have h := Real.one_lt_exp_iff.mpr hτ
  have he : regulator τ = (Real.exp τ-1)^2/(4*Real.exp τ) := by
    unfold regulator
    rw [Real.cosh_eq,Real.exp_neg]
    field_simp [e.ne']; ring
  rw [he]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr h)) (by positivity)

private theorem regulator_tendsto : Tendsto regulator (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt regulator 0 := by unfold regulator; fun_prop
    have h : Tendsto regulator (𝓝[>] 0) (𝓝 (regulator 0)) := hc.continuousWithinAt
    rw [show regulator 0 = 0 by simp [regulator]] at h
    exact h
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact regulator_pos (show 0 < τ from hτ)

/-- The only clock-dependent input is equality with the three physical integrals.
No identity for gamma or for the finite part is assumed. -/
theorem crossMoment_of_physical_trace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B : Ω → ℝ}
    (hA : Measurable A) (hB : Measurable B)
    (ha : ∀ᵐ ω ∂μ, 0 ≤ A ω) (hb : ∀ᵐ ω ∂μ, 0 ≤ B ω)
    (ha4 : Integrable (fun ω ↦ A ω ^ 4) μ) (hb4 : Integrable (fun ω ↦ B ω ^ 4) μ)
    {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi)
    (htrace : ∀ τ : ℝ, 0 < τ →
      OUSpectralSum.modeTrace (Real.pi/θ) τ / Real.exp τ =
        cartesianArea (Real.cos θ / Real.sin θ) (regulator τ) -
        2 * FaceSubtraction.cartesianFace (Real.cos θ / Real.sin θ) (regulator τ) +
        (∫ ω, DoubleExit.physical (Real.sin θ) (Real.cos θ) (regulator τ) (A ω) (B ω) ∂μ) /
          (4*Real.pi)) :
    (∫ ω, A ω * B ω ∂μ) = (Real.pi^2 - θ^2)*Real.sin θ/(6*θ) - Real.cos θ := by
  let s := Real.sin θ
  let c := Real.cos θ
  let ν := Real.pi / θ
  let γ := ∫ ω, A ω * B ω ∂μ
  let J := fun lam ↦ FaceSubtraction.cartesianFace (c/s) lam
  let D := fun lam ↦ (∫ ω, DoubleExit.physical s c lam (A ω) (B ω) ∂μ)/(4*Real.pi)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ hπ
  have hν : 0 < ν := div_pos Real.pi_pos hθ
  have hJ : Tendsto (fun τ ↦ J (regulator τ) - 1/(16*Real.sqrt (regulator τ)))
      (𝓝[>] 0) (𝓝 (-(c/s)/(8*Real.pi))) :=
    (FaceSubtraction.cartesianFace_tendsto (c/s)).comp regulator_tendsto
  have hD : Tendsto (fun τ ↦ D (regulator τ)) (𝓝[>] 0) (𝓝 (γ/(4*Real.pi*s))) :=
    (DoubleExit.doubleExit_fourth hA hB ha hb ha4 hb4 hθ hπ).comp regulator_tendsto
  have hcombine := (hJ.const_mul (-2)).add hD
  have hactual : Tendsto (OUSpectralSum.finitePart ν) (𝓝[>] 0)
      (𝓝 ((-2)*(-(c/s)/(8*Real.pi)) + γ/(4*Real.pi*s))) := by
    apply hcombine.congr'
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    change 0 < τ at hτ
    have hl := regulator_pos hτ
    have hp : (Real.cosh τ - 1) ≠ 0 := by
      have hh : 0 < (Real.cosh τ-1)/2 := hl
      linarith
    have hre : Real.sqrt (2*(Real.cosh τ-1)) = 2*Real.sqrt (regulator τ) := by
      rw [show 2*(Real.cosh τ-1)=4*regulator τ by unfold regulator; ring,
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
    have harea : θ/(8*Real.pi*regulator τ) =
        1/(4*ν*(Real.cosh τ-1)) := by
      dsimp only [ν,regulator]
      field_simp [hθ.ne',hp,Real.pi_pos.ne']; ring
    have hz : OUSpectralSum.abelTrace ν τ =
        1/(4*ν*(Real.cosh τ-1)) - 2*J (regulator τ) + D (regulator τ) := by
      rw [← OUSpectralSum.modeTrace_div_exp hν hτ]
      exact (htrace τ hτ).trans (by rw [cartesianArea_eq hθ hπ hl,harea])
    change (-2)*(J (regulator τ)-1/(16*Real.sqrt (regulator τ))) + D (regulator τ) = _
    unfold OUSpectralSum.finitePart
    rw [hz,hre]
    have hr := (Real.sqrt_pos.2 hl).ne'
    have hsc : 1/(4*(2*Real.sqrt (regulator τ))) =
        2*(1/(16*Real.sqrt (regulator τ))) := by field_simp [hr]; ring
    rw [hsc]
    ring
  have hconst := tendsto_nhds_unique hactual (OUSpectralSum.finitePart_tendsto hν)
  apply OUSpectralSum.gamma_of_corner hθ hπ
  change (γ+c)/(4*Real.pi*s) = (ν-ν⁻¹)/24
  rw [← hconst]
  field_simp [Real.pi_pos.ne',hs.ne']; ring

end HearingTetrahedra.CrossMoment.BridgeCorner
