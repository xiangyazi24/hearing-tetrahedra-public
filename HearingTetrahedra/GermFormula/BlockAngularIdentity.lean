import HearingTetrahedra.GermFormula.BlockRegularSeriesODE
import HearingTetrahedra.GermFormula.BlockTranslatedMoment

/-! # The scalar Schläfli identity on the angular orders

The Wronskian first fixes proportionality, not its numerical constant.
The positive Gaussian radial moment has exact mass one; the same moment
of the angular solution tends to pi. Thus the proportionality is fixed
without assuming the sought asymptotic of the positive Bessel series. -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Set Real Filter
open scoped Topology

private theorem constant_on_positive_ray {f:ℝ→ℝ} (h : ∀ x:ℝ, 0<x → HasDerivAt f 0 x) :
    ∀ x:ℝ, 0<x → f x=f 1 := by
  have hk : (Ioi (0:ℝ)).EqOn f (fun _ => f 1) := by
    apply isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi (0:ℝ)).isPreconnected
      (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (f 1)) _ (x:=1) (by norm_num) rfl
    intro x hx
    simp [(h x hx).deriv]
  exact fun x hx => hk hx

private theorem proportional_on_ray {m:ℝ} {f g df dg : ℝ → ℝ}
    (hf:RadialModeEquation m f df) (hg:RadialModeEquation m g dg)
    (hp:∀ z:ℝ, 0<z → 0<g z)
    (h0 : Tendsto (fun x:ℝ=>x*(g x*df x-f x*dg x)) (𝓝[>] 0) (𝓝 0)) :
    ∀ x:ℝ, 0<x → f x = f 1/g 1*g x := by
  let W:=fun x:ℝ=>x*(g x*df x-f x*dg x)
  have hW (x:ℝ) (hx:0<x) : HasDerivAt W 0 x := by
    obtain ⟨h1,h2⟩:=hf x hx
    obtain ⟨h3,h4⟩:=hg x hx
    have h:=(hasDerivAt_id x).mul ((h3.mul h2).sub (h1.mul h4))
    refine HasDerivAt.congr_deriv (f := W) h ?_
    simp only [id_eq,Pi.sub_apply,Pi.mul_apply]
    field_simp [hx.ne']
    try ring
  have hw:=constant_on_positive_ray hW
  have hconst : W =ᶠ[𝓝[>] (0:ℝ)] (fun _=>W 1) := by
    filter_upwards [self_mem_nhdsWithin] with z hz using hw z hz
  have hW0: W 1=0:=tendsto_nhds_unique tendsto_const_nhds (h0.congr' hconst)
  have hq (x:ℝ) (hx:0<x) : HasDerivAt (fun z:ℝ=>f z/g z) 0 x := by
    have hN:g x*df x-f x*dg x=0:=
      (mul_eq_zero.mp ((hw x hx).trans hW0)).resolve_left hx.ne'
    exact HasDerivAt.congr_deriv (f := fun z:ℝ=>f z/g z)
      ((hf x hx).1.div (hg x hx).1 (hp x hx).ne') (by rw [mul_comm (df x),hN,zero_div])
  exact fun x hx=>(div_eq_iff (hp x hx).ne').mp (constant_on_positive_ray hq x hx)

/-- The Schläfli integrals agree with pi times the exact Gamma-coefficient series, for all the noninteger and integer orders
appearing at a strict two-label window. -/
theorem blockAngularCoefficientIdentity : BlockAngularCoefficientIdentity := by
  intro m z hm hz
  have hm0 : 0 < m := by linarith
  have ha0 : Tendsto (angularCoefficient m) (𝓝[>] 0) (𝓝 0) := by
    have e : angularJet m 0 = angularCoefficient m := funext (angularJet_zero m)
    have h := angularJet_tendsto_at_zero hm (j:=0) (by decide)
    rw [e,angularCoefficient_zero hm0] at h
    exact h
  have ha1 := angularJet_tendsto_at_zero hm (j:=1) (by decide)
  obtain ⟨hg0,hg1⟩:=regularCoefficient_endpoint hm
  have hW : Tendsto (fun x:ℝ=>x*(regularCoefficient m x*angularJet m 1 x-
      angularCoefficient m x*regularVelocity m x)) (𝓝[>] 0) (𝓝 0) := by
    have hx : Tendsto (fun x:ℝ=>x) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hx.mul ((hg0.mul ha1).sub (ha0.mul hg1))
  let C:=angularCoefficient m 1/regularCoefficient m 1
  have hpro : ∀ x:ℝ,0<x → angularCoefficient m x=C*regularCoefficient m x :=
    proportional_on_ray (angularCoefficient_equation hm0) (regularCoefficient_modeEquation hm0.le)
      (fun _ hx=>regularCoefficient_pos hm0.le hx) hW
  have hmoment {R:ℝ} (hR:0<R) : normalizedMoment m R (angularCoefficient m)=C := by
    rw [normalizedMoment_congr m hR hpro,normalizedMoment_const,regularCoefficient_moment (by linarith) hR,
      mul_one]
  have hC : π=C := tendsto_nhds_unique (angularCoefficient_moment_limit hm)
    (tendsto_const_nhds.congr' (by filter_upwards [Ioi_mem_atTop (0:ℝ)] with R hR using (hmoment hR).symm))
  rw [hC]
  exact hpro z hz

end HearingTetrahedra.GermFormula.BlockAmplitude
