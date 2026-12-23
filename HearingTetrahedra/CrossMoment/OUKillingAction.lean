import HearingTetrahedra.CrossMoment.OUCanonicalPaths

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
namespace HearingTetrahedra.CrossMoment.OUKillingAction
open OUStopped OUWedgeGenerator OUModeExhaustion OUMovingGuard OUModePath OUCanonicalPaths
open OUExitLimit

/-- The killed Brownian-time-changed OU expectation acts on each angular/radial polynomial mode by exp(-(m+2j)T). The exceptional starting
set is Lebesgue-null. -/
theorem action_ae {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω} [IsProbabilityMeasure mu]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B mu) (hBm : ∀ u, Measurable (B u))
    {th T : ℝ} (hth : 0 < th) (hpi : th < Real.pi) (hT : 0 < T)
    (k j : ℕ) (hk : 0 < k) :
    let m := (k:ℝ)*Real.pi/th
    ∀ᵐ y : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), pair y ∈ OUKilledDyadic.wedge th →
      (∫ w, ({v | survives th (trajectory B (pair y) T v)} : Set (Fin 2 → Ω)).indicator
        (fun v => mode m j (trajectory B (pair y) T v 1)) w ∂product mu) =
      Real.exp (-((m+2*(j:ℝ))*T)) * mode m j (pair y) := by
  classical
  let m := (k:ℝ)*Real.pi/th
  let lam := m+2*(j:ℝ)
  have hm : 0 < m := by dsimp [m]; positivity
  let e := build hth hpi hm.le hT.le j
  obtain ⟨p,C,hC,hpoly⟩ := OUModeEnvelope.polynomial_majorant hm.le j
  filter_upwards [good_starts hB hBm hth hpi T] with y hy
  intro inside
  let x := pair y
  let Y := trajectory B x T
  let P := product mu
  let U := fun w => mode m j (Y w 1)
  let d := fun w => depth th ∘ Y w
  let rad := fun w => (fun z => ‖coord z‖) ∘ Y w
  let D := fun n => safe th (e.a n) (e.b n)
  let E := Real.exp (lam*T)
  let A := fun n => ∫ w, ({v | allowed (D n) (Y v) n} : Set (Fin 2 → Ω)).indicator U w ∂P
  let I := ∫ w, ({v | survives th (Y v)} : Set (Fin 2 → Ω)).indicator U w ∂P
  let Z := fun n => ∫ w, OUExitPayoff.payoff n (OUExitPayoff.wall (d w) (rad w) (e.a n) (e.b n))
    (e.f n ∘ Y w) ∂P
  obtain ⟨M,hMint,hM⟩ := radius_envelope hB x hT.le p
  have hY (t : ℝ) : Measurable (fun w => Y w t) := path_meas hBm x T t
  have cY := cont_paths hB x T
  have at0 := starting hB x T
  have ui : Integrable U P := by
    apply (hMint.const_mul C).mono'
    · exact ((OUModeEnvelope.mode_measurable hm.le j).comp (hY 1)).aestronglyMeasurable
    · filter_upwards [hM] with w hw
      rw [Real.norm_eq_abs]
      exact (hpoly _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (hw 1 (by constructor <;> norm_num))) _) hC)
  have al : Tendsto A atTop (𝓝 I) := by
    apply terminal e Y (fun n i => hY _) _ U ui
    filter_upwards [cY,hy] with w h s; exact ⟨h.continuousOn,s⟩
  have zl : Tendsto Z atTop (𝓝 0) := by
    apply OUExitPayoff.stopped_exit_integral P d rad (fun w t => |mode m j (Y w t)|)
      (fun n w => e.f n ∘ Y w) e.a e.b e.azero e.binfty
      (fun n i => (depth_continuous th).measurable.comp (hY _))
      (fun n i => coord_continuous.norm.measurable.comp (hY _))
      (fun n i => (e.cut n).smooth.continuous.measurable.comp (hY _)) _ _ M p C hC _ _ hMint
    · filter_upwards [cY,at0] with w hc hs
      refine ⟨((depth_continuous th).comp hc).continuousOn,
        (coord_continuous.norm.comp hc).continuousOn,
        ((OUModeEnvelope.continuous_abs_mode hm j).comp hc).continuousOn,?_,?_⟩
      · change 0 < depth th (trajectory B x T w 0); rw [hs]; exact depth_pos.mpr inside
      · intro t _ hz; exact boundary_zero hth hpi k j _ hz
    · exact .of_forall fun w n i _ => by simpa only [abs_abs,Function.comp_apply] using (e.cut n).dominated (Y w (node n i))
    · filter_upwards [hM] with w hw
      exact fun n i hi => ⟨norm_nonneg _,hw _ (node_mem n i hi)⟩
    · exact .of_forall fun w n i _ => by simpa only [abs_abs,rad,Function.comp_apply] using hpoly (Y w (node n i))
  have initial : ∀ᶠ n : ℕ in atTop, e.f n x = mode m j x := by
    have ha := e.azero.eventually_lt_const (depth_pos.mpr inside)
    have hb := (tendsto_atTop.1 e.binfty) (‖coord x‖+1)
    filter_upwards [ha,hb] with n hn hm'
    have mem : x ∈ D n := ⟨hn,by linarith⟩
    exact ((e.cut n).agrees _ (OUAnnularCutoff.live_subset_guard _ _ _
      (safe_live _ _ _ (e.apos n).le mem))).self_of_nhds
  have bound : ∀ᶠ n : ℕ in atTop, |E*A n - mode m j x| ≤ e.err n + E*Z n := by
    filter_upwards [e.bound,initial] with n hn hx
    have H := hn x
    have H1 := killed_integral hB.toIsPreBrownianReal (lam:=lam) hT (e.apos n).le (e.cut n) x n
    have H2 := exit_integral hB.toIsPreBrownianReal (th:=th) (a:=e.a n) (b:=e.b n) hT
      (cutoff_test (e.cut n)) x n
    dsimp only at H1 H2 H
    rw [H1,H2,hx] at H
    exact H
  have llim : Tendsto (fun n => |E*A n - mode m j x|) atTop (𝓝 |E*I - mode m j x|) :=
    ((al.const_mul E).sub_const _).abs
  have rlim : Tendsto (fun n => e.err n+E*Z n) atTop (𝓝 0) := by
    simpa using e.ezero.add (zl.const_mul E)
  have H := le_antisymm (le_of_tendsto_of_tendsto llim rlim bound) (abs_nonneg _)
  have eqn : Real.exp (lam*T)*I = mode m j x := sub_eq_zero.mp (abs_eq_zero.mp H)
  change I = Real.exp (-(lam*T)) * mode m j x
  rw [← eqn,Real.exp_neg]
  field_simp [Real.exp_ne_zero]

end HearingTetrahedra.CrossMoment.OUKillingAction
