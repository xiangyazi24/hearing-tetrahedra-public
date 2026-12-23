import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkSection

/-!
# Global charts from a local diffeomorphism of the directions

A smooth map of the directions with nonzero Jacobian at one direction has a smooth inverse on
the whole space whose values stay near this direction, and a change of variables for functions
with small support. The coordinates are a plane and a line.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.PoleMoment

/-- The plane-and-line coordinates as a triple. -/
def planeTriple (x : Plane × ℝ) : MirrorTriple := ![x.1 0, x.1 1, x.2]

/-- The coordinates are smooth. -/
theorem contDiff_planeTriple : ContDiff ℝ ∞ planeTriple := by
  refine contDiff_pi.mpr fun i => ?_
  have h (j : Fin 2) : ContDiff ℝ ∞ fun x : Plane × ℝ => x.1 j :=
    (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).contDiff.comp contDiff_fst
  fin_cases i
  · exact h 0
  · exact h 1
  · exact contDiff_snd

/-- The integral in the plane-and-line coordinates. -/
theorem integral_planeTriple (f : MirrorTriple → ℂ) (hf : Integrable f) :
    ∫ z, f z = ∫ x : Plane × ℝ, f (planeTriple x) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have h1 : ∫ z, f z = ∫ p : ℝ × (Fin 2 → ℝ), f (e p) := (he.integral_comp' (g := f)).symm
  have h2 : Integrable fun p : ℝ × (Fin 2 → ℝ) => f (e p) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hf
  have h3 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h4 : ∀ (u : ℝ) (w : Plane), e (u, (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm w) =
      planeTriple (w, u) := by
    intro u w
    funext i
    fin_cases i <;> rfl
  have h5 : MeasurePreserving (Prod.map (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm (id : ℝ → ℝ))
      ((volume : Measure Plane).prod (volume : Measure ℝ))
      ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure ℝ)) :=
    h3.prod (MeasurePreserving.id volume)
  have h6 : Integrable fun x : Plane × ℝ => f (planeTriple x) := by
    have h7 := h5.integrable_comp_of_integrable h2.swap
    refine h7.congr (ae_of_all _ fun x => ?_)
    exact congrArg f (h4 x.2 x.1)
  rw [h1, show (∫ p : ℝ × (Fin 2 → ℝ), f (e p)) = ∫ u : ℝ, ∫ w : Fin 2 → ℝ, f (e (u, w)) from
    integral_prod _ h2,
    show (∫ x : Plane × ℝ, f (planeTriple x)) = ∫ u : ℝ, ∫ w : Plane, f (planeTriple (w, u)) from
      integral_prod_symm _ h6]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  refine (h3.integral_comp' (g := fun w : Fin 2 → ℝ => f (e (u, w)))).symm.trans
    (integral_congr_ae (ae_of_all _ fun w => ?_))
  exact congrArg f (h4 u w)

/-- **A smooth global inverse near one direction.** The map `F` sends `v₀` to the origin. At all
directions with the property `G`, which holds near `v₀`, it is smooth with nonzero Jacobian. -/
theorem exists_smooth_inverse {F : MirrorTriple → MirrorTriple} {G : MirrorTriple → Prop}
    {v₀ : MirrorTriple} (hF0 : F v₀ = 0) (hev : ∀ᶠ v in 𝓝 v₀, G v)
    (hsm : ∀ v, G v → ContDiffAt ℝ ∞ F v) (hdet : ∀ v, G v → (fderiv ℝ F v).det ≠ 0) :
    ∃ inv : MirrorTriple → MirrorTriple, ∃ ρ : ℝ, 0 < ρ ∧ ContDiff ℝ ∞ inv ∧ (∀ z, G (inv z)) ∧
      (∀ v ∈ Metric.closedBall v₀ ρ, inv (F v) = v ∧ G v) ∧
      (∀ z, inv z ∈ Metric.closedBall v₀ ρ → F (inv z) = z) ∧
      InjOn F (Metric.closedBall v₀ ρ) := by
  have h0 : G v₀ := hev.self_of_nhds
  have hE : ∀ v, G v → ∃ E : MirrorTriple ≃L[ℝ] MirrorTriple,
      HasFDerivAt F (E : MirrorTriple →L[ℝ] MirrorTriple) v := by
    intro v hv
    have hd : (fderiv ℝ F v).toLinearMap.det ≠ 0 := hdet v hv
    refine ⟨((fderiv ℝ F v).toLinearMap.equivOfDetNeZero hd).toContinuousLinearEquiv, ?_⟩
    have h1 : ((((fderiv ℝ F v).toLinearMap.equivOfDetNeZero
        hd).toContinuousLinearEquiv) : MirrorTriple →L[ℝ] MirrorTriple) = fderiv ℝ F v := by
      ext w i
      rfl
    rw [h1]
    exact ((hsm v hv).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨E₀, hE₀⟩ := hE v₀ h0
  have hstrict : HasStrictFDerivAt F (E₀ : MirrorTriple →L[ℝ] MirrorTriple) v₀ :=
    (hsm v₀ h0).hasStrictFDerivAt' hE₀ (by simp)
  let P := hstrict.toOpenPartialHomeomorph F
  have hP : ⇑P = F := hstrict.toOpenPartialHomeomorph_coe
  have hv₀ : v₀ ∈ P.source := hstrict.mem_toOpenPartialHomeomorph_source
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hev.and (P.open_source.mem_nhds hv₀))
  have himg : IsOpen (P '' Metric.ball v₀ ρ₁) :=
    P.isOpen_image_of_subset_source Metric.isOpen_ball fun v hv => (hball v hv).2
  have h0img : (0 : MirrorTriple) ∈ P '' Metric.ball v₀ ρ₁ :=
    ⟨v₀, Metric.mem_ball_self hρ₁, by rw [hP, hF0]⟩
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.mp himg 0 h0img
  have hr : 0 < η / 4 := by positivity
  obtain ⟨π, hπs, hπid, hπb, hπfar⟩ := exists_retraction hr
  have hpre : ∀ z, P.symm (π z) ∈ Metric.ball v₀ ρ₁ ∧ π z ∈ P.target ∧
      F (P.symm (π z)) = π z := by
    intro z
    have h1 : π z ∈ Metric.ball (0 : MirrorTriple) η := by
      rw [mem_ball_zero_iff]
      exact (hπb z).trans_lt (by linarith)
    obtain ⟨v, hv, h2⟩ := hsub h1
    have hvs := (hball v hv).2
    have h3 : π z ∈ P.target := h2 ▸ P.map_source hvs
    refine ⟨?_, h3, ?_⟩
    · rw [← h2, P.left_inv hvs]
      exact hv
    · rw [← hP]
      exact P.right_inv h3
  have hinv : ContDiff ℝ ∞ fun z => P.symm (π z) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    obtain ⟨h1, h2, -⟩ := hpre z
    have hg := (hball _ h1).1
    obtain ⟨E, hE'⟩ := hE _ hg
    have h3 : ContDiffAt ℝ ∞ P.symm (π z) :=
      P.contDiffAt_symm h2 (f₀' := E) (by rw [hP]; exact hE') (by rw [hP]; exact hsm _ hg)
    exact h3.comp z hπs.contDiffAt
  have hsmall : ∀ᶠ v in 𝓝 v₀, F v 0 ^ 2 + F v 1 ^ 2 + F v 2 ^ 2 < (η / 4) ^ 2 / 2 := by
    have hc : ContinuousAt (fun v => F v 0 ^ 2 + F v 1 ^ 2 + F v 2 ^ 2) v₀ := by
      have h1 : ∀ i : Fin 3, ContinuousAt (fun v => F v i) v₀ := fun i =>
        (continuous_apply i).continuousAt.comp (hsm v₀ h0).continuousAt
      exact (((h1 0).pow 2).add ((h1 1).pow 2)).add ((h1 2).pow 2)
    refine hc.eventually_lt continuousAt_const ?_
    rw [hF0]
    have h2 : (0 : ℝ) < (η / 4) ^ 2 / 2 := by positivity
    simpa using h2
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp
    (hsmall.and (Metric.ball_mem_nhds v₀ hρ₁))
  have hsub₂ : ∀ v ∈ Metric.closedBall v₀ (ρ₂ / 2),
      (F v 0 ^ 2 + F v 1 ^ 2 + F v 2 ^ 2 < (η / 4) ^ 2 / 2) ∧ v ∈ Metric.ball v₀ ρ₁ :=
    fun v hv => hball₂ v (Metric.closedBall_subset_ball (by linarith) hv)
  have hleft : ∀ v ∈ Metric.closedBall v₀ (ρ₂ / 2), P.symm (π (F v)) = v := by
    intro v hv
    obtain ⟨h1, h2⟩ := hsub₂ v hv
    rw [hπid (F v) (by nlinarith), ← hP]
    exact P.left_inv (hball v h2).2
  refine ⟨fun z => P.symm (π z), ρ₂ / 2, by positivity, hinv, fun z => (hball _ (hpre z).1).1,
    fun v hv => ⟨hleft v hv, (hball v (hsub₂ v hv).2).1⟩, fun z hz => ?_, ?_⟩
  · have h1 := (hsub₂ _ hz).1
    rw [(hpre z).2.2] at h1
    exact (hpre z).2.2.trans (hπfar z h1.le)
  · intro v hv w hw hvw
    change F v = F w at hvw
    rw [← hleft v hv, ← hleft w hw, hvw]

/-- **A chart with plane-and-line coordinates.** The modulus of the Jacobian of `F` is the smooth
positive function `D`. The chart inverts `F` on a ball, which it reaches only from a compact set,
and has the density `1 / D`. -/
theorem exists_plane_chart {F : MirrorTriple → MirrorTriple} {G : MirrorTriple → Prop}
    {D : MirrorTriple → ℝ} {v₀ : MirrorTriple} (hF0 : F v₀ = 0) (hev : ∀ᶠ v in 𝓝 v₀, G v)
    (hsm : ∀ v, G v → ContDiffAt ℝ ∞ F v) (hDs : ∀ v, G v → ContDiffAt ℝ ∞ D v)
    (hD : ∀ v, G v → 0 < D v ∧ |(fderiv ℝ F v).det| = D v) :
    ∃ χ : Plane × ℝ → MirrorTriple, ∃ ρ : ℝ, 0 < ρ ∧ ContDiff ℝ ∞ χ ∧ (∀ x, G (χ x)) ∧
      ContDiff ℝ ∞ (fun x => (((D (χ x))⁻¹ : ℝ) : ℂ)) ∧
      (∀ v ∈ Metric.closedBall v₀ ρ, ∀ x, F v = planeTriple x → χ x = v) ∧
      (∀ x, χ x ∈ Metric.closedBall v₀ ρ → F (χ x) = planeTriple x) ∧
      (∃ C : Set (Plane × ℝ), IsCompact C ∧ ∀ x, χ x ∈ Metric.closedBall v₀ ρ → x ∈ C) ∧
      ∀ f : MirrorTriple → ℂ, Continuous f → (∀ v ∉ Metric.closedBall v₀ ρ, f v = 0) →
        ∫ v, f v = ∫ x, (((D (χ x))⁻¹ : ℝ) : ℂ) * f (χ x) := by
  obtain ⟨inv, ρ, hρ, hinv, hgood, hleft, hright, hinj⟩ := exists_smooth_inverse hF0 hev hsm
    fun v hv h => by
      have h1 := hD v hv
      rw [h, abs_zero] at h1
      exact h1.1.ne h1.2
  let U : Set MirrorTriple := Metric.closedBall v₀ ρ
  let J₀ : MirrorTriple → ℝ := fun z => (D (inv z))⁻¹
  have hJ₀ : ContDiff ℝ ∞ J₀ := contDiff_iff_contDiffAt.mpr fun z =>
    ((hDs _ (hgood z)).comp z hinv.contDiffAt).inv (hD _ (hgood z)).1.ne'
  have hFc : ContinuousOn F U := fun v hv =>
    (hsm v (hleft v hv).2).continuousAt.continuousWithinAt
  let back : MirrorTriple → Plane × ℝ := fun z => (!₂[z 0, z 1], z 2)
  have hback : Continuous back := by
    refine Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
      (continuous_apply 2)
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
  have hbackT : ∀ x, back (planeTriple x) = x := by
    intro x
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> rfl
  have hFU : IsCompact (F '' U) := (isCompact_closedBall _ _).image_of_continuousOn hFc
  refine ⟨fun x => inv (planeTriple x), ρ, hρ, hinv.comp contDiff_planeTriple, fun x => hgood _,
    Complex.ofRealCLM.contDiff.comp (hJ₀.comp contDiff_planeTriple), fun v hv x hx => ?_,
    fun x hx => hright _ hx, ⟨back '' (F '' U), hFU.image hback, fun x hx =>
      ⟨planeTriple x, ⟨_, hx, hright _ hx⟩, hbackT x⟩⟩, fun f hf hfs => ?_⟩
  · beta_reduce
    rw [← hx]
    exact (hleft v hv).1
  have hfU : ∀ v, f v ≠ 0 → v ∈ U := fun v hv => by
    by_contra h
    exact hv (hfs v h)
  let H : MirrorTriple → ℂ := fun z => ((J₀ z : ℝ) : ℂ) * f (inv z)
  have hHs : ∀ z, H z ≠ 0 → z ∈ F '' U := fun z hz => by
    have h1 := hfU _ (right_ne_zero_of_mul hz)
    exact ⟨inv z, h1, hright z h1⟩
  have hHc : Continuous H :=
    (Complex.continuous_ofReal.comp hJ₀.continuous).mul (hf.comp hinv.continuous)
  have hHi : Integrable H := by
    refine hHc.integrable_of_hasCompactSupport (HasCompactSupport.intro hFU fun z hz => ?_)
    by_contra h1
    exact hz (hHs z h1)
  have hd : ∀ v ∈ U, HasFDerivWithinAt F (fderiv ℝ F v) U v := fun v hv =>
    ((hsm v (hleft v hv).2).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have h2 := integral_image_eq_integral_abs_det_fderiv_smul volume
    (s := U) measurableSet_closedBall hd hinj H
  refine Eq.trans ?_ (integral_planeTriple H hHi)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := F '' U) (f := H) fun z hz => by
    by_contra h3
    exact hz (hHs z h3), h2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := f) fun v hv => by
      by_contra h3
      exact hv (hfU v h3)]
  refine setIntegral_congr_fun measurableSet_closedBall fun v hv => ?_
  have h3 := hD v (hleft v hv).2
  have h4 : inv (F v) = v := (hleft v hv).1
  change f v = |(fderiv ℝ F v).det| • (((J₀ (F v) : ℝ) : ℂ) * f (inv (F v)))
  simp only [J₀, h4]
  rw [h3.2, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h3.1.ne',
    Complex.ofReal_one, one_mul]

end HearingTetrahedra.Wave.PoleMoment
