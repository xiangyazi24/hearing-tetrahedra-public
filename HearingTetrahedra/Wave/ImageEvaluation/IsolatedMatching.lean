import HearingTetrahedra.Wave.ImageEvaluation.IsolatedPhase
import HearingTetrahedra.Wave.ImageEvaluation.LawMatching

/-!
# The oscillatory integral of a model amplitude at an isolated closed line

The model amplitude is a product of cutoffs in the coordinates of the line, a step function of two
marks along the line and a law of the delays. Its oscillatory integral is evaluated exactly up to
rapid decay: the transverse positions match the transverse covectors, the integral of the step along
the line is a linear function of the transverse position, and the longitudinal covector pairs with
the total delay. The result is a constant multiple of the pure oscillation.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

private theorem slice_facts' {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [R1Space B]
    {H : A × B → ℂ} (hH : Continuous H) (hc : HasCompactSupport H)
    (a : A) : Continuous (fun b => H (a, b)) ∧ HasCompactSupport fun b => H (a, b) :=
  ⟨hH.comp (by fun_prop), HasCompactSupport.intro (hc.isCompact.image continuous_snd) fun _ hb =>
    image_eq_zero_of_notMem_tsupport fun h => hb ⟨_, h, rfl⟩⟩

section Iterated

variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] [NormedAddCommGroup C]
  [NormedSpace ℝ C] [FiniteDimensional ℝ C] [MeasurableSpace C] [BorelSpace C]

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
private theorem integral_iterated (α : Measure A) [IsFiniteMeasureOnCompacts α] [SFinite α]
    (β : Measure B) [IsFiniteMeasureOnCompacts β] [SFinite β] (γ : Measure C)
    [IsFiniteMeasureOnCompacts γ] [SFinite γ] {H : A × (B × (C × ℝ)) → ℂ} (hH : Continuous H)
    (hc : HasCompactSupport H) :
    ∫ p, H p ∂(α.prod (β.prod (γ.prod volume))) =
      ∫ a, ∫ b, ∫ c, ∫ d, H (a, (b, (c, d))) ∂volume ∂γ ∂β ∂α := by
  rw [integral_prod _ (hH.integrable_of_hasCompactSupport hc)]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  obtain ⟨h1, h2⟩ := slice_facts' hH hc a
  beta_reduce
  rw [integral_prod _ (h1.integrable_of_hasCompactSupport h2)]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  obtain ⟨h3, h4⟩ := slice_facts' h1 h2 b
  exact integral_prod _ (h3.integrable_of_hasCompactSupport h4)

end Iterated

variable {m : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The coordinates of the covectors, the marks and the delays near a closed line: the length of the
covector and the delays, the transverse position, the transverse covector and the position along the
line. -/
def lineCoordinates (E F : (W × ℝ) ≃L[ℝ] (Fin (m + 1) → Point)) :
    ((ℝ × (Fin (m + 1) → ℝ)) × (W × (W × ℝ))) ≃L[ℝ] (Fin (m + 1) → Point) × MarkedPoint m :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (F (p.2.2.1, p.1.1), (E (p.2.1, p.2.2.2), p.1.2))
      invFun := fun q => (((F.symm q.1).2, q.2.2), ((E.symm q.2.1).1,
        ((F.symm q.1).1, (E.symm q.2.1).2)))
      map_add' := fun p q => by
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · exact F.map_add (p.2.2.1, p.1.1) (q.2.2.1, q.1.1)
        · exact E.map_add (p.2.1, p.2.2.2) (q.2.1, q.2.2.2)
      map_smul' := fun c p => by
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · exact F.map_smul c (p.2.2.1, p.1.1)
        · exact E.map_smul c (p.2.1, p.2.2.2)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }

/-- The coordinates in terms of the coordinates of the positions and of the covectors. -/
theorem lineCoordinates_apply (E F : (W × ℝ) ≃L[ℝ] (Fin (m + 1) → Point))
    (p : (ℝ × (Fin (m + 1) → ℝ)) × (W × (W × ℝ))) :
    lineCoordinates E F p = (F (p.2.2.1, p.1.1), (E (p.2.1, p.2.2.2), p.1.2)) := rfl

/-- The amplitude in the covectors and the delays: cutoffs near the direction of the line and a law
of the delays. -/
def covectorAmplitude (β : W → ℝ) (β₁ : ℝ → ℝ) (h : (Fin (m + 1) → ℝ) → ℂ)
    (z : W × (ℝ × (Fin (m + 1) → ℝ))) : ℂ := ((β z.1 * β₁ z.2.1 : ℝ) : ℂ) * h z.2.2

/-- The model amplitude: cutoffs of the covectors and of the positions in the coordinates of the
line, a function `step` of the positions, and a law of the delays. -/
def modelAmplitude (E F : (W × ℝ) ≃L[ℝ] (Fin (m + 1) → Point)) (β : W → ℝ) (β₁ : ℝ → ℝ)
    (h : (Fin (m + 1) → ℝ) → ℂ) (a : W → ℝ) (l : ℝ → ℝ) (step : (Fin (m + 1) → Point) → ℝ)
    (q : (Fin (m + 1) → Point) × MarkedPoint m) : ℂ :=
  covectorAmplitude β β₁ h ((F.symm q.1).1, ((F.symm q.1).2, q.2.2)) *
    ((a (E.symm q.2.1).1 * (l (E.symm q.2.1).2 * step q.2.1) : ℝ) : ℂ)

variable {M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point} {N : Point → ℝ} {ν : Fin (m + 1) → Point}
  {E F : (W × ℝ) ≃L[ℝ] (Fin (m + 1) → Point)} {β : W → ℝ} {β₁ : ℝ → ℝ}
  {h : (Fin (m + 1) → ℝ) → ℂ} {a : W → ℝ} {l : ℝ → ℝ} {step : (Fin (m + 1) → Point) → ℝ}

omit [FiniteDimensional ℝ W] in
/-- The amplitude in the covectors is smooth with compact support. -/
theorem covectorAmplitude_facts (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β)
    (hβ₁ : ContDiff ℝ ∞ β₁) (hβ₁c : HasCompactSupport β₁) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) : ContDiff ℝ ∞ (covectorAmplitude β β₁ h) ∧
      HasCompactSupport (covectorAmplitude β β₁ h) := by
  constructor
  · exact (Complex.ofRealCLM.contDiff.comp ((hβ.comp contDiff_fst).mul
      (hβ₁.comp (by fun_prop)))).mul
      (hh.comp (by fun_prop))
  · refine HasCompactSupport.intro (hβc.isCompact.prod (hβ₁c.isCompact.prod hhc.isCompact))
      fun z hz => ?_
    simp only [mem_prod, not_and_or] at hz
    rcases hz with hz | hz | hz <;>
      simp [covectorAmplitude, image_eq_zero_of_notMem_tsupport hz]

omit [FiniteDimensional ℝ W] in
/-- The model amplitude is smooth with compact support. -/
theorem modelAmplitude_facts (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β)
    (hβ₁ : ContDiff ℝ ∞ β₁) (hβ₁c : HasCompactSupport β₁) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hl : ContDiff ℝ ∞ l) (hlc : HasCompactSupport l) (hstep : ContDiff ℝ ∞ step) :
    ContDiff ℝ ∞ (modelAmplitude E F β β₁ h a l step) ∧
      HasCompactSupport (modelAmplitude E F β β₁ h a l step) := by
  have h1 := (covectorAmplitude_facts hβ hβc hβ₁ hβ₁c hh hhc).1
  have hE : ContDiff ℝ ∞ fun q : (Fin (m + 1) → Point) × MarkedPoint m => E.symm q.2.1 :=
    E.symm.contDiff.comp (by fun_prop)
  have hF : ContDiff ℝ ∞ fun q : (Fin (m + 1) → Point) × MarkedPoint m => F.symm q.1 :=
    F.symm.contDiff.comp (by fun_prop)
  constructor
  · exact (h1.comp (hF.fst.prodMk (hF.snd.prodMk (by fun_prop)))).mul
      (Complex.ofRealCLM.contDiff.comp ((ha.comp hE.fst).mul ((hl.comp hE.snd).mul
        (hstep.comp (by fun_prop)))))
  · refine HasCompactSupport.intro (((hβc.isCompact.prod hβ₁c.isCompact).image F.continuous).prod
      (((hac.isCompact.prod hlc.isCompact).image E.continuous).prod hhc.isCompact)) fun q hq => ?_
    by_contra hne
    have hne' := mul_ne_zero_iff.mp hne
    have h2 := mul_ne_zero_iff.mp hne'.1
    have h3 := mul_ne_zero_iff.mp (Complex.ofReal_ne_zero.mp h2.1)
    have h4 := mul_ne_zero_iff.mp (Complex.ofReal_ne_zero.mp hne'.2)
    have h5 := mul_ne_zero_iff.mp h4.2
    exact hq ⟨⟨F.symm q.1, ⟨subset_tsupport _ h3.1, subset_tsupport _ h3.2⟩, F.apply_symm_apply _⟩,
      ⟨⟨E.symm q.2.1, ⟨subset_tsupport _ h4.1, subset_tsupport _ h5.1⟩, E.apply_symm_apply _⟩,
        subset_tsupport _ h2.2⟩⟩

variable [MeasurableSpace W] [BorelSpace W]

/-- The oscillatory integral of the model amplitude is, up to a constant, an integral over the
transverse positions of a superposition of plane waves with a linear amplitude. -/
theorem exists_model_integral (hN : ContDiff ℝ ∞ N) (hN1 : ∀ v : Point, 1 / 2 < ‖v‖ → N v = ‖v‖)
    (hEF : ∀ y t w u, ∑ j, ⟪F (w, u) j, (M j).linearIsometryEquiv (E (y, t) (j + 1)) - E (y, t) j⟫ =
      ⟪w, y⟫) (hbig : ∀ w u, β w ≠ 0 → β₁ u ≠ 0 → ∀ j, 1 / 2 < ‖F (w, u) j‖)
    (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β)
    (hβ₁ : ContDiff ℝ ∞ β₁) (hβ₁c : HasCompactSupport β₁) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hl : ContDiff ℝ ∞ l) (hlc : HasCompactSupport l) (hstep : ContDiff ℝ ∞ step) {c₀ : ℝ} {e : W}
    (hint : ∀ y, a y ≠ 0 → ∫ t, l t * step (E (y, t)) = c₀ + ⟪y, e⟫) :
    ∃ c : ℝ, ∀ k : ℝ, ∫ p, wave k (chainPhase M p) * modelAmplitude E F β β₁ h a l step p =
      c * ∫ q : ℝ × (Fin (m + 1) → ℝ), ∫ y, (a y : ℂ) * (((c₀ + ⟪y, e⟫ : ℝ) : ℂ) *
        planeSum (linePhase M N F) (covectorAmplitude β β₁ h) k y q) := by
  have hvol := isAddHaarMeasure_tuples m
  have hvol₁ := isAddHaarMeasure_delays m
  have hvol₂ : (volume : Measure (ℝ × (Fin (m + 1) → ℝ))).IsAddHaarMeasure := by
    have a1 : MeasurableAdd (Fin (m + 1) → ℝ) := inferInstance
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hvol₃ : ((volume : Measure W).prod (volume : Measure ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hvol₄ : ((volume : Measure W).prod
      ((volume : Measure W).prod (volume : Measure ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hvol₅ : ((volume : Measure (ℝ × (Fin (m + 1) → ℝ))).prod ((volume : Measure W).prod
      ((volume : Measure W).prod (volume : Measure ℝ)))).IsAddHaarMeasure := by
    have a1 : MeasurableAdd (ℝ × (Fin (m + 1) → ℝ)) := inferInstance
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hvol₆ : ((volume : Measure (Fin (m + 1) → Point)).prod
      (volume : Measure (Fin (m + 1) → ℝ))).IsAddHaarMeasure := by
    have a1 : MeasurableAdd (Fin (m + 1) → Point) := inferInstance
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hvol₇ : ((volume : Measure (Fin (m + 1) → Point)).prod
      ((volume : Measure (Fin (m + 1) → Point)).prod
        (volume : Measure (Fin (m + 1) → ℝ)))).IsAddHaarMeasure := by
    have a1 : MeasurableAdd (Fin (m + 1) → Point) := inferInstance
    exact Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨c, hc⟩ := exists_integral_coordinates
    ((volume : Measure (ℝ × (Fin (m + 1) → ℝ))).prod ((volume : Measure W).prod
      ((volume : Measure W).prod (volume : Measure ℝ))))
    ((volume : Measure (Fin (m + 1) → Point)).prod ((volume : Measure (Fin (m + 1) → Point)).prod
      (volume : Measure (Fin (m + 1) → ℝ)))) (lineCoordinates E F)
  refine ⟨c, fun k => ?_⟩
  refine (hc _).trans ?_
  congr 1
  let Φ := linePhase M N F
  let G := covectorAmplitude β β₁ h
  have hΦ : Continuous Φ := (contDiff_linePhase hN).continuous
  let H : (ℝ × (Fin (m + 1) → ℝ)) × (W × (W × ℝ)) → ℂ := fun p =>
    wave k (⟪p.2.1, p.2.2.1⟫ + Φ (p.2.2.1, p.1)) * (G (p.2.2.1, p.1) *
      ((a p.2.1 * (l p.2.2.2 * step (E (p.2.1, p.2.2.2))) : ℝ) : ℂ))
  have hpt (p) : wave k (chainPhase M (lineCoordinates E F p)) *
      modelAmplitude E F β β₁ h a l step (lineCoordinates E F p) = H p := by
    obtain ⟨⟨u, s⟩, y, w, t⟩ := p
    rw [lineCoordinates_apply]
    simp only [modelAmplitude, ContinuousLinearEquiv.symm_apply_apply, H]
    by_cases hw : β w = 0
    · simp [G, covectorAmplitude, hw]
    by_cases hu : β₁ u = 0
    · simp [G, covectorAmplitude, hu]
    rw [chainPhase_coordinates hN1 hEF y w t u s (hbig w u hw hu)]
  have hmodel := modelAmplitude_facts (E := E) (F := F) hβ hβc hβ₁ hβ₁c hh hhc ha hac hl hlc hstep
  have hG := covectorAmplitude_facts hβ hβc hβ₁ hβ₁c hh hhc
  have hHc : Continuous H :=
    ((contDiff_wave k).continuous.comp ((Continuous.inner (by fun_prop) (by fun_prop)).add
      (hΦ.comp (by fun_prop)))).mul ((hG.1.continuous.comp (by fun_prop)).mul
        (Complex.continuous_ofReal.comp ((ha.continuous.comp (by fun_prop)).mul
          ((hl.continuous.comp (by fun_prop)).mul (hstep.continuous.comp
            (E.continuous.comp (by fun_prop)))))))
  have hHs : HasCompactSupport H := by
    have h1 : HasCompactSupport fun p =>
        modelAmplitude E F β β₁ h a l step (lineCoordinates E F p) :=
      hmodel.2.comp_homeomorph (lineCoordinates E F).toHomeomorph
    have h2 : H = fun p => wave k (chainPhase M (lineCoordinates E F p)) *
        modelAmplitude E F β β₁ h a l step (lineCoordinates E F p) := funext fun p => (hpt p).symm
    rw [h2]
    exact h1.mul_left
  simp only [hpt]
  rw [integral_iterated _ _ _ hHc hHs]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  rw [planeSum, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  beta_reduce
  have h3 (t : ℝ) : H (q, (y, (w, t))) = wave k (⟪y, w⟫ + Φ (w, q)) * G (w, q) * a y *
      ((l t * step (E (y, t)) : ℝ) : ℂ) := by
    simp only [H]
    push_cast
    ring
  simp only [h3]
  rw [integral_const_mul, integral_complex_ofReal]
  by_cases hy : a y = 0
  · simp [hy]
  · rw [hint y hy]
    ring

/-- **Exact evaluation of the model amplitude.** The oscillatory integral of the model amplitude,
with the power of the frequency from the scaling of the covectors, is a constant multiple of the
pure oscillation up to rapid decay. -/
theorem exists_model_asymptotics (hN : ContDiff ℝ ∞ N)
    (hN1 : ∀ v : Point, 1 / 2 < ‖v‖ → N =ᶠ[𝓝 v] fun w => ‖w‖) (hF : ∀ t, F (0, t) = t • ν)
    (hν : ∀ j, ‖ν j‖ = 1)
    (hEF : ∀ y t w u, ∑ j, ⟪F (w, u) j, (M j).linearIsometryEquiv (E (y, t) (j + 1)) - E (y, t) j⟫ =
      ⟪w, y⟫) (hbig : ∀ w u, β w ≠ 0 → β₁ u ≠ 0 → ∀ j, 1 / 2 < ‖F (w, u) j‖)
    (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β) (hβ0 : β =ᶠ[𝓝 0] 1)
    (hβ₁ : ContDiff ℝ ∞ β₁) (hβ₁c : HasCompactSupport β₁) (hβ₁0 : β₁ =ᶠ[𝓝 1] 1)
    (hhalf : ∀ u, β₁ u ≠ 0 → 1 / 2 < u)
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) {r R : ℝ} (hr : 0 ≤ r) (hR : r < R)
    (hslope : ∀ z ∈ tsupport (covectorAmplitude β β₁ h), ‖fderiv ℝ (linePhase M N F) z‖ ≤ r)
    (hone : ∀ y, ‖y‖ < R → a y = 1) (hl : ContDiff ℝ ∞ l) (hlc : HasCompactSupport l)
    (hstep : ContDiff ℝ ∞ step) {c₀ : ℝ} {e : W}
    (hint : ∀ y, a y ≠ 0 → ∫ t, l t * step (E (y, t)) = c₀ + ⟪y, e⟫) :
    ∃ C : ℂ, RapidDecay fun k => (k : ℂ) ^ (finrank ℝ (Fin (m + 1) → Point)) *
      (∫ p, wave k (chainPhase M p) * modelAmplitude E F β β₁ h a l step p) -
        C * wave k (lineLength M ν) := by
  have hN2 (v : Point) (hv : 1 / 2 < ‖v‖) : N v = ‖v‖ := (hN1 v hv).self_of_nhds
  obtain ⟨c, hc⟩ := exists_model_integral (M := M) hN hN2 hEF hbig hβ hβc hβ₁ hβ₁c hh hhc ha hac hl
    hlc hstep hint
  obtain ⟨hG, hGc⟩ := covectorAmplitude_facts hβ hβc hβ₁ hβ₁c hh hhc
  have hflat (q) : firstDeriv (covectorAmplitude β β₁ h) e (0, q) = 0 := by
    refine (hasDerivAt_line hG e 0 q).unique ?_
    have h1 : Tendsto (fun t : ℝ => (0 : W) + t • e) (𝓝 0) (𝓝 0) := by
      have h2 : Continuous fun t : ℝ => (0 : W) + t • e := by fun_prop
      simpa using h2.tendsto 0
    refine (hasDerivAt_const (0 : ℝ) (covectorAmplitude β β₁ h (0, q))).congr_of_eventuallyEq ?_
    filter_upwards [h1.eventually hβ0] with t ht
    simp only [covectorAmplitude, ht, hβ0.self_of_nhds, Pi.one_apply]
  have hmatch := rapidDecay_linear_matching (μ := volume) (Φ := linePhase M N F)
    (a := fun y => (a y : ℂ)) (contDiff_linePhase hN) hG hGc
    (Complex.continuous_ofReal.comp ha.continuous) (hac.comp_left Complex.ofReal_zero) hr hR
    (fun z hz e => by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 : ‖(e, (0 : ℝ × (Fin (m + 1) → ℝ)))‖ = ‖e‖ := by simp [Prod.norm_def]
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hslope z hz) (norm_nonneg _))
    (fun y hy => by rw [hone y hy, Complex.ofReal_one]) c₀ e hflat
  let κ : (Fin (m + 1) → ℝ) → ℝ := fun s =>
    c₀ - ∑ j, (⟪F (e, 0) j, M j 0⟫ - s j * ⟪ν j, F (e, 0) j⟫)
  have hκ : ContDiff ℝ ∞ κ := by
    refine contDiff_const.sub (ContDiff.sum fun j _ => contDiff_const.sub (ContDiff.mul ?_ ?_))
    · fun_prop
    · exact contDiff_const
  obtain ⟨δ, hδ, hδ1⟩ := Metric.eventually_nhds_iff.mp hβ₁0
  obtain ⟨C, hC⟩ := rapidDecay_law_matching (h := fun s => (κ s : ℂ) * h s)
    (b := fun u => (β₁ u : ℂ)) ((Complex.ofRealCLM.contDiff.comp hκ).mul hh) hhc.mul_left
    (Complex.continuous_ofReal.comp hβ₁.continuous) (hβ₁c.comp_left Complex.ofReal_zero) hδ
    (fun u hu => by
      have h1 : β₁ u = 1 := hδ1 (by rwa [Real.dist_eq])
      rw [h1, Complex.ofReal_one]) (lineLength M ν)
  have hread (k : ℝ) : ∫ q : ℝ × (Fin (m + 1) → ℝ), wave k (linePhase M N F (0, q)) *
      (((c₀ - firstDeriv (linePhase M N F) e (0, q) : ℝ) : ℂ) * covectorAmplitude β β₁ h (0, q)) =
        ∫ q : ℝ × (Fin (m + 1) → ℝ), wave k (lineLength M ν + (1 - q.1) *
          (∑ j, q.2 j - lineLength M ν)) * ((β₁ q.1 : ℂ) * ((κ q.2 : ℂ) * h q.2)) := by
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    obtain ⟨u, s⟩ := q
    by_cases hu : β₁ u = 0
    · simp [covectorAmplitude, hu]
    · have h1 : β 0 = 1 := hβ0.self_of_nhds
      simp only [linePhase_zero hF hν hN2 (hhalf u hu),
        firstDeriv_linePhase hF hν hN hN1 (hhalf u hu),
        covectorAmplitude, h1, one_mul, κ]
      ring
  simp only [hread] at hmatch
  have hdim : finrank ℝ (Fin (m + 1) → Point) = finrank ℝ W + 1 := by
    rw [← E.toLinearEquiv.finrank_eq, finrank_prod, finrank_self]
  have h1 := (rapidDecay_const_mul (c : ℂ) (rapidDecay_pow_mul (finrank ℝ W + 1) hmatch)).add
    (rapidDecay_const_mul ((c : ℂ) * (2 * Real.pi) ^ finrank ℝ W) (rapidDecay_pow_mul 1 hC))
  refine ⟨c * (2 * Real.pi) ^ (finrank ℝ W + 1) * C, fun N => ?_⟩
  obtain ⟨D, hD⟩ := h1 N
  refine ⟨D, ?_⟩
  filter_upwards [hD, eventually_gt_atTop 0] with k hk hk0
  refine (congrArg norm ?_).trans_le hk
  have hk1 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
  have h2 : (((2 * Real.pi / k : ℝ) : ℂ)) = 2 * Real.pi / k := by push_cast; rfl
  beta_reduce
  rw [hdim, hc k, h2, div_pow]
  field_simp
  ring

end HearingTetrahedra.Wave.ImageEvaluation
