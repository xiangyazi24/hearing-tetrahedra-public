import HearingTetrahedra.Wave.PeriodicTrace.GapExchange
import HearingTetrahedra.Wave.LocalModel.CosineTransform
import HearingTetrahedra.Wave.LocalModel.LaplaceSupport
import HearingTetrahedra.Wave.LocalModel.WeightedDecay

/-!
# Local comparison of wave cosines

A family of modes represents the Dirichlet form of an open set if its spectral integrals of the
resolvent factor are the weak resolvents of the form. If two families represent the forms of two
open sets which agree in an open set `O`, their wave cosines agree on functions supported in `C`
up to every time `r` for which `O` contains the closed `r`-neighborhood of `C`. This is finite
propagation speed together with uniqueness of the wave evolution.
-/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

/-- A family of modes represents the Dirichlet form of the open set `U`: the coefficients
of square integrable functions of bounded support are square integrable, and the spectral
integral of `(ω² + l²)⁻¹` is the weak resolvent. -/
structure Represents (F : GapModes) (U : Opens Point) : Prop where
  /-- Square integrability of the coefficients. -/
  bessel : ∀ u : Point → ℂ, MemLp u 2 volume →
    (∃ R, Function.support u ⊆ Metric.closedBall 0 R) →
    Integrable (fun a => ‖F.coefficient u a‖ ^ 2) F.measure
  /-- The spectral integral is the weak resolvent. -/
  resolvent : ∀ l : ℝ, 1 ≤ l → ∀ (u v : Point → ℂ) (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume), (∃ R, Function.support u ⊆ Metric.closedBall 0 R) →
    (∃ R, Function.support v ⊆ Metric.closedBall 0 R) →
    ∃ (w : Ambient ℂ) (G : Ambient Jet), Resolves U l (hu.toLp u) w G ∧
      ∫ a, (((F.frequency a ^ 2 + l ^ 2)⁻¹ : ℝ) : ℂ) *
        (F.coefficient u a * conj (F.coefficient v a)) ∂F.measure = ⟪hv.toLp v, w⟫_ℂ

/-- Coefficients depend measurably on the mode. -/
theorem measurable_coefficient (F : GapModes) {u : Point → ℂ} (hu : MemLp u 2 volume) :
    AEStronglyMeasurable (F.coefficient u) F.measure := by
  have h1 : AEStronglyMeasurable (fun q : ModeIndex × Point => conj (F.mode q.1 q.2) * u q.2)
      (F.measure.prod volume) :=
    (Complex.continuous_conj.measurable.comp F.measurable_mode).aestronglyMeasurable.mul
      hu.aestronglyMeasurable.comp_snd
  exact h1.integral_prod_right'

/-- The product of the coefficients of two functions is integrable. -/
theorem Represents.integrable {F : GapModes} {U : Opens Point} (h : Represents F U)
    {u v : Point → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hu' : ∃ R, Function.support u ⊆ Metric.closedBall 0 R)
    (hv' : ∃ R, Function.support v ⊆ Metric.closedBall 0 R) :
    Integrable (fun a => F.coefficient u a * conj (F.coefficient v a)) F.measure := by
  refine ((h.bessel u hu hu').add (h.bessel v hv hv')).mono'
    ((measurable_coefficient F hu).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (measurable_coefficient F hv)))
    (.of_forall fun a => ?_)
  rw [norm_mul, RCLike.norm_conj]
  change _ ≤ ‖F.coefficient u a‖ ^ 2 + ‖F.coefficient v a‖ ^ 2
  nlinarith [sq_nonneg (‖F.coefficient u a‖ - ‖F.coefficient v a‖),
    sq_nonneg ‖F.coefficient u a‖, sq_nonneg ‖F.coefficient v a‖]

/-- Finite propagation speed and uniqueness: two families that represent the Dirichlet
forms of open sets agreeing in `O` have the same wave cosines on functions supported in
`C` up to time `r`, if `O` contains the closed `r`-neighborhood of `C`. -/
theorem sameWaves_of_represents {F G : GapModes} {U U' : Opens Point} (hF : Represents F U)
    (hG : Represents G U') {O C : Set Point} (hO : IsOpen O)
    (hU : (U : Set Point) ∩ O = (U' : Set Point) ∩ O) (hC : IsCompact C) {r : ℝ}
    (hr : 0 ≤ r) (hCO : Metric.cthickening r C ⊆ O) : SameWaves F G C r := by
  intro s hs u v hu hv huC hv'
  rcases C.eq_empty_or_nonempty with rfl | hne
  · have h0 : u = 0 := Function.support_eq_empty_iff.mp (subset_empty_iff.mp huC)
    have h1 (H : GapModes) : H.cosinePairing s 0 v = 0 := by
      simp [GapModes.cosinePairing, GapModes.coefficient]
    rw [h0, h1, h1]
  obtain ⟨δ, hδ, hδO⟩ := hC.cthickening.exists_cthickening_subset_open hO hCO
  rw [cthickening_cthickening hδ.le hr] at hδO
  have hu' : ∃ R, Function.support u ⊆ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : Point)
    exact ⟨R, huC.trans hR⟩
  have iF := hF.integrable hu hv hu' hv'
  have iG := hG.integrable hu hv hu' hv'
  let ρ : ℝ := r + δ / 2
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ : ρ < δ + r := by
    change r + δ / 2 < δ + r
    linarith
  obtain ⟨D, hD0, hD⟩ := exists_resolvent_comparison hO hU hC hne hρ0 hρ hδO
  let f : ℝ → ℂ := fun t => F.cosinePairing t u v - G.cosinePairing t u v
  have hfc : Continuous f :=
    (continuous_integral_cos F.measurable_frequency iF).sub
      (continuous_integral_cos G.measurable_frequency iG)
  have hfb (t : ℝ) : ‖f t‖ ≤ (∫ a, ‖F.coefficient u a * conj (F.coefficient v a)‖ ∂F.measure) +
      ∫ a, ‖G.coefficient u a * conj (G.coefficient v a)‖ ∂G.measure :=
    (norm_sub_le _ _).trans
      (add_le_add (norm_integral_cos_le _ _ t iF) (norm_integral_cos_le _ _ t iG))
  have hlap (l : ℝ) (hl : 1 ≤ l) : ‖∫ t in Ioi (0 : ℝ), (Real.exp (-l * t) : ℂ) * f t‖ ≤
      (‖hv.toLp v‖ * D * ‖hu.toLp u‖) * l * Real.exp (-l * ρ) := by
    have hl0 : 0 < l := one_pos.trans_le hl
    obtain ⟨w, A, hw, hwv⟩ := hF.resolvent l hl u v hu hv hu' hv'
    obtain ⟨w', A', hw', hwv'⟩ := hG.resolvent l hl u v hu hv hu' hv'
    have hint (H : GapModes)
        (iH : Integrable (fun a => H.coefficient u a * conj (H.coefficient v a)) H.measure) :
        IntegrableOn (fun t : ℝ => (Real.exp (-l * t) : ℂ) * H.cosinePairing t u v) (Ioi 0) := by
      have h1 : IntegrableOn (fun t : ℝ => (Real.exp (-l * t) : ℂ)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl0) 0).ofReal
      exact h1.mul_bdd
        (continuous_integral_cos H.measurable_frequency iH).aestronglyMeasurable
        (.of_forall fun t => norm_integral_cos_le _ _ t iH)
    have h2 : ∫ t in Ioi (0 : ℝ), (Real.exp (-l * t) : ℂ) * f t =
        l * ⟪hv.toLp v, w - w'⟫_ℂ := by
      simp only [f, mul_sub]
      rw [integral_sub (hint F iF) (hint G iG), inner_sub_right, mul_sub, ← hwv, ← hwv']
      exact congrArg₂ (· - ·) (laplace_integral_cos F.measurable_frequency iF hl0)
        (laplace_integral_cos G.measurable_frequency iG hl0)
    have h3 : ∀ᵐ x, x ∉ C → hu.toLp u x = 0 := by
      filter_upwards [hu.coeFn_toLp] with x hx hxC
      rw [hx]
      exact Function.notMem_support.mp fun h => hxC (huC h)
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le]
    calc
      _ ≤ l * (‖hv.toLp v‖ * (D * Real.exp (-l * ρ) * ‖hu.toLp u‖)) :=
        mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hD l hl _ w w' A A' h3 hw hw') (norm_nonneg _))) hl0.le
      _ = _ := by ring
  have h := eq_zero_of_laplace_decay hfc hfb hlap s ⟨hs.1, hs.2.trans_lt (by
    change r < r + δ / 2
    linarith)⟩
  exact sub_eq_zero.mp h

end HearingTetrahedra.Wave.LocalModel
