import HearingTetrahedra.GermFormula.BlockWindowHit

/-! # Polar density from tests supported in the strict optical window

The cutoff test is zero off the optical window, so its integral does not
require any assertion about the pole-only formula on other angular sectors. -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Set InnerProductGeometry
open CrossMoment
open scoped ENNReal RealInnerProductSpace

/-- Equality of and explicit endpoint integrals only for tests
vanishing outside the strict optical and radial cutoff. -/
def BlockCartesianWindowHit (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0<n → ∀ g : EndpointPair → ℝ≥0∞, Measurable g →
    (∀ z, ¬ crossingCut D U n z.1 z.2 → g z=0) →
    (∫⁻ z, g z ∂blockCrossingEndpoints D n) = ∫⁻ x in blockWedge D, ∫⁻ y in blockWedge D,
      g (x,y)*driftHitDensity D K n x y

theorem windowHit_from_driftless (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (h : BlockZeroOpticalWindow D U K) :
    BlockCartesianWindowHit D U K :=
  fun _ hn g hg hw => blockWindowHit_of_zero D U K h hn g hg hw

theorem block_window_polar_test (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (h : BlockCartesianWindowHit D U K)
    (hm : ∀ n, Measurable (fun z : ShellPoint => K n z.1 z.2.1 z.2.2.1 z.2.2.2))
    {n : ℕ} (hn : 0<n) (F : ShellPoint → ℝ≥0∞) (hF : Measurable F)
    (hf : Measurable (fun z : ShellPoint =>
      ENNReal.ofReal (polarDensity D U K n z.1 z.2.1 z.2.2.1 z.2.2.2))) :
    (∫⁻ z, F z ∂blockWeightedPolar D U n) =
      ∫⁻ z, ENNReal.ofReal (polarDensity D U K n z.1 z.2.1 z.2.2.1 z.2.2.2) * F z ∂shellMeasure := by
  let g := fun z : EndpointPair => endpointWeight D U n z * F (endpointPolar D z)
  have hg : Measurable g :=
    (endpointWeight_measurable D U n).mul (hF.comp (endpointPolar_measurable D))
  have hzero : ∀ z, ¬ crossingCut D U n z.1 z.2 → g z = 0 := by
    intro z hz
    simp [g,endpointWeight,hz]
  unfold blockWeightedPolar
  rw [lintegral_map hF (endpointPolar_measurable D)]
  refine (lintegral_withDensity_eq_lintegral_mul _ (endpointWeight_measurable D U n)
    (hF.comp (endpointPolar_measurable D))).trans ?_
  change (∫⁻ z, g z ∂blockCrossingEndpoints D n) = _
  rw [h n hn g hg hzero]
  have hgK : Measurable (fun z : EndpointPair => g z * driftHitDensity D K n z.1 z.2) :=
    hg.mul (driftHitDensity_measurable D K n (hm n))
  rw [block_pair_lintegral D U _ hgK]
  let f := fun z : ShellPoint =>
    ENNReal.ofReal (polarDensity D U K n z.1 z.2.1 z.2.2.1 z.2.2.2) * F z
  have hz : ∀ p q : ℝ × ℝ,
      p ∉ OUPhysicalTransport.strip D.theta ∨ q ∉ OUPhysicalTransport.strip D.theta →
        f (p.1,q.1,p.2,q.2)=0 := by
    intro p q hout
    have hc : ¬ polarCut D U n p.1 q.1 p.2 q.2 := by
      intro hc
      obtain ⟨hp,hq⟩ := polarCut_inside D U hn hc
      exact hout.elim (fun h => h hp) (fun h => h hq)
    simp [f,polarDensity,hc]
  rw [← shell_lintegral_strip D f (hf.mul hF) hz]
  apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro q hq
  have hπ := (optical_opening U).2.2.1
  have e := endpointPolar_chart D hp.1 hq.1 hp.2.1.le (hp.2.2.trans hπ).le
    hq.2.1.le (hq.2.2.trans hπ).le
  have hw := block_polar_weight D U K n hp.1 hq.1 hp.2 hq.2
  unfold f g driftHitDensity
  dsimp only
  rw [e,blockRadiusChart_norm D hp.1.le,blockRadiusChart_norm D hq.1.le,
    blockRadiusChart_angle D hp.1 hp.2.1.le (hp.2.2.trans hπ).le,
    blockRadiusChart_angle D hq.1 hq.2.1.le (hq.2.2.trans hπ).le]
  rw [← hw]
  ring

/-- All nonnegative tests in the preceding theorem give the exact
weighted endpoint measure, in the scalar shell order. -/
theorem block_density_of_window (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (h : BlockCartesianWindowHit D U K)
    (hm : ∀ n, Measurable (fun z : ShellPoint => K n z.1 z.2.1 z.2.2.1 z.2.2.2))
    (hf : ∀ n, Measurable (fun z : ShellPoint =>
      ENNReal.ofReal (polarDensity D U K n z.1 z.2.1 z.2.2.1 z.2.2.2))) :
    BlockPolarDensity D U K := by
  intro n hn
  ext S hS
  let F : ShellPoint → ℝ≥0∞ := S.indicator (fun _ => 1)
  let d : ShellPoint → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (polarDensity D U K n z.1 z.2.1 z.2.2.1 z.2.2.2)
  have hF : Measurable F := measurable_const.indicator hS
  have he := block_window_polar_test D U K h hm hn F hF (hf n)
  change blockWeightedPolar D U n S = shellMeasure.withDensity d S
  rw [withDensity_apply _ hS]
  calc
    _ = ∫⁻ z, F z ∂blockWeightedPolar D U n := by
      unfold F
      rw [lintegral_indicator hS]
      simp
    _ = ∫⁻ z, d z * F z ∂shellMeasure := he
    _ = ∫⁻ z in S, d z ∂shellMeasure := by
      rw [← lintegral_indicator hS]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ S
      · simp [F,Set.indicator_of_mem hz]
      · simp [F,Set.indicator_of_notMem hz]

end HearingTetrahedra.GermFormula.BlockAmplitude
