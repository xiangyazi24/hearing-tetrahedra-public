import HearingTetrahedra.GermFormula.BlockHitTilt
import HearingTetrahedra.GermFormula.BlockOpticalHeat
import Mathlib.MeasureTheory.Measure.Prod

/-! # The driftless kernel input for the crossing formula

The analytic comparison is stated for the signed optical pole
representative itself, not for a free kernel variable. The transfer below
adds the drift on the path and accounts for both endpoint tests.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory ProbabilityTheory InnerProductGeometry
open BridgeLaw
open scoped ENNReal RealInnerProductSpace

private theorem zeroHit_meas (N : ℕ) (a : BlockPlane) :
    MeasurableSet {z : BlockThreshold | zeroHit N a z.2 z.1} := by
  unfold zeroHit
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun s => (MeasurableSet.const (s ∈ Icc 0 (N:ℚ))).inter ?_
  have m : Measurable (fun v : BlockPlane => inner ℝ a v) :=
    (continuous_const.inner continuous_id).measurable
  exact measurableSet_le (m.comp measurable_snd)
    (m.comp ((measurable_motion _).comp measurable_fst))

theorem blockZeroTest_meas (D : PlanarBlock) (N : ℕ) (g : EndpointPair → ℝ≥0∞)
    (hg : Measurable g) :
    Measurable (fun z : BlockThreshold => zeroEndpointTest D N z.2 g z.1) := by
  unfold zeroEndpointTest
  exact Measurable.ite ((zeroHit_meas N D.a).inter (zeroHit_meas N D.b))
    (hg.comp (measurable_snd.prodMk (measurable_snd.sub
      ((measurable_motion _).comp measurable_fst)))) measurable_const

theorem physicalTilt_measurable (D : PlanarBlock) (N : ℕ) :
    Measurable (fun z : EndpointPair => physicalTilt D N z.1 z.2) := by
  unfold physicalTilt
  fun_prop

/-- The moving endpoint law equals the physical endpoint
tilt times the driftless two-hit law, as paired with any test.
The starting point still has Lebesgue law. -/
theorem blockCrossing_driftless_test (D : PlanarBlock) {N : ℕ} (hN : 0<N)
    (g : EndpointPair → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g z ∂blockCrossingEndpoints D N) =
      ∫⁻ x : BlockPlane, ∫⁻ w, zeroEndpointTest D N x
        (fun z => physicalTilt D N z.1 z.2 * g z) w ∂bridgeProb BlockPlane := by
  classical
  let M := bridgeProb BlockPlane
  let f := fun z : BlockThreshold => if bothHits D N z then g (crossingEndpoints D N z) else 0
  have hm : Measurable f := Measurable.ite (bothHits_measurable D N)
    (hg.comp (crossingEndpoints_measurable D N)) measurable_const
  have he : (∫⁻ z, g z ∂blockCrossingEndpoints D N) = ∫⁻ z, f z ∂M.prod volume := by
    unfold blockCrossingEndpoints
    rw [lintegral_map hg (crossingEndpoints_measurable D N),
      ← lintegral_indicator (bothHits_measurable D N)]
    rfl
  rw [he,lintegral_prod_symm _ hm.aemeasurable]
  apply lintegral_congr
  intro x
  have e : (∫⁻ w, f (w,x) ∂M) = ∫⁻ w, (if crossed D N D.a x w ∧ crossed D N D.b x w then
      g (x,x-forwardMotion D N w) else 0) ∂bridgeProb BlockPlane := by
    refine lintegral_congr fun w => ?_
    exact if_congr Iff.rfl rfl rfl
  rw [e,literalPairHit_drift D hN x g hg]
  apply lintegral_congr
  intro w
  by_cases h : zeroHit N D.a x w ∧ zeroHit N D.b x w <;> simp [zeroEndpointTest,h]

/-- A driftless, window-local kernel identity. The localization is
essential: the pole-only formula does NOT represent the full two-hit
density beyond the strict image windows. -/
def BlockZeroOpticalWindow (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0<n → ∀ g : EndpointPair → ℝ≥0∞, Measurable g →
    (∀ z, ¬ crossingCut D U n z.1 z.2 → g z=0) →
    (∫⁻ x : BlockPlane, ∫⁻ w, zeroEndpointTest D n x g w ∂bridgeProb BlockPlane) =
      ∫⁻ x in blockWedge D, ∫⁻ y in blockWedge D,
        g (x,y)*ENNReal.ofReal (K n ‖x‖ ‖y‖ (angle D.wall x) (angle D.wall y))

/-- Window-localized conclusion of the constant-drift transfer, which is
the domain on which single-wall images have all cancelled. -/
theorem blockWindowHit_of_zero (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (h : BlockZeroOpticalWindow D U K)
    {n : ℕ} (hn : 0<n) (g : EndpointPair → ℝ≥0∞) (hg : Measurable g)
    (hw : ∀ z, ¬ crossingCut D U n z.1 z.2 → g z=0) :
    (∫⁻ z, g z ∂blockCrossingEndpoints D n) =
      ∫⁻ x in blockWedge D, ∫⁻ y in blockWedge D, g (x,y)*driftHitDensity D K n x y := by
  rw [blockCrossing_driftless_test D hn g hg]
  have hm : Measurable (fun z : EndpointPair => physicalTilt D n z.1 z.2 * g z) :=
    (physicalTilt_measurable D n).mul hg
  rw [h n hn _ hm (fun z hz => by simp [hw z hz])]
  apply setLIntegral_congr_fun (blockWedge_measurable D)
  intro x hx
  apply setLIntegral_congr_fun (blockWedge_measurable D)
  intro y hy
  unfold driftHitDensity physicalTilt
  dsimp only
  rw [ENNReal.ofReal_mul (exp_pos _).le]
  ring

end HearingTetrahedra.GermFormula.BlockAmplitude
