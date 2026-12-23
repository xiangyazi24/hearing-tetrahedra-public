import HearingTetrahedra.GermFormula.BlockSurvivalInclusion
import HearingTetrahedra.GermFormula.BlockWallBrownianLaw

/-! # Countable survival on the shared planar motion

All path-space tests are cylinder measurable, including the terminal position.
No continuous representative is presumed on the isonormal space. -/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open MeasureTheory ProbabilityTheory Set Real
open BridgeLaw CrossMoment
open OUGaussianKernel OUCanonicalPaths
open scoped ENNReal NNReal InnerProductSpace

abbrev WallPath := Fin 2 → ℝ≥0 → ℝ

def wallPosition (x : OUGaussianKernel.Plane) (p : WallPath) (s : ℝ≥0) : OUGaussianKernel.Plane :=
  fun i => x i + sqrt 2 * p i s

def rationalInside (th : ℝ) (N : ℕ) (x : OUGaussianKernel.Plane) (p : WallPath) : Prop :=
  ∀ s : ℚ, s ∈ Icc 0 (N:ℚ) →
    wallPosition x p (s:ℝ).toNNReal ∈ OUKilledDyadic.wedge th

theorem wallPosition_meas (x : OUGaussianKernel.Plane) (s : ℝ≥0) :
    Measurable (fun p : WallPath => wallPosition x p s) :=
  measurable_pi_lambda _ (fun i => measurable_const.add (measurable_const.mul
    ((measurable_pi_apply s).comp (measurable_pi_apply i))))

theorem rationalInside_meas (th : ℝ) (N : ℕ) (x : OUGaussianKernel.Plane) :
    MeasurableSet {p : WallPath | rationalInside th N x p} := by
  simp only [rationalInside,Set.ofPred_forall]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ =>
    (OUKilledDyadic.wedge_measurable th).preimage (wallPosition_meas x _)

theorem blockWall_position (D : PlanarBlock) (x : BlockPlane)
    (w : BridgeSpace BlockPlane) (s : ℝ≥0) :
    wallPosition (wallCoords D x) (fun i t => blockWallMotion D i t w) s =
      wallCoords D (x-motion (s:ℝ) w) := by
  funext i
  simp only [wallPosition,blockWallMotion,wallCoords_inner,inner_sub_right]
  have hn : sqrt 2 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hn]; ring

theorem block_rationalInside (D : PlanarBlock) (U : OpticalWindows D)
    (N : ℕ) (x : BlockPlane) (w : BridgeSpace BlockPlane) :
    rationalInside D.theta N (wallCoords D x) (fun i s => blockWallMotion D i s w) ↔
    ¬ zeroHit N D.a x w ∧ ¬ zeroHit N D.b x w := by
  classical
  have gates (s : ℚ) (hs : s ∈ Icc 0 (N:ℚ)) :
      wallPosition (wallCoords D x) (fun i t => blockWallMotion D i t w) (s:ℝ).toNNReal
        ∈ OUKilledDyadic.wedge D.theta ↔
      ⟪D.a,motion (s:ℝ) w⟫_ℝ < ⟪D.a,x⟫_ℝ ∧ ⟪D.b,motion (s:ℝ) w⟫_ℝ < ⟪D.b,x⟫_ℝ := by
    have hs' : 0 ≤ (s:ℝ) := by exact_mod_cast hs.1
    rw [blockWall_position,Real.coe_toNNReal _ hs',← block_wedge_iff D U]
    simp only [inner_sub_right,sub_pos]
  constructor
  · intro h
    constructor
    · rintro ⟨s,hs,he⟩
      exact ((gates s hs).mp (h s hs)).1.not_ge he
    · rintro ⟨s,hs,he⟩
      exact ((gates s hs).mp (h s hs)).2.not_ge he
  · rintro ⟨ha,hb⟩ s hs
    exact (gates s hs).mpr ⟨lt_of_not_ge (fun he => ha ⟨s,hs,he⟩),
      lt_of_not_ge (fun he => hb ⟨s,hs,he⟩)⟩

open scoped Classical in
/-- Each fixed-start wedge-survival measure is transported to the
two-coordinate product process, for arbitrary nonnegative endpoint tests.
The test may depend parametrically on that start. -/
theorem block_rational_survival_lintegral {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
    [IsProbabilityMeasure mu] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B mu) (hBm : ∀ t, Measurable (B t))
    (D : PlanarBlock) (U : OpticalWindows D) (N : ℕ) (x : BlockPlane)
    (F : OUGaussianKernel.Plane → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, zeroWedgeSurvival D N x (fun z => F (wallCoords D z.2)) w ∂bridgeProb BlockPlane) =
    ∫⁻ w, if rationalInside D.theta N (wallCoords D x) (fun i s => B s (w i)) then
      F (uncontractedPath B (wallCoords D x) w (N:ℝ≥0)) else 0 ∂product mu := by
  classical
  let P := fun w i s => blockWallMotion D i s w
  let C := fun (w : Fin 2 → Ω) i s => B s (w i)
  let H := fun p : WallPath => if rationalInside D.theta N (wallCoords D x) p then
    F (wallPosition (wallCoords D x) p (N:ℝ≥0)) else 0
  have hH : Measurable H := Measurable.ite (rationalInside_meas _ _ _)
    (hF.comp (wallPosition_meas _ _)) measurable_const
  have hP : Measurable P := measurable_pi_lambda _ (fun i =>
    measurable_pi_lambda _ (measurable_blockWallMotion D i))
  have hC : Measurable C := measurable_pi_lambda _ (fun i =>
    measurable_pi_lambda _ (fun t => (hBm t).comp (measurable_pi_apply i)))
  have eqLaw : (bridgeProb BlockPlane).map P = (product mu).map C := by
    rw [blockWall_productLaw hB hBm D]
    exact (Measure.pi_map_pi (f:=fun (_ : Fin 2) w t => B t w)
      (μ:=fun _ : Fin 2 => mu)
      (fun _ => (measurable_pi_lambda _ hBm).aemeasurable)).symm
  calc
    _ = ∫⁻ w, H (P w) ∂bridgeProb BlockPlane := by
      apply lintegral_congr
      intro w
      simp only [H,P,block_rationalInside D U N x w,blockWall_position,
        zeroWedgeSurvival,zeroFreeTest,NNReal.coe_natCast]
    _ = ∫⁻ p, H p ∂(bridgeProb BlockPlane).map P := (lintegral_map hH hP).symm
    _ = ∫⁻ w, H (C w) ∂product mu := by rw [eqLaw,lintegral_map hH hC]
    _ = _ := rfl

end HearingTetrahedra.GermFormula.BlockAmplitude
