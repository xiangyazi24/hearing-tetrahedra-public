import HearingTetrahedra.GermFormula.BlockConstantDrift
import HearingTetrahedra.GermFormula.PolarTransfer

/-! # Constant-drift reduction for the two-label threshold law

The sign, spatial scale, terminal sample, and rational weak hit predicate
here are exactly those of the crossing. The proof never conditions
on a singleton endpoint.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory ProbabilityTheory
open BridgeLaw
open scoped NNReal ENNReal InnerProductSpace

def zeroHit (N : ℕ) (a x : BlockPlane) (w : BridgeSpace BlockPlane) : Prop :=
  ∃ s : ℚ, s ∈ Icc 0 (N:ℚ) ∧ ⟪a,x⟫_ℝ ≤ ⟪a,motion (s:ℝ) w⟫_ℝ

open scoped Classical in
def zeroEndpointTest (D : PlanarBlock) (N : ℕ) (x : BlockPlane)
    (g : EndpointPair → ℝ≥0∞) (w : BridgeSpace BlockPlane) : ℝ≥0∞ :=
  if zeroHit N D.a x w ∧ zeroHit N D.b x w then g (x,x-motion (N:ℝ) w) else 0

def physicalTilt (D : PlanarBlock) (N : ℕ) (x y : BlockPlane) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (⟪D.h,y-x⟫_ℝ/2-‖D.h‖^2*N/4))

private def qt {N : ℕ} (s : ℚ) (hs : s ∈ Icc 0 (N:ℚ)) : Set.Icc (0:ℝ≥0) (N:ℝ≥0) :=
  ⟨⟨s,by exact_mod_cast (mem_Icc.mp hs).1⟩,zero_le,by
    change (s:ℝ) ≤ (N:ℝ)
    exact_mod_cast (mem_Icc.mp hs).2⟩

private def disp (D : PlanarBlock) (N : ℝ≥0) (P : ShapeIndex N → ℝ) (t : Icc 0 N) :
    BlockPlane := (wallCoords D).symm (fun i => sqrt 2 * P (i,t))

open scoped Classical in
private def testSignal (D : PlanarBlock) (N : ℕ) (x : BlockPlane)
    (g : EndpointPair → ℝ≥0∞) (P : ShapeIndex (N:ℝ≥0) → ℝ) : ℝ≥0∞ :=
  if (∃ (s : ℚ) (hs : s ∈ Icc 0 (N:ℚ)), ⟪D.a,x+disp D N P (qt s hs)⟫_ℝ ≤ 0) ∧
     (∃ (s : ℚ) (hs : s ∈ Icc 0 (N:ℚ)), ⟪D.b,x+disp D N P (qt s hs)⟫_ℝ ≤ 0) then
    g (x,x+disp D N P ⟨N,zero_le,le_rfl⟩) else 0

private theorem testSignal_meas (D : PlanarBlock) (N : ℕ) (x : BlockPlane)
    (g : EndpointPair → ℝ≥0∞) (hg : Measurable g) : Measurable (testSignal D N x g) := by
  classical
  have hm (t : Set.Icc 0 (N:ℝ≥0)) : Measurable (fun P => disp D N P t) :=
    (wallCoords D).symm.measurable.comp (measurable_pi_lambda _ (fun i =>
      measurable_const.mul (measurable_pi_apply (i,t))))
  have he (a : BlockPlane) : MeasurableSet {P : ShapeIndex (N:ℝ≥0) → ℝ |
      ∃ (s : ℚ) (hs : s ∈ Icc 0 (N:ℚ)), ⟪a,x+disp D N P (qt s hs)⟫_ℝ ≤ 0} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion (fun s => MeasurableSet.iUnion (fun hs =>
      measurableSet_le (by fun_prop (disch := exact hm _)) measurable_const))
  unfold testSignal
  exact Measurable.ite ((he D.a).inter (he D.b))
    (hg.comp (measurable_const.prodMk (measurable_const.add (hm _)))) measurable_const

private def driftCoord (D : PlanarBlock) (i : Fin 2) : ℝ :=
  (sqrt 2)⁻¹ * wallCoords D D.h i

private theorem decode_shift (D : PlanarBlock) (N : ℝ≥0) (v : BlockPlane)
    (t : Icc 0 N) (w : BridgeSpace BlockPlane) :
    disp D N (fun u => blockWallMotion D u.1 u.2.1 w+
      (u.2.1:ℝ)*((sqrt 2)⁻¹*wallCoords D v u.1)) t =
      -motion (t.1:ℝ) w+(t.1:ℝ) • v := by
  apply (wallCoords D).injective
  rw [disp,MeasurableEquiv.apply_symm_apply]
  funext i
  simp only [blockWallMotion,wallCoords_inner,inner_add_right,inner_neg_right,real_inner_smul_right]
  field_simp [(sqrt_pos.2 (by norm_num : 0<(2:ℝ))).ne']

private theorem literalHit_iff (x a : BlockPlane) (v : ℝ → BlockPlane) (N : ℕ) :
    (∃ (s : ℚ) (_ : s ∈ Icc 0 (N:ℚ)), ⟪a,x-v (s:ℝ)⟫_ℝ ≤ 0) ↔
    ∃ s : ℚ, s ∈ Icc 0 (N:ℚ) ∧ ⟪a,x⟫_ℝ ≤ ⟪a,v (s:ℝ)⟫_ℝ := by
  simp only [inner_sub_right,sub_nonpos,exists_prop]

open scoped Classical in
private theorem decode_testSignal (D : PlanarBlock) (N : ℕ) (x v : BlockPlane)
    (g : EndpointPair → ℝ≥0∞) (w : BridgeSpace BlockPlane) :
    testSignal D N x g (fun u => blockWallMotion D u.1 u.2.1 w+
      (u.2.1:ℝ)*((sqrt 2)⁻¹*wallCoords D v u.1)) =
    let Y := fun s : ℝ => motion s w - s • v
    if (∃ s : ℚ, s ∈ Icc 0 (N:ℚ) ∧ ⟪D.a,x⟫_ℝ ≤ ⟪D.a,Y s⟫_ℝ) ∧
      (∃ s : ℚ, s ∈ Icc 0 (N:ℚ) ∧ ⟪D.b,x⟫_ℝ ≤ ⟪D.b,Y s⟫_ℝ) then
      g (x,x-Y N) else 0 := by
  classical
  unfold testSignal
  simp_rw [decode_shift]
  have hl (s : ℝ) : x+(-motion s w+s • v)=x-(motion s w-s • v) := by abel
  have hq (s : ℚ) (h : s ∈ Icc 0 (N:ℚ)) : (((qt s h).1 : ℝ≥0) : ℝ) = (s:ℝ) := rfl
  simp only [hl,hq,NNReal.coe_natCast,
    literalHit_iff x D.a (fun s => motion s w - s • v) N,
    literalHit_iff x D.b (fun s => motion s w - s • v) N]
  try rfl

private theorem normalizedTilt (D : PlanarBlock) (N : ℕ) (x : BlockPlane)
    (w : BridgeSpace BlockPlane) :
    endpointTilt (N:ℝ≥0) (driftCoord D) (fun i => blockWallMotion D i N w) =
      physicalTilt D N x (x-motion (N:ℝ) w) := by
  have h2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs : sqrt 2 ≠ 0 := (sqrt_pos.2 (by norm_num)).ne'
  unfold endpointTilt scalarDriftWeight physicalTilt driftCoord blockWallMotion
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    show x-motion (N:ℝ) w-x = -motion (N:ℝ) w by abel,inner_neg_right,
    wallCoords_dot D D.h (motion (N:ℝ) w),wallCoords_norm_sq D D.h]
  congr 2
  push_cast
  have hi : (sqrt 2)⁻¹^2 = (1:ℝ)/2 := by rw [inv_pow,h2,one_div]
  linear_combination (-(wallCoords D D.h 0 * wallCoords D (motion (N:ℝ) w) 0 +
      wallCoords D D.h 1 * wallCoords D (motion (N:ℝ) w) 1) -
    (N:ℝ)*(wallCoords D D.h 0^2 + wallCoords D D.h 1^2)/2) * hi

open scoped Classical in
/-- The two hits have exactly one endpoint tilt. -/
theorem literalPairHit_drift (D : PlanarBlock) {N : ℕ} (hN : 0<N) (x : BlockPlane)
    (g : EndpointPair → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ w, (if crossed D N D.a x w ∧ crossed D N D.b x w then
      g (x,x-forwardMotion D N w) else 0) ∂bridgeProb BlockPlane) =
      ∫⁻ w, physicalTilt D N x (x-motion (N:ℝ) w) * zeroEndpointTest D N x g w
        ∂bridgeProb BlockPlane := by
  classical
  have ht := blockPath_constantDrift D (N:=(N:ℝ≥0)) (by exact_mod_cast hN)
    (driftCoord D) (testSignal D N x g) (testSignal_meas D N x g hg)
  have ha (w : BridgeSpace BlockPlane) := decode_testSignal D N x D.h g w
  have hz (w : BridgeSpace BlockPlane) := decode_testSignal D N x 0 g w
  have hzero (i : Fin 2) : wallCoords D 0 i = 0 := by simp [wallCoords_inner]
  simp only [hzero,mul_zero,add_zero,smul_zero,sub_zero] at hz
  refine (lintegral_congr fun w => ?_).trans (ht.trans (lintegral_congr fun w => ?_))
  · exact (ha w).symm
  · exact congrArg₂ (·*·) (normalizedTilt D N x w) (hz w)

end HearingTetrahedra.GermFormula.BlockAmplitude
