import HearingTetrahedra.GermFormula.BlockWallBrownianLaw

/-! # Independence of the finite-horizon shape and endpoint

All wall-coordinate observations up to the terminal time are allowed,
not only one prechosen finite grid.  Conditional on the terminal vector
the path is its linear interpolation plus an independent Gaussian residual.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory ProbabilityTheory Real Set
open BridgeLaw
open scoped NNReal ProbabilityTheory

abbrev ShapeIndex (N : ℝ≥0) := Fin 2 × Set.Icc (0:ℝ≥0) N

def blockShape (D : PlanarBlock) (N : ℝ≥0) (u : ShapeIndex N)
    (w : BridgeSpace BlockPlane) : ℝ :=
  blockWallMotion D u.1 u.2.1 w -
    ((u.2.1:ℝ)/N)*blockWallMotion D u.1 N w

theorem measurable_blockShape (D : PlanarBlock) (N : ℝ≥0) (u : ShapeIndex N) :
    Measurable (blockShape D N u) :=
  (measurable_blockWallMotion D _ _).sub
    (measurable_const.mul (measurable_blockWallMotion D _ _))

private theorem shapeEndpoint_gaussian (D : PlanarBlock) (N : ℝ≥0) :
    IsGaussianProcess (Sum.elim (blockShape D N) (fun i => blockWallMotion D i N))
      (bridgeProb BlockPlane) := by
  classical
  apply (blockWall_jointGaussian D).of_isGaussianProcess
  intro u
  cases u with
  | inl u =>
    let s : (i : Fin 2) × ℝ≥0 := ⟨u.1,u.2.1⟩
    let n : (i : Fin 2) × ℝ≥0 := ⟨u.1,N⟩
    let I : Finset ((i : Fin 2) × ℝ≥0) := {s,n}
    let L : (I → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj ⟨s,by simp [I]⟩ -
        ((u.2.1:ℝ)/N) • ContinuousLinearMap.proj ⟨n,by simp [I]⟩
    exact ⟨I,L,fun _ => rfl⟩
  | inr i =>
    let n : (i : Fin 2) × ℝ≥0 := ⟨i,N⟩
    let I : Finset ((i : Fin 2) × ℝ≥0) := {n}
    let L : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨n,by simp [I]⟩
    exact ⟨I,L,fun _ => rfl⟩

/-- The whole residual process is independent of both endpoint coordinates. -/
theorem blockShape_end_indep (D : PlanarBlock) {N : ℝ≥0} (hN : 0<N) :
    IndepFun (fun w u => blockShape D N u w) (fun w i => blockWallMotion D i N w)
      (bridgeProb BlockPlane) := by
  apply (shapeEndpoint_gaussian D N).indepFun_of_covariance_eq_zero
    (fun u => (measurable_blockShape D N u).aemeasurable)
    (fun i => (measurable_blockWallMotion D i N).aemeasurable)
  intro u i
  have hm (j t) := ((blockWall_preBrownian D j).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  unfold blockShape
  rw [covariance_fun_sub_left (hm _ _) ((hm _ _).const_mul _) (hm _ _),
    covariance_const_mul_left, blockWall_cov,blockWall_cov,min_self,
    min_eq_left (show (u.2.1:ℝ)≤N from u.2.2.2)]
  field_simp [(show (N:ℝ) ≠ 0 from (show (0:ℝ)<N from hN).ne')]
  ; ring

/-- In the two wall coordinates, which are divided by the square root of two, the terminal vector has
independent centered Gaussian components of variance `N`. -/
theorem blockEnd_law (D : PlanarBlock) (N : ℝ≥0) :
    (bridgeProb BlockPlane).map (fun w i => blockWallMotion D i N w) =
      Measure.pi (fun _ : Fin 2 => gaussianReal 0 N) := by
  have hind : iIndepFun (fun i w => blockWallMotion D i N w) (bridgeProb BlockPlane) :=
    (blockWall_independent D).comp (fun _ => fun f : ℝ≥0 → ℝ => f N)
      (fun _ => measurable_pi_apply N)
  rw [hind.map_fun_eq_pi_map (fun i => (measurable_blockWallMotion D i N).aemeasurable)]
  congr 1
  funext i
  exact ((blockWall_preBrownian D i).hasLaw_eval N).map_eq

/-- Explicit rectangular product law before applying endpoint drift or integrating
any Borel crossing test. -/
theorem blockShape_end_law (D : PlanarBlock) {N : ℝ≥0} (hN : 0<N) :
    (bridgeProb BlockPlane).map (fun w =>
      ((fun u => blockShape D N u w), (fun i => blockWallMotion D i N w))) =
      ((bridgeProb BlockPlane).map (fun w u => blockShape D N u w)).prod
        (Measure.pi (fun _ : Fin 2 => gaussianReal 0 N)) := by
  rw [← blockEnd_law D N]
  exact (blockShape_end_indep D hN).map_prod_eq_prod_map_map
    (measurable_pi_lambda _ (measurable_blockShape D N)).aemeasurable
    (measurable_pi_lambda _ (fun i => measurable_blockWallMotion D i N)).aemeasurable

/-- Replacing the endpoint z by z+Nv in the reconstruction changes every
time-t coordinate by exactly t*v, leaving the residual history fixed. -/
theorem blockShape_reconstruct_shift (D : PlanarBlock) {N : ℝ≥0} (hN : 0<N)
    (v : Fin 2 → ℝ) (u : ShapeIndex N) (w : BridgeSpace BlockPlane) :
    blockShape D N u w + ((u.2.1:ℝ)/N) *
      (blockWallMotion D u.1 N w + (N:ℝ)*v u.1) =
      blockWallMotion D u.1 u.2.1 w + (u.2.1:ℝ)*v u.1 := by
  unfold blockShape
  field_simp [(show (N:ℝ) ≠ 0 from (show (0:ℝ)<N from hN).ne')]
  ; ring

end HearingTetrahedra.GermFormula.BlockAmplitude
