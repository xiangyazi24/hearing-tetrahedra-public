import HearingTetrahedra.GermFormula.BlockFourSections

/-! # Joint measurability of the complete finite-time angular kernel

This is the direct-plus-poles representative, including the
arguments of the parameter-dependent integral. It is not a
pointwise representative selected from an a.e. kernel equality.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory InnerProductGeometry

/-- The direct angular term is jointly measurable in the radius and the angle. -/
theorem compactDirectAngular_joint_measurable :
    Measurable (fun x : ℝ×ℝ => compactDirectAngular x.1 x.2) := by
  unfold compactDirectAngular
  exact Measurable.ite (measurableSet_lt measurable_snd.abs measurable_const)
    (by fun_prop) measurable_const

/-- The hyperbolic angular integral is jointly measurable in the radius and the angle. -/
theorem angularSchlafliJ_joint_measurable (nu : ℝ) :
    Measurable (fun x : ℝ×ℝ => angularSchlafliJ nu x.1 x.2) := by
  let f : (ℝ×ℝ)×ℝ → ℝ := fun x =>
    exp (-x.1.1*cosh x.2)*angularPoleBracket nu x.2 x.1.2
  have hf : Measurable f := by unfold f angularPoleBracket; fun_prop
  exact (hf.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Ioi (0:ℝ)))).measurable

/-- The angular kernel is jointly measurable in the radius and the two angles. -/
theorem blockAngularKernel_joint_measurable (th : ℝ) :
    Measurable (fun x : ℝ×ℝ×ℝ => blockAngularKernel th x.1 x.2.1 x.2.2) := by
  let J := fun x : ℝ×ℝ => angularSchlafliJ (π/th) x.1 x.2
  let C := fun x : ℝ×ℝ => compactDirectAngular x.1 x.2
  have hJ := angularSchlafliJ_joint_measurable (π/th)
  have hC := compactDirectAngular_joint_measurable
  have h₁ : Measurable (fun x : ℝ×ℝ×ℝ => C (x.1,x.2.1-x.2.2-2*th)) :=
    hC.comp (by fun_prop)
  have h₂ : Measurable (fun x : ℝ×ℝ×ℝ => C (x.1,x.2.1-x.2.2)) :=
    hC.comp (by fun_prop)
  have h₃ : Measurable (fun x : ℝ×ℝ×ℝ => C (x.1,x.2.1-x.2.2+2*th)) :=
    hC.comp (by fun_prop)
  have h₄ : Measurable (fun x : ℝ×ℝ×ℝ => C (x.1,x.2.1+x.2.2-2*th)) :=
    hC.comp (by fun_prop)
  have h₅ : Measurable (fun x : ℝ×ℝ×ℝ => C (x.1,x.2.1+x.2.2)) :=
    hC.comp (by fun_prop)
  have h₆ : Measurable (fun x : ℝ×ℝ×ℝ => C (x.1,x.2.1+x.2.2+2*th)) :=
    hC.comp (by fun_prop)
  have h₇ : Measurable (fun x : ℝ×ℝ×ℝ => J (x.1,x.2.1-x.2.2)) :=
    hJ.comp (by fun_prop)
  have h₈ : Measurable (fun x : ℝ×ℝ×ℝ => J (x.1,x.2.1+x.2.2)) :=
    hJ.comp (by fun_prop)
  exact (((h₁.add h₂).add h₃).sub ((h₄.add h₅).add h₆)).sub ((h₇.sub h₈).div_const _)

/-- The two-wall density is jointly measurable in the two endpoints. -/
theorem physicalWedgeImage_measurable (D : PlanarBlock) (n : ℕ) :
    Measurable (fun x : EndpointPair => physicalWedgeImage D n x.1 x.2) := by
  have hangle : Measurable (fun x : BlockPlane => angle D.wall x) := by
    unfold InnerProductGeometry.angle; fun_prop
  have hA := (blockAngularKernel_joint_measurable D.theta).comp
    (show Measurable (fun x : EndpointPair =>
      (‖x.1‖*‖x.2‖/(2*(n:ℝ)),angle D.wall x.1,angle D.wall x.2)) by fun_prop)
  unfold physicalWedgeImage brownianWedgeFormula
  exact (measurable_const.mul (by fun_prop)).mul hA

/-- The density of paths that hit both walls is jointly measurable in the two endpoints. -/
theorem physicalOpticalImage_measurable (D : PlanarBlock) (n : ℕ) :
    Measurable (fun x : EndpointPair => physicalOpticalImage D n x.1 x.2) := by
  have hangle : Measurable (fun x : BlockPlane => angle D.wall x) := by
    unfold InnerProductGeometry.angle; fun_prop
  have hmap : Measurable (fun x : EndpointPair =>
      ((‖x.1‖,‖x.2‖,angle D.wall x.1,angle D.wall x.2) : ShellPoint)) := by fun_prop
  have h := (opticalCrossingHeat_measurable D.nu n).comp hmap
  unfold physicalOpticalImage
  exact h

end HearingTetrahedra.GermFormula.BlockAmplitude
