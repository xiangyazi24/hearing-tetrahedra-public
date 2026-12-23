import HearingTetrahedra.GermFormula.BlockSignedOpticalCancellation
import HearingTetrahedra.GermFormula.BlockOpticalImageCancel
import HearingTetrahedra.GermFormula.PlanarFiniteTimeKernel

/-! # Optical window assembly from the four endpoint sections

The four functions are explicit area densities in physical coordinates. No target germ or
positivity assumption on the optical formula enters the construction. The section hypotheses are
exactly the free, single-wall and two-wall endpoint laws, with nonnegativity of the full
killed density (supplied by its identification with the kernel).
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory InnerProductGeometry
open BridgeLaw
open scoped ENNReal RealInnerProductSpace

/-- The planar heat density with the angle between the two endpoints replaced by a given angle. -/
def physicalAngularImage (_D : PlanarBlock) (n : ℕ) (x y : BlockPlane) (v : ℝ) : ℝ :=
  (1/(4*π*(n:ℝ)))*exp (-(‖x‖^2+‖y‖^2)/(4*(n:ℝ)))*
    exp ((‖x‖*‖y‖/(2*(n:ℝ)))*cos v)

/-- The free heat density in polar coordinates along the first wall. -/
def physicalFreeImage (D : PlanarBlock) (n : ℕ) (x y : BlockPlane) : ℝ :=
  physicalAngularImage D n x y (angle D.wall x-angle D.wall y)

/-- The free density minus its reflection in the first wall. -/
def physicalFirstWall (D : PlanarBlock) (n : ℕ) (x y : BlockPlane) : ℝ :=
  physicalFreeImage D n x y-
    physicalAngularImage D n x y (angle D.wall x+angle D.wall y)

/-- The free density minus its reflection in the second wall. -/
def physicalSecondWall (D : PlanarBlock) (n : ℕ) (x y : BlockPlane) : ℝ :=
  physicalFreeImage D n x y-
    physicalAngularImage D n x y (angle D.wall x+angle D.wall y-2*D.theta)

/-- The density of the motion killed on both walls. -/
def physicalWedgeImage (D : PlanarBlock) (n : ℕ) (x y : BlockPlane) : ℝ :=
  brownianWedgeFormula D.theta n ‖x‖ ‖y‖ (angle D.wall x) (angle D.wall y)

/-- The density of the endpoints of paths that hit both walls. -/
def physicalOpticalImage (D : PlanarBlock) (n : ℕ) (x y : BlockPlane) : ℝ :=
  opticalCrossingHeat D.nu n ‖x‖ ‖y‖ (angle D.wall x) (angle D.wall y)

/-- A section at a fixed physical start, restricted to precisely the
window in the original definition of crossingCut. -/
def localEndpoints (D : PlanarBlock) (U : OpticalWindows D) (n : ℕ)
    (x : BlockPlane) : Set BlockPlane := {y | crossingCut D U n x y}

/-- The four endpoint laws at a finite time, all for the same motion.
-/
def BlockFourEndpointLaws : Prop :=
  ∀ (D : PlanarBlock) (U : OpticalWindows D) (n : ℕ), 0<n →
    ∀ᵐ x : BlockPlane ∂volume,
      (∀ᵐ y ∂(volume.restrict (localEndpoints D U n x)),
        0≤physicalFreeImage D n x y ∧ 0≤physicalFirstWall D n x y ∧
        0≤physicalSecondWall D n x y ∧ 0≤physicalWedgeImage D n x y) ∧
      ∀ g : BlockPlane → ℝ≥0∞, Measurable g →
        (∀ y, y ∉ localEndpoints D U n x → g y=0) →
        (∫⁻ w, zeroFreeTest D n x (fun z => g z.2) w ∂bridgeProb BlockPlane) =
          (∫⁻ y, ENNReal.ofReal (physicalFreeImage D n x y)*g y) ∧
        (∫⁻ w, zeroWallSurvival D n D.a x (fun z => g z.2) w ∂bridgeProb BlockPlane) =
          (∫⁻ y, ENNReal.ofReal (physicalFirstWall D n x y)*g y) ∧
        (∫⁻ w, zeroWallSurvival D n D.b x (fun z => g z.2) w ∂bridgeProb BlockPlane) =
          (∫⁻ y, ENNReal.ofReal (physicalSecondWall D n x y)*g y) ∧
        (∫⁻ w, zeroWedgeSurvival D n x (fun z => g z.2) w ∂bridgeProb BlockPlane) =
          (∫⁻ y, ENNReal.ofReal (physicalWedgeImage D n x y)*g y)

/-- The geometric algebra here is exact independently of the section
laws. The angles lie in the strict windows of `U`. -/
theorem local_image_balance (D : PlanarBlock) (U : OpticalWindows D) (n : ℕ)
    (hn : 0<n) {x y : BlockPlane} (h : y∈localEndpoints D U n x) :
    physicalOpticalImage D n x y+physicalFirstWall D n x y+
      physicalSecondWall D n x y =
      physicalFreeImage D n x y+physicalWedgeImage D n x y := by
  have hcut : crossingCut D U n x y := h
  obtain ⟨hr,_,hs,_,_,_,_,_,hp,hq⟩ := hcut
  obtain ⟨hp₁,hp₂⟩ := abs_lt.mp hp
  obtain ⟨hq₁,hq₂⟩ := abs_lt.mp hq
  obtain ⟨hpa,hpb,hqa,hqb,hS,hC,hD⟩ :=
    U.strict (angle D.wall x) (show angle D.wall x∈Icc (D.phi-U.deltaPhi)
      (D.phi+U.deltaPhi) from ⟨by linarith,by linarith⟩)
      (angle D.wall y) (show angle D.wall y∈Icc (D.psi-U.deltaPsi)
      (D.psi+U.deltaPsi) from ⟨by linarith,by linarith⟩)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hr' : 0<‖x‖ := (show 0≤‖D.q‖*n/4 by positivity).trans_lt hr
  have hs' : 0<‖y‖ := (show 0≤‖D.q‖*n/4 by positivity).trans_lt hs
  obtain ⟨ht,_,hpi,_,_⟩ := optical_opening U
  have H := brownianWedge_strict_images hn hr' hs' ht hpi hpa hqa hS hC hD
  dsimp only at H
  unfold physicalOpticalImage physicalFirstWall physicalSecondWall physicalFreeImage
    physicalWedgeImage physicalAngularImage PlanarBlock.nu
  rw [H]
  ring

end HearingTetrahedra.GermFormula.BlockAmplitude
