import HearingTetrahedra.GermFormula.BlockPlanarCrossing
import HearingTetrahedra.LowContact.Reduction

/-!
# The angular form of a physical two-face record

The chart takes orthonormal coordinates along and transverse to the
resultant. Its hypotheses concern vectors and ordinary angles, never
the value of a Wiener integral. Replacing either signed transverse
coordinate by its negative interchanges the two velocities.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.LowBlock

open TetraGram HeatPairs LowContact InnerProductGeometry
open BlockAmplitude Real Set
open scoped InnerProductSpace

/-- The common-bisector angle measured from the first wall. -/
def centerAngle (D : PlanarBlock) : ℝ := π/2-angle D.a (D.a+D.b)

/-- Geometric chart: unit longitudinal/transverse axes, components of
the physical wall and drifts, and the principal-azimuth branch. -/
structure PairRayFrame (D : PlanarBlock) (y : ℝ) where
  axis : BlockPlane
  side : BlockPlane
  scale : ℝ
  scale_pos : 0 < scale
  axis_unit : ‖axis‖ = 1
  side_unit : ‖side‖ = 1
  orth : ⟪axis,side⟫_ℝ = 0
  incoming : D.q = scale • (axis + y • side)
  outgoing : D.h = scale • (axis - y • side)
  wallAxis : ⟪D.wall,axis⟫_ℝ = cos (centerAngle D)
  wallSide : ⟪D.wall,side⟫_ℝ = -sin (centerAngle D)
  plus_mem : centerAngle D + arctan y ∈ Icc 0 π
  minus_mem : centerAngle D - arctan y ∈ Icc 0 π

private theorem axis_norm (e f : BlockPlane) (he : ‖e‖=1) (hf : ‖f‖=1)
    (ho : ⟪e,f⟫_ℝ=0) (y : ℝ) : ‖e+y•f‖=sqrt (1+y^2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),norm_add_sq_real,real_inner_smul_right,norm_smul,he,hf,ho,
    Real.norm_eq_abs,mul_one,sq_abs]
  ring

private theorem frame_angle (D : PlanarBlock) (e f : BlockPlane)
    (he : ‖e‖=1) (hf : ‖f‖=1) (ho : ⟪e,f⟫_ℝ=0)
    (hc : ⟪D.wall,e⟫_ℝ=cos (centerAngle D)) (hs : ⟪D.wall,f⟫_ℝ= -sin (centerAngle D))
    {c y : ℝ} (hc0 : 0<c) (hopt : centerAngle D+arctan y∈Icc 0 π) :
    angle D.wall (c • (e+y•f)) = centerAngle D+arctan y := by
  rw [angle_smul_right_of_pos _ _ hc0]
  apply Real.injOn_cos ⟨angle_nonneg _ _,angle_le_pi _ _⟩ hopt
  rw [cos_angle,inner_add_right,real_inner_smul_right,D.wall_unit,one_mul,
    axis_norm e f he hf ho,hc,hs,cos_add,sin_arctan,cos_arctan]
  ring

theorem frame_angles (D : PlanarBlock) {y : ℝ} (F : PairRayFrame D y) :
    D.phi = centerAngle D+arctan y ∧ D.psi = centerAngle D-arctan y := by
  constructor
  · rw [PlanarBlock.phi,F.incoming]
    exact frame_angle D _ _ F.axis_unit F.side_unit F.orth F.wallAxis F.wallSide F.scale_pos F.plus_mem
  · rw [PlanarBlock.psi,F.outgoing,sub_eq_add_neg,← neg_smul]
    simpa only [arctan_neg,← sub_eq_add_neg] using
      frame_angle D _ _ F.axis_unit F.side_unit F.orth F.wallAxis F.wallSide
        (c:=F.scale) (y:= -y) F.scale_pos (by simpa only [arctan_neg,← sub_eq_add_neg] using F.minus_mem)

/-- Profile of a normalized pair; this does not include its area density. -/
def pairShape (key : ℝ × ℝ) (y : ℝ) : ℝ := key.2 - HeatPairs.wedgeKernel key.1 y

theorem physical_angular_density (D : PlanarBlock) {y : ℝ} (F : PairRayFrame D y) :
    wedgeDensity D.nu D.phi D.psi =
      pairShape (reciprocalOpening D.a D.b,bisectorConstant D.a D.b) y := by
  obtain ⟨hp,hq⟩ := frame_angles D F
  have hsum : D.phi+D.psi = π-2*angle D.a (D.a+D.b) := by
    rw [hp,hq,centerAngle]; ring
  have hdiff : D.phi-D.psi = 2*arctan y := by rw [hp,hq]; ring
  unfold wedgeDensity pairShape HeatPairs.wedgeKernel HeatPairs.wedgeDenominator bisectorConstant
  change D.nu*sin (π*D.nu)*(_⁻¹-_⁻¹) =
    D.nu*sin (π*D.nu)/_ - D.nu*sin (π*D.nu)/_
  rw [hsum,hdiff,show D.nu*(2*arctan y)=2*D.nu*arctan y by ring]
  rw [show reciprocalOpening D.a D.b = D.nu from rfl]
  simp only [div_eq_mul_inv]
  ring_nf

end HearingTetrahedra.GermFormula.LowBlock
