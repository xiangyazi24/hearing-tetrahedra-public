import HearingTetrahedra.GermFormula.BlockRecord
import HearingTetrahedra.GermFormula.BlockWedge
import HearingTetrahedra.GermFormula.GaussianCone
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# The two-plane crossing whose two limits evaluate a shared block

The weighted crossing is defined on the unpinned motion and a
Lebesgue threshold. The path side and the kernel side give two formulas for the limit of its mean over time.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open MeasureTheory Set Filter BridgeLaw InnerProductGeometry
open scoped ENNReal InnerProductSpace Topology

abbrev BlockPlane := Coordinates 2

/-- The two strict projected drifts are specified by the incoming drift q
and the negative outgoing drift h. The inward first wall ray fixes the
common angular coordinate. -/
structure PlanarBlock where
  a : BlockPlane
  b : BlockPlane
  q : BlockPlane
  h : BlockPlane
  wall : BlockPlane
  lam : ℝ
  lam_pos : 0 < lam
  area_pos : 0 < ‖a‖^2 * ‖b‖^2 - ⟪a,b⟫_ℝ^2
  balance : q+h = (2*lam) • (a+b)
  equal_speed : ‖q‖ = ‖h‖
  speed_pos : 0 < ‖q‖
  qa : lam * ‖a‖^2 < ⟪q,a⟫_ℝ
  qb : lam * ‖b‖^2 < ⟪q,b⟫_ℝ
  ha : lam * ‖a‖^2 < ⟪h,a⟫_ℝ
  hb : lam * ‖b‖^2 < ⟪h,b⟫_ℝ
  wall_unit : ‖wall‖ = 1
  wall_first : ⟪a,wall⟫_ℝ = 0
  wall_inward : 0 < ⟪b,wall⟫_ℝ

def PlanarBlock.area (D : PlanarBlock) : ℝ :=
  Real.sqrt (‖D.a‖^2 * ‖D.b‖^2 - ⟪D.a,D.b⟫_ℝ^2)
def PlanarBlock.theta (D : PlanarBlock) : ℝ := Real.pi - angle D.a D.b
def PlanarBlock.nu (D : PlanarBlock) : ℝ := Real.pi / D.theta
def PlanarBlock.phi (D : PlanarBlock) : ℝ := angle D.wall D.q
def PlanarBlock.psi (D : PlanarBlock) : ℝ := angle D.wall D.h

/-- The strict angular windows are closed inside the image regime with
exactly the direct and the two single-wall images. -/
structure OpticalWindows (D : PlanarBlock) where
  deltaPhi : ℝ
  deltaPsi : ℝ
  phi_pos : 0 < deltaPhi
  psi_pos : 0 < deltaPsi
  strict : ∀ p ∈ Icc (D.phi-deltaPhi) (D.phi+deltaPhi),
    ∀ q ∈ Icc (D.psi-deltaPsi) (D.psi+deltaPsi),
      0 < p ∧ p < D.theta ∧ 0 < q ∧ q < D.theta ∧
      p+q < Real.pi ∧ 2*D.theta-p-q < Real.pi ∧ |p-q| < 2*D.theta-Real.pi

/-- The two-label record amplitude; both labels see one shared
two-sided path. -/
def PlanarBlock.amplitude (D : PlanarBlock) : ℝ≥0∞ :=
  blockMoment (Finset.univ : Finset (Fin 2)) (0 : Fin 2)
    (fun i => if i = 0 then D.a else D.b) D.lam D.q (-D.h)

/-- A negative-drift sample on the finite positive time interval. -/
def forwardMotion (D : PlanarBlock) (t : ℝ) (ω : BridgeSpace BlockPlane) : BlockPlane :=
  motion t ω - t • D.h

/-- A half-plane level has been visited at a rational time up to N. -/
def crossed (D : PlanarBlock) (N : ℕ) (a x : BlockPlane)
    (ω : BridgeSpace BlockPlane) : Prop :=
  ∃ s : ℚ, s ∈ Icc 0 (N : ℚ) ∧ ⟪a,forwardMotion D (s : ℝ) ω⟫_ℝ ≥ ⟪a,x⟫_ℝ

/-- Retain endpoints away from the tip and the optical boundaries. -/
def crossingCut (D : PlanarBlock) (U : OpticalWindows D) (N : ℕ)
    (x y : BlockPlane) : Prop :=
  ‖D.q‖ * N / 4 < ‖x‖ ∧ ‖x‖ < 3 * ‖D.q‖ * N / 4 ∧
  ‖D.q‖ * N / 4 < ‖y‖ ∧ ‖y‖ < 3 * ‖D.q‖ * N / 4 ∧
  0 < ⟪D.a,x⟫_ℝ ∧ 0 < ⟪D.b,x⟫_ℝ ∧
  0 < ⟪D.a,y⟫_ℝ ∧ 0 < ⟪D.b,y⟫_ℝ ∧
  |angle D.wall x-D.phi| < U.deltaPhi ∧
  |angle D.wall y-D.psi| < U.deltaPsi

/-- The expected weighted measure of the thresholds for which the path visits both half-planes up to
time `N` and ends in the angular windows. -/
def crossingMass (D : PlanarBlock) (U : OpticalWindows D) (N : ℕ) : ℝ≥0∞ := by
  classical
  exact ENNReal.ofReal (D.lam^2 * D.area) *
    ∫⁻ ω, ∫⁻ x : BlockPlane,
      if crossingCut D U N x (x-forwardMotion D N ω) ∧
        crossed D N D.a x ω ∧ crossed D N D.b x ω then
        ENNReal.ofReal (Real.exp (D.lam * ⟪D.a+D.b,x⟫_ℝ))
      else 0 ∂volume ∂(bridgeProb BlockPlane)

/-- The path side: the mean of the crossing mass over the time tends to one half of the amplitude of
the block. All quantities are finite. -/
def PlanarRecordLimit : Prop :=
  ∀ (D : PlanarBlock) (U : OpticalWindows D),
    D.amplitude ≠ ⊤ ∧ (∀ N, crossingMass D U N ≠ ⊤) ∧
    Tendsto (fun N : ℕ => (crossingMass D U N).toReal / N) atTop
      (𝓝 (D.amplitude.toReal / 2))

/-- The kernel side: for a pair of adjacent faces with strict optical windows, the mean of the
crossing mass over the time tends to `λ² · area · wedgeDensity ν φ ψ`, where `ν` is `π` divided by
the dihedral angle and `φ`, `ψ` are the azimuths of the two drifts. -/
def PlanarKernelLimit : Prop :=
  ∀ (D : PlanarBlock) (U : OpticalWindows D),
    Tendsto (fun N : ℕ => (crossingMass D U N).toReal / N) atTop
      (𝓝 (D.lam^2 * D.area * wedgeDensity D.nu D.phi D.psi))

/-- The amplitude of a block of two adjacent faces is `2 λ² · area · wedgeDensity ν φ ψ`, by the two
formulas for the limit. -/
theorem planar_block_of_limits (hr : PlanarRecordLimit) (hk : PlanarKernelLimit)
    (D : PlanarBlock) (U : OpticalWindows D) :
    D.amplitude.toReal = 2 * D.lam^2 * D.area * wedgeDensity D.nu D.phi D.psi :=
  two_plane_from_crossing (hr D U).2.2 (hk D U)

end HearingTetrahedra.GermFormula.BlockAmplitude
