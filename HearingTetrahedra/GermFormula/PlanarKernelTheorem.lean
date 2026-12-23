import HearingTetrahedra.GermFormula.BlockOpticalWindow
import HearingTetrahedra.GermFormula.BlockTwoWallField
import HearingTetrahedra.GermFormula.BlockPhysicalWallSections
import HearingTetrahedra.GermFormula.BlockAngularMeasurable
import HearingTetrahedra.GermFormula.BlockPlanarRecordLimit

/-!
# The kernel limit for two adjacent faces

The joint law of the endpoint and the visits to the two half-planes is computed from the free
density, the two reflections in one wall, and the Dirichlet kernel of the wedge.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory Set
open scoped ENNReal

/-- The endpoint densities of the free motion, of the motions killed at one wall, and of the motion killed at both walls of the wedge. -/
theorem blockFourEndpointLaws : BlockFourEndpointLaws := by
  intro D U n hn
  filter_upwards [block_physical_wedge_field D U n hn] with x hw
  constructor
  · filter_upwards [hw.1,ae_restrict_mem (μ:=(volume : Measure BlockPlane))
      (localEndpoints_measurable D U n x)] with y hW hy
    obtain ⟨hF,hA,hB⟩ := local_three_images_nonneg D U n hn hy
    exact ⟨hF,hA,hB,hW⟩
  · intro g hg hg0
    obtain ⟨hA,hB⟩ := block_both_wall_optical_sections D U hn x hg hg0
    exact ⟨block_free_optical_section D U hn x hg hg0,hA,hB,hw.2 g hg hg0⟩

/-- For two adjacent faces, the expected weighted measure of the thresholds at which a planar
Brownian path with drift, of variance `2 t` in each coordinate at time `t`, visits both half-planes
up to time `N`, divided by `N`, tends to `λ² · area · wedgeDensity ν φ ψ`. Here `ν` is `π` divided by
the dihedral angle, and `φ`, `ψ` are the azimuths of the two drifts. -/
theorem planarKernelLimit : PlanarKernelLimit :=
  planarKernelLimit_of_blockFour blockFourEndpointLaws

end HearingTetrahedra.GermFormula.BlockAmplitude
