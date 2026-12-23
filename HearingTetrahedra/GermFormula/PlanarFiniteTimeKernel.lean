import HearingTetrahedra.GermFormula.BlockWindowDensity
import HearingTetrahedra.GermFormula.PlanarPolarReading
import HearingTetrahedra.GermFormula.PlanarOpticalMeasurable
import HearingTetrahedra.GermFormula.BlockPlanarRecordLimit

/-!
# The finite-time optical kernel identity

There is no unknown kernel in this identification. The only input is the finite-time,
window-local zero-drift endpoint identity for the explicit Schläfli representative. 
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Set

/-- Finite-time identification, localized to exactly the retained window.
It does not assert a pole-only density on the whole wedge. -/
def OpticalBlockLaw : Prop :=
  ∀ (D : PlanarBlock) (U : OpticalWindows D),
    BlockZeroOpticalWindow D U (opticalCrossingHeat D.nu)

/-- Both planar limits, once the finite-time optical
representative has been identified by the killed-mode bridge. -/
theorem planarKernelLimit_of_opticalBlockLaw (h : OpticalBlockLaw) :
    PlanarKernelLimit := by
  apply planarKernelLimit_of_density
  intro D U
  let K := opticalCrossingHeat D.nu
  have hm := opticalCrossingHeat_measurable D.nu
  have hp := block_density_of_window D U K
    (windowHit_from_driftless D U K (h D U)) hm
    (fun n => (polarDensity_measurable D U K n (hm n)).ennreal_ofReal)
  exact ⟨K,hp,hm,uniform_opticalCrossingHeat D U⟩

end HearingTetrahedra.GermFormula.BlockAmplitude
