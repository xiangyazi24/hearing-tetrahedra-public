import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPeriod
import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPolygon
import HearingTetrahedra.Wave.ForbiddenTrace.ForbiddenTraceTheorem
import HearingTetrahedra.Wave.WedgeFrontKernel.FrontKernelTheorem
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorPoleRay

/-!
# The read of a two-mirror orbit with an optical centre

The unfolding of the orbit is the end of a band at the wedge of the active edge. The front of
this wedge has a pole, and the chain of the orbit reads the value of the two marks at the base
point, which is half of the circle integral of the row and a multiple of the oscillation at the
length.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.Wave.LocalModel

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The trace of one directed orbit of a two-mirror row with an optical centre**, from the value
of the marks at the base point. -/
theorem mirrorPoleReading_of_circleValue (value : PoleMoment.MirrorCircleValue) :
    MirrorPoleReading := by
  intro v hv L hL R hR hden k l hkl A B P Q κ T e he
  obtain ⟨hC, hreg⟩ := hR
  have hpole : R.row.key.den (Real.tan (areaFrozenAngle v L hL R.ρ R.row.key)) ≠ 0 := by
    intro h0
    rw [R.frozen_computed, areaFrozen, frozenOfAngle, dif_pos h0] at hreg
    exact hreg
  have hvalue : R.row.fixed.value =
      R.row.key.wedge (Real.tan (areaFrozenAngle v L hL R.ρ R.row.key)) := by
    have h1 : R.row.fixed.value =
        (areaFrozen v L hL R.ρ R.row.key R.frozen_chart).value :=
      congrArg Frozen.value R.frozen_computed
    rw [h1, areaFrozen, frozenOfAngle, dif_neg hpole]
    rfl
  obtain ⟨η, a, b, c, d, hη, hconst, hb, h0, h1, frame⟩ := exists_row_mirrorFrame R hkl T he
  have T23 : ∃ P' Q' : Point,
      MirrorTriangle v (R.ρ 0) (R.ρ 1) (R.ρ 2) (R.ρ 3) A B P' Q' κ L := by
    rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨P, Q, T⟩
    · exact ⟨Q, P, T.swapMirror⟩
  obtain ⟨P', Q', T23⟩ := T23
  obtain ⟨hψ, hφ⟩ := row_mirror_azimuths R hC T23 hη
  have ha1 : a ^ 2 < 1 := by
    have hd := hconst.d_pos
    have hu := hconst.unit
    nlinarith
  obtain ⟨S, hSe⟩ : ∃ z, z = (a ^ 2 + 1) / 2 := ⟨_, rfl⟩
  have haS : a ^ 2 < S := by rw [hSe]; linarith
  have hS1 : S < 1 := by rw [hSe]; linarith
  obtain ⟨s, hs⟩ := exists_smoothCosineBelow (lt_of_le_of_lt (sq_nonneg a) haS) hS1
  have hangle : R.row.key.angle = dihedral v (R.ρ 0) (R.ρ 1) :=
    HearingTetrahedra.Inverse.row_key_angle_eq_dihedral R
  refine ⟨L, hL, fun x hx _ r model place image delay center O unfolds _ hret hmotion hsign
    hdelay htotal hbase hdir hcenters hm Bs => ?_⟩
  obtain ⟨o, p₀, hframe, hp₀, -, ho0, hout⟩ := frame x
  have fits := exists_mirror_wedgeEnd hden hconst hη hx hψ hφ hframe he.foot hout unfolds
    (hret.trans hp₀.symm) hmotion hdelay htotal
  set W : WedgeEnd r :=
    { opening := R.row.key.angle
      edge := e
      outAzimuth := areaFrozenAngle v L hL R.ρ R.row.key + Real.arctan (η * R.row.key.c₀)
      inAzimuth := areaFrozenAngle v L hL R.ρ R.row.key - Real.arctan (η * R.row.key.c₀)
      sign := 1
      slope := a
      start := x
      reach := x
      model := model
      place := place
      image := image
      delay := delay
      center := center
      base := p₀
      frame := o
      turn := mirrorMotion v k l } with hW
  obtain ⟨ε, hε, κc, hcircle⟩ := value R.row hC hden _ R.frozen_chart hvalue hpole L hL a b c d
    hconst hb η hη h0 h1 e (mirrorMotion v k l) o p₀ x hx hframe S s haS hS1 hs
  obtain ⟨bc, n, b1, b2, b3, n1, efits⟩ := fits.exists_endLink WedgeFrontPole.wedgeFrontPole
    (modelsRegular_of_wedge wedgeModesRegular) hs hS1 haS hε
  change tsupport bc ⊆ Metric.ball ![a, 0, 0] ε at b2
  change bc =ᶠ[𝓝 ![a, 0, 0]] 1 at b3
  refine ⟨κc, ?_⟩
  have circle := hcircle bc n b1 b2 b3 efits.numer_smooth n1 r (W.endLink s n (poleHalf W.sign bc))
    rfl rfl rfl rfl rfl rfl rfl rfl hsign
  have hbase' : (W.endLink s n (poleHalf W.sign bc)).base = A - x • mirrorSideIn v k l A L := hp₀
  have read := efits.orbitRead hv localComparison (modelsRegular_of_wedge wedgeModesRegular)
    (W₀ := .wedge W.opening) (e₀ := W.edge) fits.opening_mem rfl (by
      change HasLinkModels v (Fin.cons p₀ center) (linkDelay (x + x) delay)
        (linkModels (.wedge R.row.key.angle) model) (linkPlaces e place)
      rw [hp₀, hangle]
      exact hm) (O := O) (hbase.trans hbase'.symm) (hdir.trans ho0.symm) hcenters Bs circle
  exact read

/-- **The carriers of regular two-mirror rows** have the circle integral of the row, from the
value of the marks at the base point at an optical centre. -/
theorem evaluationOf_regularTwoMirror_of_circleValue (value : PoleMoment.MirrorCircleValue) :
    EvaluationOf RegularTwoMirror := by
  have hreg : ModelsRegular := modelsRegular_of_wedge wedgeModesRegular
  exact evaluationOf_regularTwoMirror_of_poleReading ForbiddenTrace.forbiddenTrace localComparison hreg
    WedgeFrontKernel.wedgeFrontKernel finiteCarriers periodIsolation (mirrorPoleReading_of_circleValue value)

end HearingTetrahedra.Wave.RowEvaluation
