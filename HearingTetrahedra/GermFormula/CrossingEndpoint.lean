import HearingTetrahedra.GermFormula.PlanarKernelReading
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The shared-path threshold endpoint measure

The endpoint is a map of the same spatial path used for both hit events.

-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open MeasureTheory Set Filter BridgeLaw InnerProductGeometry
open scoped ENNReal InnerProductSpace

abbrev BlockThreshold := BridgeSpace BlockPlane × BlockPlane
abbrev EndpointPair := BlockPlane × BlockPlane

/-- The two half-plane hit predicates on a single underlying path and
the same threshold point. -/
def bothHits (D : PlanarBlock) (N : ℕ) (z : BlockThreshold) : Prop :=
  crossed D N D.a z.2 z.1 ∧ crossed D N D.b z.2 z.1

/-- Map the crossing to its starting threshold and terminal displacement. -/
def crossingEndpoints (D : PlanarBlock) (N : ℕ) (z : BlockThreshold) : EndpointPair :=
  (z.2,z.2-forwardMotion D N z.1)

theorem crossingEndpoints_measurable (D : PlanarBlock) (N : ℕ) :
    Measurable (crossingEndpoints D N) := by
  unfold crossingEndpoints forwardMotion
  fun_prop

private theorem blockHit_measurable (D : PlanarBlock) (N : ℕ)
    (a : BlockPlane) : MeasurableSet {z : BlockThreshold | crossed D N a z.2 z.1} := by
  have h : {z : BlockThreshold | crossed D N a z.2 z.1} = ⋃ s : ℚ, ⋃ _ : s ∈ Icc 0 (N:ℚ),
      {z : BlockThreshold | ⟪a,z.2⟫_ℝ ≤ ⟪a,forwardMotion D (s:ℝ) z.1⟫_ℝ} := by
    ext z
    simp [crossed]
  rw [h]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => measurableSet_le ?_ ?_
  · fun_prop
  · unfold forwardMotion; fun_prop

theorem bothHits_measurable (D : PlanarBlock) (N : ℕ) :
    MeasurableSet {z : BlockThreshold | bothHits D N z} :=
  (blockHit_measurable D N D.a).inter (blockHit_measurable D N D.b)

/-- The joint hit-endpoint law, with Lebesgue measure for the
threshold and the Gaussian probability for the path. -/
def blockCrossingEndpoints (D : PlanarBlock) (N : ℕ) : Measure EndpointPair :=
  (((bridgeProb BlockPlane).prod volume).restrict {z | bothHits D N z}).map
    (crossingEndpoints D N)

open scoped Classical in
/-- The endpoint cutoff and initial threshold exponential. -/
def endpointWeight (D : PlanarBlock) (U : OpticalWindows D) (N : ℕ)
    (z : EndpointPair) : ℝ≥0∞ :=
  if crossingCut D U N z.1 z.2 then ENNReal.ofReal (Real.exp (D.lam * ⟪D.a+D.b,z.1⟫_ℝ))
    else 0

theorem endpointWeight_measurable (D : PlanarBlock) (U : OpticalWindows D) (N : ℕ) :
    Measurable (endpointWeight D U N) := by
  classical
  unfold endpointWeight
  apply Measurable.ite
  · simp only [crossingCut,Set.ofPred_and]
    repeat' apply MeasurableSet.inter
    all_goals apply measurableSet_lt <;> (try unfold InnerProductGeometry.angle) <;> fun_prop
  · fun_prop
  · fun_prop

/-- Tonelli and the endpoint map identify the crossing mass
without changing either of its two hit events. -/
theorem crossingMass_endpoint (D : PlanarBlock) (U : OpticalWindows D) (N : ℕ) :
    crossingMass D U N = ENNReal.ofReal (D.lam^2*D.area) *
      ∫⁻ z, endpointWeight D U N z ∂blockCrossingEndpoints D N := by
  classical
  unfold blockCrossingEndpoints crossingMass
  congr 1
  rw [lintegral_map (endpointWeight_measurable D U N) (crossingEndpoints_measurable D N)]
  rw [← lintegral_indicator (bothHits_measurable D N)]
  have he : (fun z : BlockThreshold =>
      ({z : BlockThreshold | bothHits D N z}.indicator
        (fun z => endpointWeight D U N (crossingEndpoints D N z))) z) =
    fun z => if crossingCut D U N z.2 (z.2-forwardMotion D N z.1) ∧
      crossed D N D.a z.2 z.1 ∧ crossed D N D.b z.2 z.1 then
        ENNReal.ofReal (Real.exp (D.lam * ⟪D.a+D.b,z.2⟫_ℝ)) else 0 := by
    funext z
    by_cases h : bothHits D N z
    · have ha := h.1
      have hb := h.2
      rw [Set.indicator_of_mem (show z ∈ {z : BlockThreshold | bothHits D N z} from h)]
      simp [endpointWeight,crossingEndpoints,ha,hb]
      try exact if_congr Iff.rfl rfl rfl
    · have h' : ¬(crossed D N D.a z.2 z.1 ∧ crossed D N D.b z.2 z.1) := h
      rw [Set.indicator_of_notMem (show z ∉ {z : BlockThreshold | bothHits D N z} from h)]
      simp [h']
  have hi : Measurable ({z : BlockThreshold | bothHits D N z}.indicator
      (fun z => endpointWeight D U N (crossingEndpoints D N z))) :=
    ((endpointWeight_measurable D U N).comp (crossingEndpoints_measurable D N)).indicator
      (bothHits_measurable D N)
  rw [lintegral_prod _ hi.aemeasurable]
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro x
  exact (congrFun he (w,x)).symm

/-- Radius and unsigned angular coordinates of both endpoints relative to
the distinguished first wedge wall. -/
def endpointPolar (D : PlanarBlock) (z : EndpointPair) : ShellPoint :=
  (‖z.1‖,‖z.2‖,angle D.wall z.1,angle D.wall z.2)

theorem endpointPolar_measurable (D : PlanarBlock) : Measurable (endpointPolar D) := by
  unfold endpointPolar InnerProductGeometry.angle
  fun_prop

/-- The weighted measure in physical polar coordinates. Its density is given by the wedge kernel. -/
def blockWeightedPolar (D : PlanarBlock) (U : OpticalWindows D) (N : ℕ) :
    Measure ShellPoint :=
  ((blockCrossingEndpoints D N).withDensity (endpointWeight D U N)).map
    (endpointPolar D)

theorem crossingMass_polarMeasure (D : PlanarBlock) (U : OpticalWindows D) (N : ℕ) :
    crossingMass D U N = ENNReal.ofReal (D.lam^2*D.area) *
      blockWeightedPolar D U N univ := by
  rw [crossingMass_endpoint]
  unfold blockWeightedPolar
  rw [Measure.map_apply (endpointPolar_measurable D) MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- Measure-level polar identity, prior to integrating the explicit
kernel or taking its large-time limit. Both plane polar Jacobians and the
physical drift tilt are in polarDensity. -/
def BlockPolarDensity (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0<n →
    blockWeightedPolar D U n = shellMeasure.withDensity
      (fun z => ENNReal.ofReal (polarDensity D U K n z.1 z.2.1 z.2.2.1 z.2.2.2))

end HearingTetrahedra.GermFormula.BlockAmplitude
