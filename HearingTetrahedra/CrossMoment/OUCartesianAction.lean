import HearingTetrahedra.CrossMoment.OUKernelSetLaw
import HearingTetrahedra.CrossMoment.OUPhysicalModeAction

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace HearingTetrahedra.CrossMoment.OUCartesianAction
open OUStopped OUModePath OUMovingGuard OUCanonicalPaths OUKernelSetLaw
open OUKilledDyadic OUProductDensity OUProductBasis OUPhysicalTransport OUHalfStepTrace

variable {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω} [IsProbabilityMeasure mu]
variable {B : ℝ≥0 → Ω → ℝ}

/-- The endpoint law extends the bounded grid tests to any Borel scalar
payoff. Both sides use precisely the same positive finite measure. -/
theorem endpoint_integral (hB : IsPreBrownianReal B mu) (hBm : ∀ t, Measurable (B t))
    {T : ℝ} (hT : 0<T) (th : ℝ) (x : Plane) (f : Plane → ℝ) (hf : Measurable f) :
    let Y := trajectory B x T
    (∫ z in OUKilledDyadic.wedge th, (limit th T x z).toReal*f z) =
      ∫ w, (every th Y).indicator (fun v => f (Y v 1)) w ∂product mu := by
  let Y := trajectory B x T
  have he : MeasurableSet (every th Y) := MeasurableSet.iInter
    (seen_meas (fun _ _ => path_meas hBm x T _) th)
  have hker : Measurable (fun z => limit th T x z) :=
    (measurable_limit th T).comp (measurable_prodMk_left (x := x))
  calc
    _ = ∫ z, f z ∂(volume.restrict (OUKilledDyadic.wedge th)).withDensity (fun z => limit th T x z) := by
      rw [integral_withDensity_eq_integral_toReal_smul hker
        (ae_of_all _ (fun z => lt_top_iff_ne_top.mpr (limit_ne_top th hT x z)))]
      rfl
    _ = ∫ w, f (Y w 1) ∂(product mu).restrict (every th Y) := by
      rw [← endpoint_law hB hBm hT th x,integral_map
        (path_meas hBm x T 1).aemeasurable hf.aestronglyMeasurable]
    _ = _ := (integral_indicator he).symm

omit [MeasurableSpace Ω] in
/-- Intersection of dyadic events can be replaced by strict continuous
survival at the good starts of the boundary Fubini lemma. -/
private theorem every_iff {th : ℝ} {Y : (Fin 2 → Ω) → ℝ → Plane} {w : Fin 2 → Ω}
    (h : ∀ᶠ n : ℕ in atTop, allowed (OUKilledDyadic.wedge th) (Y w) n ↔ survives th (Y w)) :
    w ∈ every th Y ↔ survives th (Y w) := by
  constructor
  · intro hw
    obtain ⟨n,hn⟩ := h.exists
    exact hn.mp (Set.mem_iInter.mp hw n)
  · intro hw
    exact Set.mem_iInter.mpr (fun n i hi => hw _ (OUExitLimit.node_mem n i hi))

/-- Area-measure, native-Cartesian kernel action for all positive angular and
nonnegative radial labels; the time and start are not renormalized. -/
theorem action (hB : IsBrownianReal B mu) (hBm : ∀ t, Measurable (B t))
    {th T : ℝ} (hth : 0<th) (hpi : th<Real.pi) (hT : 0<T) (s : ℕ × ℕ) :
    ∀ᵐ x ∂(volume : Measure Plane).restrict (OUKilledDyadic.wedge th),
      (∫ z in OUKilledDyadic.wedge th, (limit th T x z).toReal * OUWedgeGenerator.mode (order th s.1) s.2 z) =
        Real.exp (-T*modeRate th s) * OUWedgeGenerator.mode (order th s.1) s.2 x := by
  classical
  let k := s.1+1
  let m := (k:ℝ)*Real.pi/th
  let f := OUWedgeGenerator.mode m s.2
  have hm : 0 < m := by dsimp [m,k]; positivity
  have horder : order th s.1=m := by simp only [order,m,k,mul_comm]
  have hp := OUKillingAction.action_ae hB hBm hth hpi hT k s.2 (by dsimp only [k]; omega)
  have hg := good_starts hB hBm hth hpi T
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have mp : MeasurePreserving e (volume : Measure Plane) (volume : Measure (ℝ × ℝ)) :=
    volume_preserving_piFinTwo _
  have pair_eq (x : Plane) : pair (e x) = x := by funext i; fin_cases i <;> rfl
  apply (ae_restrict_iff' (wedge_measurable th)).mpr
  filter_upwards [mp.quasiMeasurePreserving.ae hp,mp.quasiMeasurePreserving.ae hg] with x hx hs
  rw [pair_eq] at hx hs
  intro hin
  specialize hx hin
  have hEvent : (∫ w, (every th (trajectory B x T)).indicator (fun v => f (trajectory B x T v 1)) w ∂product mu) =
      ∫ w, ({v | survives th (trajectory B x T v)} : Set (Fin 2 → Ω)).indicator
        (fun v => f (trajectory B x T v 1)) w ∂product mu := by
    apply integral_congr_ae
    filter_upwards [hs] with w hw
    by_cases H : survives th (trajectory B x T w)
    · rw [Set.indicator_of_mem ((every_iff hw).mpr H),
        Set.indicator_of_mem (show w ∈ {v | survives th (trajectory B x T v)} from H)]
    · rw [Set.indicator_of_notMem (fun h => H ((every_iff hw).mp h)),
        Set.indicator_of_notMem (show w ∉ {v | survives th (trajectory B x T v)} from H)]
  rw [horder,show -T*modeRate th s = -((m+2*(s.2:ℝ))*T) by rw [modeRate,horder]; ring]
  exact (endpoint_integral hB.toIsPreBrownianReal hBm hT th x f
    (OUModeEnvelope.mode_measurable hm.le s.2)).trans (hEvent.trans hx)

/-- Conversion to the library's polar wedge measure, including the radial
normalization and the division by the reversible endpoint density. -/
theorem polar (hB : IsBrownianReal B mu) (hBm : ∀ t, Measurable (B t))
    {th T : ℝ} (hth : 0<th) (hpi : th<Real.pi) (hT : 0<T) :
    ∀ s : ℕ × ℕ, ∀ᵐ z ∂wedgeMeasure th,
      (∫ u, OUPhysicalTrace.physicalKernel th T (z,u)*OUProductDensity.mode th s.1 s.2 u
        ∂wedgeMeasure th) = Real.exp (-T*modeRate th s)*OUProductDensity.mode th s.1 s.2 z :=
  OUPhysicalModeAction.polar_action hth hpi T (action hB hBm hth hpi hT)

end HearingTetrahedra.CrossMoment.OUCartesianAction
