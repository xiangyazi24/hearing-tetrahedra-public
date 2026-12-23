import HearingTetrahedra.CrossMoment.BridgeWedgeReading
import HearingTetrahedra.CrossMoment.OUBridgeMoment

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal RealInnerProductSpace
namespace HearingTetrahedra.CrossMoment.BridgeDurationMaxima
open BridgeReadingTransport BridgeWedgeReading BridgeLaw

/-- Countable tape of projections of the original two-dimensional motion. -/
def sampleTape := tape (raw (axis 0)) (raw (axis 1))
def panelLaw : Measure Tape := P₀.map sampleTape
private theorem sample_meas : AEMeasurable sampleTape P₀ :=
  (pi_tape_ident (raw_pre (axis_unit 0))).aemeasurable_fst
instance : IsProbabilityMeasure panelLaw := Measure.isProbabilityMeasure_map sample_meas

def test (weak : Bool) (a b : ℝ) : Prop := if weak then a ≤ b else a < b

def panelSet (weak : Bool) (θ : ℝ) (z : ℝ×ℝ) : Set Tape :=
  {r | test weak (high (direction 0) r) z.1 ∧
    test weak (high (direction (Real.pi-θ)) r) (Real.sin θ*z.2-Real.cos θ*z.1)}

def stay {Ω : Type*} (weak : Bool) (B : ℝ≥0 → Ω → ℝ)
    (θ : ℝ) (m : OUGaussianKernel.Plane) (T : ℝ≥0) : Set (Fin 2 → Ω) :=
  {w | ∀ t ∈ Icc (0:ℝ) T,
    test weak 0 (BridgeInnovations.pinned B (m 0) T t.toNNReal (w 0)) ∧
    test weak 0 (Real.sin θ*BridgeInnovations.pinned B (m 1) T t.toNNReal (w 1) -
      Real.cos θ*BridgeInnovations.pinned B (m 0) T t.toNNReal (w 0))}

private theorem measurable_panel (weak : Bool) (θ : ℝ) (z : ℝ×ℝ) : MeasurableSet (panelSet weak θ z) := by
  cases weak
  · exact (measurableSet_lt (high_meas _) measurable_const).inter
      (measurableSet_lt (high_meas _) measurable_const)
  · exact (measurableSet_le (high_meas _) measurable_const).inter
      (measurableSet_le (high_meas _) measurable_const)

private def readTape {Ω : Type*} (D : ℝ≥0 → Ω → ℝ) :=
  tape (fun t (w : Fin 2 → Ω) => D t (w 0)) (fun t (w : Fin 2 → Ω) => D t (w 1))

private def path {Ω : Type*} (D : ℝ≥0 → Ω → ℝ) (w : Fin 2 → Ω) (a : E) (u : ℝ) : ℝ :=
  a 0*BridgeInnovations.pinned D 0 1 u.toNNReal (w 0) +
    a 1*BridgeInnovations.pinned D 0 1 u.toNNReal (w 1)

private theorem high_path {Ω : Type*} {D : ℝ≥0 → Ω → ℝ} {w : Fin 2 → Ω}
    (hc : ∀ i, Continuous (fun t => D t (w i))) (hz : ∀ i, D 0 (w i)=0) (a : E) :
    IsGreatest (path D w a '' Icc 0 1) (high a (readTape D w)) := by
  have H (i : Fin 2) : Continuous (fun u : ℝ => BridgeInnovations.pinned D 0 1 u.toNNReal (w i)) := by
    unfold BridgeInnovations.pinned
    exact continuous_const.add (continuous_const.mul (((hc i).comp continuous_real_toNNReal).sub
      (((continuous_subtype_val.comp continuous_real_toNNReal).div_const _).mul continuous_const)))
  have hcont : Continuous (path D w a) := (continuous_const.mul (H 0)).add (continuous_const.mul (H 1))
  have he : path D w a 1=path D w a 0 := by simp [path,BridgeInnovations.pinned,hz]
  convert dyadic_high_attained (path D w a) hcont.continuousOn he using 1
  unfold high; congr 1; funext n; congr 1; funext i
  have hn : (OUExitLimit.node n i.val).toNNReal=stamp (n,i.val) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (OUExitLimit.node_mem n i.val i.isLt.le).1,stamp_coe]; rfl
  rw [show value a (readTape D w) (n,i.val) = _ from value_pinned a _ _ w (n,i.val)]
  simp only [path,hn]; rfl

private theorem all_gate {f : ℝ → ℝ} {M b : ℝ} (h : IsGreatest (f '' Icc 0 1) M) (weak : Bool) :
    (∀ u ∈ Icc (0:ℝ) 1, test weak (f u) b) ↔ test weak M b := by
  constructor
  · rintro H; obtain ⟨u,hu,e⟩ := h.1; simpa only [← e] using H u hu
  · intro H u hu; have hl := h.2 ⟨u,hu,rfl⟩
    cases weak
    · exact lt_of_le_of_lt hl H
    · exact hl.trans H

private def reflected {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (u : ℝ≥0) (w : Ω) :=
  -((Real.sqrt (T:ℝ))⁻¹*B (T*u) w)

private theorem rescaled {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {T : ℝ≥0} (hT : 0<T)
    (m : ℝ) (u : ℝ) (w : Ω) :
    BridgeInnovations.pinned B m T (T*u.toNNReal) w =
      m-Real.sqrt (T:ℝ)*BridgeInnovations.pinned (reflected B T) 0 1 u.toNNReal w := by
  have ht : (0:ℝ)<T := by exact_mod_cast hT
  unfold BridgeInnovations.pinned reflected
  simp only [NNReal.coe_mul,NNReal.coe_one,mul_one,div_one,zero_add]
  field_simp [ht.ne',(Real.sqrt_pos.2 ht).ne']; ring

private theorem param {T : ℝ≥0} (hT : 0<T) (p : ℝ≥0 → Prop) :
    (∀ t ∈ Icc (0:ℝ) T, p t.toNNReal) ↔ ∀ u ∈ Icc (0:ℝ) 1, p (T*u.toNNReal) := by
  have ht : (0:ℝ)<T := by exact_mod_cast hT
  constructor
  · intro H u hu
    have hh : (T:ℝ)*u ∈ Icc (0:ℝ) T := ⟨mul_nonneg ht.le hu.1,by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hu.2)]⟩
    have en : ((T:ℝ)*u).toNNReal=T*u.toNNReal := by
      apply NNReal.eq; simp [hh.1,hu.1]
    simpa only [en] using H _ hh
  · intro H t hs
    have hh : t/(T:ℝ)∈Icc (0:ℝ) 1 := ⟨div_nonneg hs.1 ht.le,(div_le_iff₀ ht).mpr (by simpa using hs.2)⟩
    have en : T*(t/(T:ℝ)).toNNReal=t.toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_mul,Real.coe_toNNReal _ hh.1,Real.coe_toNNReal _ hs.1]
      field_simp
    simpa only [en] using H _ hh

private theorem linear_test (weak : Bool) {r : ℝ} (hr : 0<r) (x a : ℝ) :
    test weak 0 (x-r*a) ↔ test weak a (x/r) := by
  cases weak
  · change (0 < x-r*a) ↔ a<x/r
    rw [lt_div_iff₀ hr]; constructor <;> intro h <;> nlinarith only [h]
  · change (0 ≤ x-r*a) ↔ a≤x/r
    rw [le_div_iff₀ hr]; constructor <;> intro h <;> nlinarith only [h]

private theorem path_test {Ω : Type*} (weak : Bool) (B : ℝ≥0 → Ω → ℝ) {T : ℝ≥0}
    (hT : 0<T) (θ : ℝ) (m : OUGaussianKernel.Plane) (w : Fin 2 → Ω) (u : ℝ) :
    (test weak 0 (BridgeInnovations.pinned B (m 0) T (T*u.toNNReal) (w 0)) ∧
     test weak 0 (Real.sin θ*BridgeInnovations.pinned B (m 1) T (T*u.toNNReal) (w 1) -
       Real.cos θ*BridgeInnovations.pinned B (m 0) T (T*u.toNNReal) (w 0))) ↔
    (test weak (path (reflected B T) w (direction 0) u) (m 0/Real.sqrt T) ∧
     test weak (path (reflected B T) w (direction (Real.pi-θ)) u)
       (Real.sin θ*(m 1/Real.sqrt T)-Real.cos θ*(m 0/Real.sqrt T))) := by
  let r := Real.sqrt (T:ℝ)
  let X (i : Fin 2) := BridgeInnovations.pinned (reflected B T) 0 1 u.toNNReal (w i)
  have hr : 0<r := Real.sqrt_pos.2 (by exact_mod_cast hT)
  have h₁ : path (reflected B T) w (direction 0) u=X 0 := by simp [path,direction,X]
  have h₂ : path (reflected B T) w (direction (Real.pi-θ)) u =
      -Real.cos θ*X 0+Real.sin θ*X 1 := by simp [path,direction,X,Real.cos_pi_sub,Real.sin_pi_sub]
  simp only [rescaled B hT,h₁,h₂]
  change (test weak 0 (m 0-r*X 0) ∧ test weak 0 (Real.sin θ*(m 1-r*X 1)-Real.cos θ*(m 0-r*X 0))) ↔ _
  have e : Real.sin θ*(m 1-r*X 1)-Real.cos θ*(m 0-r*X 0) =
      (Real.sin θ*m 1-Real.cos θ*m 0)-r*(-Real.cos θ*X 0+Real.sin θ*X 1) := by ring
  rw [e,linear_test weak hr,linear_test weak hr]
  have f : (Real.sin θ*m 1-Real.cos θ*m 0)/r=Real.sin θ*(m 1/r)-Real.cos θ*(m 0/r) := by ring
  rw [f]

/-- The full joint law at both support faces, for any duration and either
open or closed survival. No independence of the projected maxima is used. -/
theorem stay_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 0<T)
    (weak : Bool) (θ : ℝ) (m : OUGaussianKernel.Plane) :
    (Measure.pi fun _ : Fin 2 => P) (stay weak B θ m T) =
      panelLaw (panelSet weak θ (m 0/Real.sqrt T,m 1/Real.sqrt T)) := by
  let D := reflected B T
  let μs : Fin 2 → Measure Ω := fun _ => P
  let S := panelSet weak θ (m 0/Real.sqrt T,m 1/Real.sqrt T)
  have hD : IsBrownianReal D P := (hB.smul hT.ne').neg
  have hpaths : ∀ᵐ w ∂Measure.pi μs, ∀ i : Fin 2,
      Continuous (fun t => D t (w i)) ∧ D 0 (w i)=0 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval μs i).quasiMeasurePreserving.ae
      (hD.cont.and hD.eval_zero_ae_eq_zero)
  have hid := pi_tape_ident hD.toIsPreBrownianReal
  have he : stay weak B θ m T =ᵐ[Measure.pi μs] (readTape D) ⁻¹' S := by
    filter_upwards [hpaths] with w hw
    have hc := fun i => (hw i).1
    have hz := fun i => (hw i).2
    apply propext
    change (∀ t ∈ Icc (0:ℝ) T, _) ↔ _
    rw [param hT (fun v => test weak 0 (BridgeInnovations.pinned B (m 0) T v (w 0)) ∧
      test weak 0 (Real.sin θ*BridgeInnovations.pinned B (m 1) T v (w 1)-
        Real.cos θ*BridgeInnovations.pinned B (m 0) T v (w 0)))]
    simp only [path_test weak B hT θ m w,forall_and]
    exact (all_gate (high_path hc hz (direction 0)) weak).and
      (all_gate (high_path hc hz (direction (Real.pi-θ))) weak)
  have hs : MeasurableSet S := measurable_panel _ _ _
  calc
    _ = (Measure.pi μs) ((readTape D) ⁻¹' S) := measure_congr he
    _ = P₀ (sampleTape ⁻¹' S) := (hid.measure_mem_eq hs).symm
    _ = _ := (Measure.map_apply_of_aemeasurable sample_meas hs).symm

/-- The countable tape of the bridge has the canonical maximum
and its exact marginal strict tail. -/
theorem high_tail {a : E} (ha : ‖a‖=1) {b : ℝ} (hb : 0≤b) :
    panelLaw.real {r | b < high a r}=Real.exp (-b^2) := by
  have hm : MeasurableSet {r : Tape | b < high a r} := measurableSet_lt measurable_const (high_meas a)
  rw [measureReal_def,panelLaw,Measure.map_apply_of_aemeasurable sample_meas hm]
  simpa only [Set.preimage_ofPred_eq,mem_preimage,Set.mem_ofPred_eq,sampleTape,high_raw,measureReal_def] using measure_lineMax_gt ha hb

/-- No atom occurs at any positive level: squeeze its mass between neighboring
strict Gaussian tails. -/
theorem high_no_atom {a : E} (ha : ‖a‖=1) {b : ℝ} (hb : 0<b) :
    panelLaw {r | high a r=b}=0 := by
  let S := {r : Tape | high a r=b}
  let U := {r : Tape | b<high a r}
  have hd : Disjoint S U := Set.disjoint_left.mpr (fun x (hx : high a x=b) (hu : b<high a x) => (not_lt_of_ge hx.le) hu)
  have hU : MeasurableSet U := measurableSet_lt measurable_const (high_meas a)
  have hle : ∀ᶠ u in 𝓝[<] b, panelLaw.real S ≤ Real.exp (-u^2)-Real.exp (-b^2) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb)] with u hu hu0
    have hu' : u<b := hu
    have hu0' : 0<u := hu0
    have hsub : S ∪ U ⊆ {r | u < high a r} := by
      rintro x (hx|hx)
      · exact hu'.trans_le (show high a x=b from hx).ge
      · exact hu'.trans hx
    have H := measureReal_mono (μ:=panelLaw) hsub
    rw [measureReal_union hd hU,show panelLaw.real U=_ from high_tail ha hb.le,
      high_tail ha hu0'.le] at H
    linarith
  have hcont : Continuous (fun u : ℝ => Real.exp (-u^2)-Real.exp (-b^2)) := by fun_prop
  have hlim : Tendsto (fun u : ℝ => Real.exp (-u^2)-Real.exp (-b^2)) (𝓝[<] b) (𝓝 0) := by
    have h : Tendsto (fun u : ℝ => Real.exp (-u^2)-Real.exp (-b^2)) (𝓝[<] b)
        (𝓝 (Real.exp (-b^2)-Real.exp (-b^2))) := (hcont.tendsto b).mono_left nhdsWithin_le_nhds
    rw [sub_self] at h
    exact h
  have : IsProbabilityMeasure panelLaw := by
    unfold panelLaw; exact Measure.isProbabilityMeasure_map sample_meas
  exact (measureReal_eq_zero_iff (measure_ne_top panelLaw _)).1 (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hle) measureReal_nonneg)

/-- At every interior start, weak and strict continuous survival have the
same probability. Only positivity of the two physical support distances is used. -/
theorem weak_eq_strict {θ : ℝ} {z : ℝ×ℝ} (hz : z ∈ OUPhysicalTransport.wedge θ) :
    panelLaw (panelSet true θ z)=panelLaw (panelSet false θ z) := by
  have h0 : ∀ᵐ r ∂panelLaw, high (direction 0) r ≠ z.1 := ae_iff.mpr (by
    simpa only [not_not] using high_no_atom (norm_direction 0) hz.1)
  have h1 : ∀ᵐ r ∂panelLaw, high (direction (Real.pi-θ)) r ≠ Real.sin θ*z.2-Real.cos θ*z.1 := ae_iff.mpr (by
    simpa only [not_not] using high_no_atom (norm_direction (Real.pi-θ)) hz.2)
  apply measure_congr
  filter_upwards [h0,h1] with r hr0 hr1
  apply propext
  change (_ ≤ _ ∧ _ ≤ _) ↔ (_ < _ ∧ _ < _)
  exact and_congr hr0.le_iff_lt hr1.le_iff_lt

/-- The fixed tape carries exactly the two original readings. -/
theorem product_reading (θ : ℝ) :
    (∫ r, high (direction 0) r * high (direction (Real.pi-θ)) r ∂panelLaw) = crossMoment θ := by
  rw [panelLaw,integral_map sample_meas
    (show AEStronglyMeasurable (fun r => high (direction 0) r * high (direction (Real.pi-θ)) r)
      (Measure.map sampleTape P₀) from ((high_meas _).mul (high_meas _)).aestronglyMeasurable)]
  simp only [sampleTape,high_raw,crossMoment]

end HearingTetrahedra.CrossMoment.BridgeDurationMaxima
