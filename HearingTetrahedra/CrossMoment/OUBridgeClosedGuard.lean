import HearingTetrahedra.CrossMoment.OUBridgeCylinder
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace HearingTetrahedra.CrossMoment.OUBridgeClosedGuard
open OUGaussianKernel OUKilledDyadic OUWarpedGrid OUGridFlatten OUGridMarks OUBridgeCylinder
open BridgeInnovations BridgeChainDensity

def closedWedge (θ : ℝ) : Set Plane := {x | 0 ≤ x 0 ∧ 0 ≤ Real.sin θ*x 1-Real.cos θ*x 0}

theorem closedWedge_closed (θ : ℝ) : IsClosed (closedWedge θ) :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le continuous_const
      ((continuous_const.mul (continuous_apply 1)).sub (continuous_const.mul (continuous_apply 0))))

private theorem graph_ae (a : ℝ) : ∀ᵐ y : Plane, y 1 ≠ a*y 0 := by
  have hp : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure ℝ).prod volume, p.2 ≠ a*p.1 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_snd
      (measurable_const.mul measurable_fst)).compl)).mpr
    exact Eventually.of_forall (fun x ↦ (volume : Measure ℝ).ae_ne (a*x))
  exact (volume_preserving_piFinTwo (fun _ ↦ ℝ)).quasiMeasurePreserving.ae hp

theorem wedge_ae_eq {θ : ℝ} (hθ : 0<Real.sin θ) : wedge θ =ᵐ[volume] closedWedge θ := by
  have h0 : ∀ᵐ y : Plane, y 0 ≠ 0 := Measure.ae_eval_ne (fun _ : Fin 2 ↦ (volume : Measure ℝ)) 0 0
  filter_upwards [h0,graph_ae (Real.cos θ/Real.sin θ)] with y h0y h1y
  have hd : Real.sin θ*y 1-Real.cos θ*y 0 ≠ 0 := by
    intro hf
    apply h1y
    field_simp [hθ.ne']
    linarith
  apply propext
  exact ⟨fun h ↦ ⟨h.1.le,h.2.le⟩,fun h ↦ ⟨lt_of_le_of_ne h.1 h0y.symm,lt_of_le_of_ne h.2 hd.symm⟩⟩

theorem wedgeArray_restrict {θ : ℝ} (hθ : 0<Real.sin θ) (n : ℕ) :
    (volume : Measure (Fin n → Plane)).restrict (univ.pi fun _ ↦ wedge θ) =
    (volume : Measure (Fin n → Plane)).restrict (univ.pi fun _ ↦ closedWedge θ) := by
  have h := Measure.restrict_congr_set (wedge_ae_eq hθ)
  change (Measure.pi (fun _ : Fin n ↦ (volume : Measure Plane))).restrict _ =
    (Measure.pi (fun _ : Fin n ↦ (volume : Measure Plane))).restrict _
  simp only [Measure.restrict_pi_pi,h]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

def point (B : ℝ≥0 → Ω → ℝ) (x : Plane) (τ t : ℝ) (w : Fin 2 → Ω) : Plane :=
  fun j ↦ pinned B (x j) (finish τ) t.toNNReal (w j)

def cyl (D : Set Plane) (B : ℝ≥0 → Ω → ℝ) (x : Plane) (τ : ℝ) (n : ℕ) : Set (Fin 2 → Ω) :=
  {w | ∀ u ∈ marks n 0 τ, point B x τ (elapsed τ u) w ∈ D}

def stay (D : Set Plane) (B : ℝ≥0 → Ω → ℝ) (x : Plane) (τ : ℝ) : Set (Fin 2 → Ω) :=
  {w | ∀ t ∈ Icc 0 (Real.sinh τ), point B x τ t w ∈ D}

omit [MeasurableSpace Ω] in
theorem cyl_array (D : Set Plane) (B : ℝ≥0 → Ω → ℝ) (x : Plane) (τ : ℝ) (n : ℕ) :
    cyl D B x τ n = {w | ∀ i : Fin (marks n 0 τ).length,
      (fun j : Fin 2 ↦ pinned B (x j) (finish τ) (tick τ n i.succ) (w j)) ∈ D} := by
  ext w
  change (∀ u ∈ marks n 0 τ, point B x τ (elapsed τ u) w ∈ D) ↔ _
  constructor
  · intro h i
    exact h _ (List.get_mem _ i)
  · intro h u hu
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
    exact h i

theorem brownGrid_closed {θ τ : ℝ} (hθ : 0<Real.sin θ) (hτ : 0<τ)
    (hB : IsPreBrownianReal B P) (n : ℕ) (x : Plane) :
    brownGrid θ (elapsed τ) n 0 τ x x = ENNReal.ofReal (heat (finish τ) x x) *
      (Measure.pi fun _ : Fin 2 ↦ P) (cyl (closedWedge θ) B x τ n) := by
  rw [cyl_array,brownGrid_array,
    BridgeGuardProduct.guard_free_product hB x (finish τ) (tick τ n)
      (tick_zero hτ n) (tick_strict hτ n) (tick_before hτ n) (closedWedge_closed θ).measurableSet,
    wedgeArray_restrict hθ]
  exact lintegral_congr (pathMass_segments hτ n x)

theorem cyl_nullMeas {D : Set Plane} (hD : MeasurableSet D) {τ : ℝ} (hτ : 0<τ)
    (hB : IsPreBrownianReal B P) (x : Plane) (n : ℕ) :
    NullMeasurableSet (cyl D B x τ n) (Measure.pi (fun _ : Fin 2 ↦ P)) := by
  let N := (marks n 0 τ).length
  let F := fun (w : Fin 2 → Ω) (i : Fin N) (j : Fin 2) ↦
    pinned B (x j) (finish τ) (tick τ n i.succ) (w j)
  let S : Set (Fin N → Plane) := univ.pi (fun _ ↦ D)
  have hS : MeasurableSet S := MeasurableSet.univ_pi (fun _ ↦ hD)
  have hF : AEMeasurable F (Measure.pi (fun _ : Fin 2 ↦ P)) :=
    (BridgePlanarDensity.law_positions hB x (finish τ) (tick τ n)
      (tick_zero hτ n) (tick_strict hτ n) (tick_before hτ n)).aemeasurable
  have e : cyl D B x τ n = F ⁻¹' S := by
    rw [cyl_array]; ext w; simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_univ_pi,S,F]
    exact Iff.rfl
  rw [e]
  apply (hF.measurable_mk hS).nullMeasurableSet.congr
  filter_upwards [hF.ae_eq_mk] with w hw
  change (hF.mk F w ∈ S) = (F w ∈ S)
  rw [hw]

omit [MeasurableSpace Ω] in
theorem cyl_antitone (D : Set Plane) (B : ℝ≥0 → Ω → ℝ) (x : Plane) (τ : ℝ) : Antitone (cyl D B x τ) := by
  apply antitone_nat_of_succ_le
  intro n w hw u hu
  exact hw _ (nested n 0 τ hu)

theorem point_continuous (hB : IsBrownianReal B P) (x : Plane) (τ : ℝ) :
    ∀ᵐ w ∂Measure.pi (fun _ : Fin 2 ↦ P), Continuous (fun t : ℝ ↦ point B x τ t w) := by
  let : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have he (j : Fin 2) : ∀ᵐ w ∂Measure.pi (fun _ : Fin 2 ↦ P), Continuous (fun u ↦ B u (w j)) :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ P) j).quasiMeasurePreserving.ae hB.cont
  filter_upwards [ae_all_iff.mpr he] with w hw
  apply continuous_pi
  intro j
  change Continuous (fun t : ℝ ↦ x j + Real.sqrt 2 *
    (B t.toNNReal (w j) - (t.toNNReal:ℝ)/(finish τ:ℝ)*B (finish τ) (w j)))
  exact continuous_const.add (continuous_const.mul (((hw j).comp continuous_real_toNNReal).sub
    (((continuous_subtype_val.comp continuous_real_toNNReal).div_const _).mul continuous_const)))

theorem cyl_measure_limit {D : Set Plane} (hD : IsClosed D) {τ : ℝ} (hτ : 0<τ)
    (hB : IsBrownianReal B P) (x : Plane) :
    Tendsto (fun n ↦ (Measure.pi (fun _ : Fin 2 ↦ P)) (cyl D B x τ n)) atTop
      (𝓝 ((Measure.pi (fun _ : Fin 2 ↦ P)) (stay D B x τ))) := by
  let : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have he : (⋂ n, cyl D B x τ n) =ᵐ[Measure.pi (fun _ : Fin 2 ↦ P)] stay D B x τ := by
    filter_upwards [point_continuous hB x τ] with w hw
    apply propext
    change w ∈ (⋂ n, cyl D B x τ n) ↔ w ∈ stay D B x τ
    simp only [Set.mem_iInter,cyl,stay,Set.mem_ofPred_eq]
    exact closed_samples_iff hD hτ hw.continuousOn
  rw [← measure_congr he]
  exact tendsto_measure_iInter_atTop
    (fun n ↦ cyl_nullMeas hD.measurableSet hτ hB.toIsPreBrownianReal x n)
    (cyl_antitone D B x τ) ⟨0,measure_ne_top _ _⟩

/-- Pointwise for every interior start, not a conditioned value chosen on the diagonal. -/
theorem limit_diagonal {θ τ : ℝ} (hθ : 0<Real.sin θ) (hτ : 0<τ)
    (hB : IsBrownianReal B P) (x : Plane) (hx : x ∈ wedge θ) :
    limit θ τ x x = (ENNReal.ofReal (Real.exp τ*Real.exp (-(Real.exp τ-1)^2*OUGaussianKernel.sq x/
      (4*OUBridge.brownTime (Real.exp τ)))) * ENNReal.ofReal (heat (finish τ) x x)) *
      (Measure.pi (fun _ : Fin 2 ↦ P)) (stay (closedWedge θ) B x τ) := by
  let : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let K := ENNReal.ofReal (Real.exp τ*Real.exp (-(Real.exp τ-1)^2*OUGaussianKernel.sq x/
        (4*OUBridge.brownTime (Real.exp τ)))) * ENNReal.ofReal (heat (finish τ) x x)
  have he (n : ℕ) : killed θ n τ x x =
      K * (Measure.pi (fun _ : Fin 2 ↦ P)) (cyl (closedWedge θ) B x τ n) := by
    rw [killed_of_mem hx hx,grid_diagonal θ hτ,brownGrid_closed hθ hτ hB.toIsPreBrownianReal]
    dsimp only [K]; ac_rfl
  have hk : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hp := ENNReal.Tendsto.mul (tendsto_const_nhds (x:=K))
    (Or.inr (measure_ne_top (Measure.pi (fun _ : Fin 2 ↦ P)) _))
    (cyl_measure_limit (closedWedge_closed θ) hτ hB x) (Or.inr hk)
  apply tendsto_nhds_unique (killed_tendsto θ hτ x x)
  simpa only [he] using hp

end HearingTetrahedra.CrossMoment.OUBridgeClosedGuard
