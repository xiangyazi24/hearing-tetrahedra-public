import HearingTetrahedra.CrossMoment.OUKillingAction
import HearingTetrahedra.CrossMoment.OUGridAction

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace HearingTetrahedra.CrossMoment.OUKernelSetLaw
open OUStopped OUModePath OUCanonicalPaths OUMovingGuard
open OUKilledDyadic

variable {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω} [IsProbabilityMeasure mu]
variable {B : ℝ≥0 → Ω → ℝ}

/-- Borel survival event obtained only from countably many evaluations. -/
def seen (th : ℝ) (Y : (Fin 2 → Ω) → ℝ → Plane) (n : ℕ) : Set (Fin 2 → Ω) :=
  {w | allowed (wedge th) (Y w) n}

def every (th : ℝ) (Y : (Fin 2 → Ω) → ℝ → Plane) : Set (Fin 2 → Ω) := ⋂ n : ℕ, seen th Y n

theorem free_mass {T : ℝ} (hT : 0<T) (x : Plane) : ∫⁻ y, free T x y = 1 := by
  simpa using (OUJumpLaw.jump_lintegral hT x (f:=fun _ : Plane => (1:ℝ≥0∞)) measurable_const).symm

/-- Only the ordinary Gaussian normalization is used to bound set masses. -/
theorem submass (th : ℝ) {T : ℝ} (hT : 0<T) (x : Plane) (S : Set Plane)
    {g : Plane → ℝ≥0∞} (hg : ∀ y, g y ≤ free T x y) :
    (∫⁻ y in S, g y ∂volume.restrict (wedge th)) ≤ 1 := by
  calc _ ≤ ∫⁻ y in wedge th, g y := setLIntegral_le_lintegral S g
       _ ≤ ∫⁻ y, g y := setLIntegral_le_lintegral _ g
       _ ≤ ∫⁻ y, free T x y := lintegral_mono hg
       _ = _ := free_mass hT x

theorem seen_meas {Y : (Fin 2 → Ω) → ℝ → Plane}
    (hm : ∀ n i, Measurable (fun w => Y w (OUExitLimit.node n i))) (th : ℝ) (n : ℕ) :
    MeasurableSet (seen th Y n) := measurable_allowed (wedge_measurable th) _ n (hm n)

/-- The test is the bounded indicator of the Borel endpoint set and vanishes
outside the physical wedge as the grid action requires. -/
theorem finite_set (hB : IsPreBrownianReal B mu) (hBm : ∀ t, Measurable (B t))
    {T : ℝ} (hT : 0<T) (th : ℝ) (x : Plane) (n : ℕ) {S : Set Plane} (hS : MeasurableSet S) :
    let Y := trajectory B x T
    product mu (seen th Y n ∩ (fun w => Y w 1) ⁻¹' S) =
      ∫⁻ y in S, killed th n T x y ∂volume.restrict (wedge th) := by
  classical
  let D := wedge th
  let Y := trajectory B x T
  let h := OUModeExhaustion.step T n
  let f := (D ∩ S).indicator (fun _ : Plane => (1:ℝ))
  let Z := seen th Y n ∩ (fun w => Y w 1) ⁻¹' S
  have hh : 0<h := div_pos hT (by positivity)
  have hD := wedge_measurable th
  have hZ : MeasurableSet Z := (seen_meas (fun _ _ => path_meas hBm x T _) th n).inter
    (hS.preimage (path_meas hBm x T 1))
  have ht : Test f := by
    refine ⟨measurable_const.indicator (hD.inter hS),1,by norm_num,fun y => ?_⟩
    by_cases H : y ∈ D ∩ S <;> simp [f,H]
  have fp (y : Plane) : 0 ≤ f y := by by_cases H : y ∈ D ∩ S <;> simp [f,H]
  have out (y : Plane) (hy : y ∉ D) : f y=0 := by simp [f,hy]
  have hfD : D.indicator f = f := by funext y; by_cases hy : y ∈ D <;> simp [hy,out]
  have htclock : (2:ℝ)^n*h=T := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using OUModeExhaustion.count_step T n
  have hg := OUGridAction.tape_nonneg th n hh ht fp out x
  rw [OUGridLaw.expectation hD h 1 ht, ← OUPathGrid.expectation_observed hB hD hh 1 ht] at hg
  rw [htclock] at hg
  have pathEq (w : Fin 2 → Ω) : OUPathPayoff.observed D 1 f (2^n) (OUPathGrid.path B x h w) =
      Z.indicator (fun _ => (1:ℝ)) w := by
    rw [← hfD,OUPathPayoff.observed_killed]
    have gn : ∀ k, OUPathGrid.path B x h w k = Y w (OUExitLimit.node n k) :=
      fun k => grid_node B x T w n k
    simp only [gn,last_node,one_pow,one_mul,f,Set.indicator_apply]
    by_cases A : allowed D (Y w) n
    · have A' : ∀ i ≤ 2^n, Y w (OUExitLimit.node n i) ∈ D := A
      have eD : Y w 1 ∈ D := by simpa only [last_node] using A (2^n) le_rfl
      rw [if_pos A']
      by_cases eS : Y w 1 ∈ S
      · rw [if_pos (show Y w 1 ∈ D ∩ S from ⟨eD,eS⟩),if_pos (show w ∈ Z from ⟨A,eS⟩)]
      · rw [if_neg (show Y w 1 ∉ D ∩ S from fun h => eS h.2),
          if_neg (show w ∉ Z from fun h => eS h.2)]
    · have nA : ¬(∀ i ≤ 2^n, Y w (OUExitLimit.node n i) ∈ D) := A
      rw [if_neg nA,if_neg (show w ∉ Z from fun h => A h.1)]
  have kernelEq : OUGridAction.action th n T (fun y => ENNReal.ofReal (f y)) x =
      ∫⁻ y in S, killed th n T x y ∂volume.restrict D := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure Plane)) hD] with y hy
    by_cases hyS : y ∈ S <;> simp [f,D,Set.indicator,hy,hyS]
  have hr : (product mu Z).toReal = (∫⁻ y in S, killed th n T x y ∂volume.restrict D).toReal := by
    rw [← kernelEq,← hg]
    refine Eq.trans ?_ (integral_congr_ae (ae_of_all _ fun w => (pathEq w).symm))
    rw [integral_indicator_const (1:ℝ) hZ]
    simp [Measure.real]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ((submass th hT x S
    (fun y => killed_le_free th n hT x y)).trans_lt ENNReal.one_lt_top).ne).mp hr

omit [MeasurableSpace Ω] in
private theorem nested (th : ℝ) (Y : (Fin 2 → Ω) → ℝ → Plane) : Antitone (seen th Y) := by
  apply antitone_nat_of_succ_le
  intro n w hw i hi
  have hij : 2*i ≤ 2^(n+1) := by rw [pow_succ]; omega
  have eqn : OUExitLimit.node (n+1) (2*i) = OUExitLimit.node n i := by
    unfold OUExitLimit.node
    push_cast; rw [pow_succ]; ring
  simpa only [eqn] using hw (2*i) hij

/-- Equality of finite Borel measures by testing every endpoint set. Hence
nonlinear or unbounded endpoint payoffs need not themselves be bounded tests. -/
theorem endpoint_law (hB : IsPreBrownianReal B mu) (hBm : ∀ t, Measurable (B t))
    {T : ℝ} (hT : 0<T) (th : ℝ) (x : Plane) :
    let Y := trajectory B x T
    ((product mu).restrict (every th Y)).map (fun w => Y w 1) =
      (volume.restrict (wedge th)).withDensity (fun z => limit th T x z) := by
  classical
  let Y := trajectory B x T
  let P := product mu
  let D := wedge th
  have hmS (n : ℕ) := seen_meas (fun _ _ => path_meas hBm x T _) th n
  have hmE : MeasurableSet (every th Y) := MeasurableSet.iInter hmS
  have hmY : Measurable (fun w => Y w 1) := path_meas hBm x T 1
  ext S hS
  rw [Measure.map_apply hmY hS,Measure.restrict_apply (hmY hS),withDensity_apply _ hS]
  let seq := fun n => seen th Y n ∩ (fun w => Y w 1) ⁻¹' S
  have hm (n : ℕ) : MeasurableSet (seq n) := (hmS n).inter (hmY hS)
  have ha : Antitone seq := fun _ _ h w hw => ⟨nested th Y h hw.1, hw.2⟩
  have fine := tendsto_measure_iInter_atTop (μ:=P) (fun n => (hm n).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  have interEq : (⋂ n : ℕ,seq n) = (fun w => Y w 1) ⁻¹' S ∩ every th Y := by
    ext w; simp only [seq,every,Set.mem_iInter,Set.mem_inter_iff]
    exact ⟨fun h => ⟨(h 0).2,fun n => (h n).1⟩,fun h n => ⟨h.2 n,h.1⟩⟩
  rw [interEq] at fine
  let nu := (volume.restrict D).restrict S
  have fmeas (n : ℕ) : Measurable (fun z => killed th n T x z) :=
    (measurable_killed th n T).comp (measurable_const.prodMk measurable_id)
  have fbound : (∫⁻ y, free T x y ∂nu) ≠ ∞ := ((submass th hT x S
    (g:=fun y => free T x y) (fun _ => le_rfl)).trans_lt ENNReal.one_lt_top).ne
  have dom (n : ℕ) : (fun z => killed th n T x z) ≤ᵐ[nu] fun z => free T x z :=
    .of_forall (killed_le_free th n hT x)
  have dc := tendsto_lintegral_of_dominated_convergence (μ:=nu) (fun y => free T x y)
    fmeas dom fbound (.of_forall (killed_tendsto th hT x))
  have ker : Tendsto (fun n => P (seq n)) atTop (𝓝 (∫⁻ y, limit th T x y ∂nu)) := by
    apply dc.congr'
    exact .of_forall fun n => (finite_set hB hBm hT th x n hS).symm
  exact tendsto_nhds_unique fine ker

end HearingTetrahedra.CrossMoment.OUKernelSetLaw
