import HearingTetrahedra.CrossMoment.OUModePath
import HearingTetrahedra.CrossMoment.OUModeEnvelope
import HearingTetrahedra.CrossMoment.OUWedgeWalls

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HearingTetrahedra.CrossMoment.OUMovingGuard
open OUStopped OUWedgeGenerator OUExitLimit OUModePath OUModeExhaustion

def survives (th : ℝ) (Y : ℝ → Plane) := ∀ t ∈ Icc (0:ℝ) 1, Y t ∈ OUKilledDyadic.wedge th

theorem depth_pos {th : ℝ} {x : Plane} : 0 < depth th x ↔ x ∈ OUKilledDyadic.wedge th := by
  constructor
  · intro h; exact lt_min_iff.mp (lt_min_iff.mp h).2
  · rintro ⟨h0,h1⟩
    have hz : coord x ≠ 0 := fun h => (ne_of_gt h0) (by simpa using congrArg Complex.im h)
    exact lt_min_iff.mpr ⟨norm_pos_iff.mpr hz,lt_min_iff.mpr ⟨h0,h1⟩⟩

theorem boundary_zero {th : ℝ} (hth : 0 < th) (hpi : th < Real.pi) (k j : ℕ) (x : Plane)
    (hz : depth th x = 0) : |mode ((k:ℝ)*Real.pi/th) j x| = 0 := by
  have h := (le_min_iff.mp hz.ge).2
  obtain ⟨h0,h1⟩ := le_min_iff.mp h
  have hw : x 0 = 0 ∨ Real.sin th*x 1 - Real.cos th*x 0 = 0 := by
    by_contra! hn
    have hp := depth_pos.mpr (show x ∈ OUKilledDyadic.wedge th from
      ⟨lt_of_le_of_ne h0 (Ne.symm hn.1),lt_of_le_of_ne h1 (Ne.symm hn.2)⟩)
    linarith
  rw [OUWedgeWalls.physical_wall_zero hth hpi k j x h0 h1 hw,abs_zero]

/-- If the ordinary dyadic test is eventually exact on a path, so is the
shrinking-guard test. Strict survival uses compact positive clearance;
failed ordinary survival uses set inclusion, not any uniform rate. -/
theorem eventual_guard {th m T : ℝ} {j : ℕ} (e : Exhaustion th m j T) (Y : ℝ → Plane)
    (hY : ContinuousOn Y (Icc 0 1))
    (stable : ∀ᶠ n : ℕ in atTop, allowed (OUKilledDyadic.wedge th) Y n ↔ survives th Y) :
    ∀ᶠ n : ℕ in atTop, allowed (safe th (e.a n) (e.b n)) Y n ↔ survives th Y := by
  by_cases h : survives th Y
  · have hd := (depth_continuous th).comp_continuousOn hY
    have hr := coord_continuous.norm.comp_continuousOn hY
    obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) hd
    obtain ⟨v,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) hr
    have la := e.azero.eventually_lt_const (depth_pos.mpr (h u hu))
    have lb := (tendsto_atTop.1 e.binfty) (‖coord (Y v)‖+1)
    filter_upwards [la,lb] with n hn hb
    exact iff_of_true (fun i hi => ⟨hn.trans_le ((isMinOn_iff.mp hmin) _ (node_mem n i hi)),
      (lt_of_le_of_lt ((isMaxOn_iff.mp hmax) _ (node_mem n i hi)) (lt_add_one _)).trans_le hb⟩) h
  · filter_upwards [stable] with n hn
    exact iff_of_false (fun hs => h (hn.mp fun i hi => (safe_live th _ _ (e.apos n).le (hs i hi)).1)) h

/-- The finite-event proof needs only measurability of the finitely sampled coordinates. -/
theorem measurable_allowed {S : Type*} [MeasurableSpace S] {D : Set Plane}
    (hD : MeasurableSet D) (Y : S → ℝ → Plane) (n : ℕ)
    (h : ∀ i, Measurable (fun w => Y w (node n i))) :
    MeasurableSet {w | allowed D (Y w) n} := by
  have he : {w | allowed D (Y w) n} = ⋂ i : Fin (2^n+1), {w | Y w (node n i.val) ∈ D} := by
    ext w; simp only [Set.mem_ofPred_eq,Set.mem_iInter,allowed]
    constructor
    · intro h i; exact h i.val (by omega)
    · intro h i hi; exact h ⟨i,by omega⟩
  rw [he]; exact MeasurableSet.iInter fun i => hD.preimage (h i.val)

/-- Convergence of the signed terminal expectations at each good starting
point. Integrability concerns only one uncut endpoint random variable. -/
theorem terminal {S : Type*} [MeasurableSpace S] {mu : Measure S}
    {th m T : ℝ} {j : ℕ} (e : Exhaustion th m j T) (Y : S → ℝ → Plane)
    (hY : ∀ n i, Measurable fun w => Y w (node n i))
    (hpath : ∀ᵐ w ∂mu, ContinuousOn (Y w) (Icc 0 1) ∧
      ∀ᶠ n : ℕ in atTop, allowed (OUKilledDyadic.wedge th) (Y w) n ↔ survives th (Y w))
    (U : S → ℝ) (hU : Integrable U mu) :
    Tendsto (fun n => ∫ w, ({v | allowed (safe th (e.a n) (e.b n)) (Y v) n} : Set S).indicator U w ∂mu)
      atTop (𝓝 (∫ w, ({v | survives th (Y v)} : Set S).indicator U w ∂mu)) := by
  classical
  apply tendsto_integral_of_dominated_convergence (fun w => ‖U w‖)
  · intro n; exact (hU.indicator (measurable_allowed (safe_measurable _ _ _) Y n (hY n))).aestronglyMeasurable
  · exact hU.norm
  · intro n; exact .of_forall fun w => by
      by_cases h : allowed (safe th (e.a n) (e.b n)) (Y w) n <;> simp [Set.indicator,h]
  · filter_upwards [hpath] with w hw
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventual_guard e (Y w) hw.1 hw.2] with n hn
    by_cases h : survives th (Y w) <;> simp [Set.indicator,hn,h]

end HearingTetrahedra.CrossMoment.OUMovingGuard
