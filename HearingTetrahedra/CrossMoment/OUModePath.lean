import HearingTetrahedra.CrossMoment.OUModeExhaustion
import HearingTetrahedra.CrossMoment.OUPathGrid

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace HearingTetrahedra.CrossMoment.OUModePath
open OUStopped OUWedgeGenerator OUModeExhaustion OUExitLimit

/-- Time has been normalized once; both endpoints are sampled. -/
def trajectory {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x : Plane) (T : ℝ)
    (w : Fin 2 → Ω) (t : ℝ) : Plane := fun i => OUSupMoment.coord B (x i) (T*t) (w i)

theorem grid_node {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x : Plane) (T : ℝ)
    (w : Fin 2 → Ω) (n i : ℕ) : OUPathGrid.path B x (step T n) w i =
      trajectory B x T w (node n i) := by
  funext r
  have he : (i:ℝ)*step T n = T*node n i := by unfold step node; ring
  simp only [trajectory,OUPathGrid.path,he]

theorem last_node (n : ℕ) : node n (2^n) = 1 := by
  unfold node; exact div_self (by positivity)

def allowed (D : Set Plane) (Y : ℝ → Plane) (n : ℕ) := ∀ i ≤ 2^n, Y (node n i) ∈ D

private theorem restrictTest {D : Set Plane} (hD : MeasurableSet D) {f : Plane → ℝ}
    (hf : Test f) : Test (D.indicator f) := by
  classical
  obtain ⟨C,hC,H⟩ := hf.2
  refine ⟨hf.1.indicator hD,C,hC,fun x => ?_⟩
  by_cases hx : x ∈ D <;> simp [hx,H,hC]

private theorem test_abs {f : Plane → ℝ} (hf : Test f) : Test (fun x => |f x|) := by
  obtain ⟨C,hC,H⟩ := hf.2
  exact ⟨hf.1.abs,C,hC,fun x => by simpa using H x⟩

theorem cutoff_test {K : Set Plane} {m : ℝ} {j : ℕ} {f : Plane → ℝ}
    (hc : OUAnnularCutoff.CutoffData K m j f) : Test f := by
  obtain ⟨C,H⟩ := hc.smooth.continuous.bounded_above_of_compact_support hc.compact
  exact ⟨hc.smooth.continuous.measurable,max C 0,le_max_right _ _,fun x => by
    simpa only [Real.norm_eq_abs] using (H x).trans (le_max_left C 0)⟩

/-- The killed endpoint integral has the original mode, not a cutoff
depending on the mesh. Survival includes that final endpoint. -/
theorem killed_integral {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
    [IsProbabilityMeasure mu] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B mu)
    {th a b m T lam : ℝ} {j : ℕ} {f : Plane → ℝ} (hT : 0<T) (ha : 0≤a)
    (hc : OUAnnularCutoff.CutoffData (OUAnnularCutoff.guard th a b) m j f)
    (x : Plane) (n : ℕ) :
    let D := safe th a b
    evolve D (step T n) (Real.exp (lam*step T n)) (D.indicator f) (2^n) x =
      Real.exp (lam*T) * ∫ w, ({v | allowed D (trajectory B x T v) n} : Set (Fin 2 → Ω)).indicator
        (fun v => mode m j (trajectory B x T v 1)) w ∂Measure.pi (fun _ : Fin 2 => mu) := by
  classical
  let D := safe th a b
  have hD := safe_measurable th a b
  have hstep : 0 < step T n := div_pos hT (by positivity)
  dsimp only
  rw [← OUPathGrid.expectation_observed hB hD hstep _ (restrictTest hD (cutoff_test hc)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [OUPathPayoff.observed_killed]
  simp only [grid_node,weight_pow,last_node]
  by_cases h : allowed D (trajectory B x T w) n
  · have hy : trajectory B x T w 1 ∈ D := by simpa only [last_node] using h (2^n) le_rfl
    have he := (hc.agrees _ (OUAnnularCutoff.live_subset_guard th a b (safe_live th a b ha hy))).self_of_nhds
    simp only [Set.indicator,D,allowed,Set.mem_ofPred_eq] at h ⊢
    rw [if_pos h]
    exact congrArg _ (he.trans (if_pos h).symm)
  · simp only [Set.indicator,D,allowed,Set.mem_ofPred_eq] at h ⊢
    rw [if_neg h]
    exact ((congrArg _ (if_neg h)).trans (mul_zero _)).symm

/-- Exact identification of the first outside payoff, including indices
zero and 2^n. No independently sampled exit event is substituted. -/
theorem exit_integral {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
    [IsProbabilityMeasure mu] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B mu)
    {th a b T : ℝ} {f : Plane → ℝ} (hT : 0<T) (hf : Test f) (x : Plane) (n : ℕ) :
    let D := safe th a b
    let Y := trajectory B x T
    evolve D (step T n) 1 (Dᶜ.indicator (fun z => |f z|)) (2^n) x =
      ∫ w, OUExitPayoff.payoff n (OUExitPayoff.wall (depth th ∘ Y w)
        ((fun z => ‖coord z‖) ∘ Y w) a b) (f ∘ Y w) ∂Measure.pi (fun _ : Fin 2 => mu) := by
  classical
  let D := safe th a b
  have hD := safe_measurable th a b
  dsimp only
  rw [← OUPathGrid.expectation_observed hB hD (show 0 < step T n from div_pos hT (by positivity))
    1 (restrictTest hD.compl (test_abs hf))]
  apply integral_congr_ae
  filter_upwards with w
  let Y := trajectory B x T w
  let g := OUExitPayoff.wall (depth th ∘ Y) ((fun z => ‖coord z‖) ∘ Y) a b
  have ok (i : ℕ) : 0 < g (node n i) ↔ OUPathGrid.path B x (step T n) w i ∈ D := by
    rw [grid_node]; simp only [g,OUExitPayoff.wall,Function.comp_apply,lt_min_iff,sub_pos,D,safe,Set.mem_ofPred_eq,Y]
  by_cases hit : ∃ i ≤ 2^n, g (node n i) ≤ 0
  · obtain ⟨i,hi,hbad⟩ := OUExitPayoff.first_of_rejection hit
    have out := fun h => (not_lt_of_ge hbad.1) ((ok i).mpr h)
    rw [OUPathPayoff.observed_first D 1 _ (2^n) i _ hi out (fun k hk => (ok k).mp (hbad.2 k hk)),
      OUExitPayoff.payoff_eq_at hi hbad,Set.indicator_of_mem (Set.mem_compl out),one_pow,one_mul,grid_node]
    rfl
  · have all (i : ℕ) (hi : i ≤ 2^n) := (ok i).mp (lt_of_not_ge (fun h => hit ⟨i,hi,h⟩))
    rw [OUPathPayoff.observed_live D 1 _ (2^n) _ all,Set.indicator_of_notMem
      (show OUPathGrid.path B x (step T n) w (2^n) ∉ Dᶜ from fun hc => hc (all _ le_rfl)),mul_zero]
    unfold OUExitPayoff.payoff
    symm; apply Finset.sum_eq_zero
    intro i hi
    have notBad : ¬ OUExitPayoff.FirstBad n g i := fun h => hit ⟨i,by
      have := Finset.mem_range.mp hi; omega,h.1⟩
    exact if_neg notBad

end HearingTetrahedra.CrossMoment.OUModePath
