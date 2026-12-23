import HearingTetrahedra.CrossMoment.OUFreeIntegration
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace HearingTetrahedra.CrossMoment.OUKilledDyadic
open OUGaussianKernel

def wedge (θ : ℝ) : Set Plane := {x | 0 < x 0 ∧ 0 < Real.sin θ*x 1-Real.cos θ*x 0}

theorem wedge_measurable (θ : ℝ) : MeasurableSet (wedge θ) := by
  apply (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
  refine measurableSet_lt (f := fun _ => (0:ℝ))
    (g := fun x : Plane => Real.sin θ*x 1-Real.cos θ*x 0) measurable_const ?_
  fun_prop

def free (t : ℝ) (x z : Plane) : ℝ≥0∞ := ENNReal.ofReal (density (Real.exp (-t)) x z)

theorem free_half {t : ℝ} (ht : 0 < t) (x z : Plane) :
    (∫⁻ y : Plane, free (t/2) x y * free (t/2) y z) = free t x z := by
  have hp := Real.exp_pos (-(t/2))
  have h1 : Real.exp (-(t/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hE : Real.exp (-(t/2))*Real.exp (-(t/2)) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  simpa only [free,hE] using OUFreeIntegration.lintegral_chapman hp h1 hp h1 x z

def grid (θ : ℝ) : ℕ → ℝ → Plane → Plane → ℝ≥0∞
  | 0, t, x, z => free t x z
  | n+1, t, x, z => ∫⁻ y in wedge θ, grid θ n (t/2) x y * grid θ n (t/2) y z

theorem measurable_grid (θ : ℝ) (n : ℕ) (t : ℝ) :
    Measurable (fun p : Plane × Plane ↦ grid θ n t p.1 p.2) := by
  induction n generalizing t with
  | zero =>
    unfold grid free density normal OUGaussianKernel.sq
    fun_prop
  | succ n ih =>
    have h := ih (t/2)
    have hL : Measurable (fun p : (Plane × Plane) × Plane ↦ grid θ n (t/2) p.1.1 p.2) :=
      h.comp (measurable_fst.fst.prodMk measurable_snd)
    have hR : Measurable (fun p : (Plane × Plane) × Plane ↦ grid θ n (t/2) p.2 p.1.2) :=
      h.comp (measurable_snd.prodMk measurable_fst.snd)
    exact (hL.mul hR).lintegral_prod_right' (ν := volume.restrict (wedge θ))

theorem grid_succ_le (θ : ℝ) (n : ℕ) (t : ℝ) (ht : 0 < t) (x z : Plane) :
    grid θ (n+1) t x z ≤ grid θ n t x z := by
  induction n generalizing t x z with
  | zero =>
    exact (setLIntegral_le_lintegral (wedge θ) (fun y : Plane ↦
      free (t/2) x y * free (t/2) y z)).trans_eq (free_half ht x z)
  | succ n ih =>
    change (∫⁻ y in wedge θ, grid θ (n+1) (t/2) x y * grid θ (n+1) (t/2) y z) ≤
      ∫⁻ y in wedge θ, grid θ n (t/2) x y * grid θ n (t/2) y z
    exact lintegral_mono (fun y ↦ mul_le_mul (ih (t/2) (by linarith) x y)
      (ih (t/2) (by linarith) y z) bot_le bot_le)

theorem grid_antitone (θ : ℝ) {t : ℝ} (ht : 0 < t) (x z : Plane) :
    Antitone fun n ↦ grid θ n t x z := antitone_nat_of_succ_le (fun n ↦ grid_succ_le θ n t ht x z)

theorem grid_le_free (θ : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) (x z : Plane) :
    grid θ n t x z ≤ free t x z := grid_antitone θ ht x z (Nat.zero_le n)

def killed (θ : ℝ) (n : ℕ) (t : ℝ) (x z : Plane) : ℝ≥0∞ :=
  ((wedge θ) ×ˢ (wedge θ)).indicator (fun p ↦ grid θ n t p.1 p.2) (x,z)

theorem measurable_killed (θ : ℝ) (n : ℕ) (t : ℝ) :
    Measurable (fun p : Plane × Plane ↦ killed θ n t p.1 p.2) :=
  (measurable_grid θ n t).indicator ((wedge_measurable θ).prod (wedge_measurable θ))

theorem killed_antitone (θ : ℝ) {t : ℝ} (ht : 0 < t) (x z : Plane) :
    Antitone fun n ↦ killed θ n t x z := by
  intro i j hij
  by_cases h : (x,z) ∈ (wedge θ ×ˢ wedge θ)
  · simpa only [killed,indicator_of_mem h] using grid_antitone θ ht x z hij
  · simp only [killed,indicator_of_notMem h,le_refl]

theorem killed_le_free (θ : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) (x z : Plane) :
    killed θ n t x z ≤ free t x z := by
  by_cases h : (x,z) ∈ (wedge θ ×ˢ wedge θ)
  · simpa only [killed,indicator_of_mem h] using grid_le_free θ n ht x z
  · simp only [killed,indicator_of_notMem h,zero_le]

theorem killed_of_mem {θ : ℝ} {x z : Plane} (hx : x ∈ wedge θ) (hz : z ∈ wedge θ)
    (n : ℕ) (t : ℝ) : killed θ n t x z = grid θ n t x z :=
  indicator_of_mem (show (x,z) ∈ (wedge θ ×ˢ wedge θ) from ⟨hx,hz⟩) _

theorem killed_left_out {θ : ℝ} {x : Plane} (hx : x ∉ wedge θ) (n : ℕ) (t : ℝ) (z : Plane) :
    killed θ n t x z = 0 := by simp [killed,Set.indicator,hx]

theorem killed_right_out {θ : ℝ} {z : Plane} (hz : z ∉ wedge θ) (n : ℕ) (t : ℝ) (x : Plane) :
    killed θ n t x z = 0 := by simp [killed,Set.indicator,hz]

theorem killed_succ (θ : ℝ) (n : ℕ) (t : ℝ) (x z : Plane) :
    killed θ (n+1) t x z =
      ∫⁻ y in wedge θ, killed θ n (t/2) x y * killed θ n (t/2) y z := by
  by_cases hx : x ∈ wedge θ
  · by_cases hz : z ∈ wedge θ
    · rw [killed_of_mem hx hz]
      change (∫⁻ y in wedge θ, grid θ n (t/2) x y * grid θ n (t/2) y z) = _
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (wedge_measurable θ)] with y hy
      rw [killed_of_mem hx hy,killed_of_mem hy hz]
    · simp only [killed_right_out hz,mul_zero,lintegral_zero]
  · simp only [killed_left_out hx,zero_mul,lintegral_zero]

/-- Limit along successively doubled grid restrictions. -/
def limit (θ t : ℝ) (x z : Plane) : ℝ≥0∞ := ⨅ n : ℕ, killed θ n t x z

theorem measurable_limit (θ t : ℝ) : Measurable (fun p : Plane × Plane ↦ limit θ t p.1 p.2) :=
  Measurable.iInf (fun n ↦ measurable_killed θ n t)

theorem limit_ne_top (θ : ℝ) {t : ℝ} (ht : 0 < t) (x z : Plane) : limit θ t x z ≠ ∞ := by
  have h : limit θ t x z ≤ killed θ 0 t x z := iInf_le _ 0
  exact ((h.trans (killed_le_free θ 0 ht x z)).trans_lt ENNReal.ofReal_lt_top).ne

theorem killed_tendsto (θ : ℝ) {t : ℝ} (ht : 0 < t) (x z : Plane) :
    Tendsto (fun n ↦ killed θ n t x z) atTop (𝓝 (limit θ t x z)) :=
  tendsto_atTop_iInf (killed_antitone θ ht x z)

/-- Midpoint gluing at every endpoint, not just a.e. pairs. -/
theorem limit_half (θ : ℝ) {t : ℝ} (ht : 0 < t) (x z : Plane) :
    limit θ t x z = ∫⁻ y in wedge θ, limit θ (t/2) x y * limit θ (t/2) y z := by
  let F := fun n (y : Plane) ↦ killed θ n (t/2) x y * killed θ n (t/2) y z
  let G := fun y : Plane ↦ free (t/2) x y * free (t/2) y z
  have hh : 0 < t/2 := by linarith
  have hg : (∫⁻ y in wedge θ, G y) ≠ ∞ := by
    have hb := setLIntegral_le_lintegral (μ := (volume : Measure Plane)) (wedge θ) G
    exact ((hb.trans_eq (free_half ht x z)).trans_lt ENNReal.ofReal_lt_top).ne
  have hmeas (n) : Measurable (F n) :=
    ((measurable_killed θ n (t/2)).comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_killed θ n (t/2)).comp (measurable_id.prodMk measurable_const))
  have hb (n) : F n ≤ᵐ[volume.restrict (wedge θ)] G := Eventually.of_forall (fun y ↦
    mul_le_mul (killed_le_free θ n hh x y) (killed_le_free θ n hh y z) bot_le bot_le)
  have hp : ∀ y, Tendsto (fun n ↦ F n y) atTop
      (𝓝 (limit θ (t/2) x y * limit θ (t/2) y z)) := fun y ↦
    ENNReal.Tendsto.mul (killed_tendsto θ hh x y) (Or.inr (limit_ne_top θ hh y z))
      (killed_tendsto θ hh y z) (Or.inr (limit_ne_top θ hh x y))
  have hd := tendsto_lintegral_of_dominated_convergence G hmeas hb hg (Eventually.of_forall hp)
  have hsucc : Tendsto (fun n : ℕ ↦ ∫⁻ y in wedge θ, F n y) atTop (𝓝 (limit θ t x z)) := by
    simpa only [Function.comp_def,killed_succ,F] using
      (killed_tendsto θ ht x z).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hsucc hd

end HearingTetrahedra.CrossMoment.OUKilledDyadic
