import HearingTetrahedra.CrossMoment.OUKilledDyadic
import Mathlib.MeasureTheory.Measure.WithDensity
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace HearingTetrahedra.CrossMoment.OUKilledTrace
open OUGaussianKernel OUKilledDyadic

def w (x : Plane) := ENNReal.ofReal (weight x)

private lemma w_pos (x : Plane) : 0 < w x := ENNReal.ofReal_pos.mpr (Real.exp_pos _)

private lemma free_balance {t : ℝ} (ht : 0 < t) (x z : Plane) :
    w x * free t x z = w z * free t z x := by
  have h := detailed_balance (Real.exp_pos (-t)) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)) x z
  simpa only [free,w,ENNReal.ofReal_mul (show 0 ≤ weight x from (Real.exp_pos _).le),
    ENNReal.ofReal_mul (show 0 ≤ weight z from (Real.exp_pos _).le)] using congrArg ENNReal.ofReal h

theorem grid_balance (θ : ℝ) (n : ℕ) (t : ℝ) (ht : 0 < t) (x z : Plane) :
    w x * grid θ n t x z = w z * grid θ n t z x := by
  induction n generalizing t x z with
  | zero => exact free_balance ht x z
  | succ n ih =>
    have hh : 0 < t/2 := by linarith
    change w x*(∫⁻ y in wedge θ, grid θ n (t/2) x y * grid θ n (t/2) y z) =
      w z*(∫⁻ y in wedge θ, grid θ n (t/2) z y * grid θ n (t/2) y x)
    rw [← lintegral_const_mul' (w x) _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' (w z) _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro y
    calc
      _ = (w x*grid θ n (t/2) x y)*grid θ n (t/2) y z := by ac_rfl
      _ = (w y*grid θ n (t/2) y z)*grid θ n (t/2) y x := by rw [ih _ hh x y]; ac_rfl
      _ = _ := by rw [ih _ hh y z]; ac_rfl

theorem killed_balance (θ : ℝ) (n : ℕ) (t : ℝ) (ht : 0 < t) (x z : Plane) :
    w x*killed θ n t x z = w z*killed θ n t z x := by
  by_cases hx : x ∈ wedge θ
  · by_cases hz : z ∈ wedge θ
    · simpa only [killed_of_mem hx hz,killed_of_mem hz hx] using grid_balance θ n t ht x z
    · simp [killed_left_out hz,killed_right_out hz]
  · simp [killed_left_out hx,killed_right_out hx]

theorem limit_balance (θ : ℝ) {t : ℝ} (ht : 0 < t) (x z : Plane) :
    w x*limit θ t x z = w z*limit θ t z x := by
  have h1 := ENNReal.Tendsto.const_mul (a := w x) (killed_tendsto θ ht x z)
    (Or.inr ENNReal.ofReal_ne_top)
  have h2 := ENNReal.Tendsto.const_mul (a := w z) (killed_tendsto θ ht z x)
    (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_nhds_unique
    (h1.congr' (Eventually.of_forall (fun n ↦ killed_balance θ n t ht x z))) h2

def relativeLimit (θ t : ℝ) (x y : Plane) := limit θ t x y / w y

private lemma energy_integrand (θ : ℝ) {t : ℝ} (ht : 0 < t) (x y : Plane) :
    w x*w y*(relativeLimit θ t x y)^2 = limit θ t x y * limit θ t y x := by
  have hcan : w y * (w y)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (w_pos y).ne' ENNReal.ofReal_ne_top
  unfold relativeLimit
  calc
    _ = (w x*limit θ t x y)*(limit θ t x y*(w y)⁻¹)*(w y*(w y)⁻¹) := by
      rw [div_eq_mul_inv,pow_two]; ac_rfl
    _ = (w y*(w y)⁻¹)*(limit θ t x y * limit θ t y x) := by
      rw [hcan,mul_one,limit_balance θ ht x y,one_mul]
      calc
        _ = limit θ t x y * limit θ t y x * (w y * (w y)⁻¹) := by ac_rfl
        _ = _ := by rw [hcan,mul_one]
    _ = _ := by rw [hcan,one_mul]

/-- Invariant measure on the wedge (unnormalized, no 1/(2π)). -/
def wedgeWeight (θ : ℝ) : Measure Plane := (volume.restrict (wedge θ)).withDensity w

theorem diagonal_eq_weighted_square (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫⁻ x : Plane, limit θ t x x) =
      ∫⁻ p : Plane × Plane, (relativeLimit θ (t/2) p.1 p.2)^2
        ∂(wedgeWeight θ).prod (wedgeWeight θ) := by
  have hw : Measurable w := by unfold w weight OUGaussianKernel.sq; fun_prop
  let m : Measure Plane := volume.restrict (wedge θ)
  let R : Plane × Plane → ℝ≥0∞ := fun p ↦ (relativeLimit θ (t/2) p.1 p.2)^2
  let W : Plane × Plane → ℝ≥0∞ := fun p ↦ w p.1*w p.2
  have hW : Measurable W := (hw.comp measurable_fst).mul (hw.comp measurable_snd)
  have hR : Measurable R :=
    ((measurable_limit θ (t/2)).div (hw.comp measurable_snd)).pow_const 2
  have hd : (∫⁻ x : Plane, limit θ t x x) = ∫⁻ x, limit θ t x x ∂m := by
    change _ = ∫⁻ x in wedge θ, limit θ t x x
    rw [← lintegral_indicator (wedge_measurable θ)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ wedge θ
    · rw [indicator_of_mem hx]
    · simp [indicator_of_notMem hx,limit,killed_left_out hx]
  calc
    _ = ∫⁻ x, limit θ t x x ∂m := hd
    _ = ∫⁻ x, ∫⁻ y, W (x,y)*R (x,y) ∂m ∂m := by
      apply lintegral_congr
      intro x
      rw [limit_half θ ht]
      apply lintegral_congr
      intro y
      exact (energy_integrand θ (show 0 < t/2 by linarith) x y).symm
    _ = ∫⁻ p, (W*R) p ∂m.prod m := (lintegral_prod _ (hW.mul hR).aemeasurable).symm
    _ = _ := by
      change _ = ∫⁻ p, R p ∂(m.withDensity w).prod (m.withDensity w)
      rw [prod_withDensity hw hw,lintegral_withDensity_eq_lintegral_mul _ hW hR]

private lemma diagonal_rescale {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (x : Plane) :
    density a x x = ((1-a)^2)⁻¹ * normal ((1-a^2)/(1-a)^2) x := by
  have hv := (variance_pos ha ha1).ne'
  have hd := (sub_pos.mpr ha1).ne'
  have hq : OUGaussianKernel.sq (fun i ↦ x i-a*x i) = (1-a)^2*OUGaussianKernel.sq x := by
    unfold OUGaussianKernel.sq; simp only [Fin.sum_univ_two]; ring
  have he : -((1-a)^2*OUGaussianKernel.sq x)/(2*(1-a^2)) = -OUGaussianKernel.sq x/(2*((1-a^2)/(1-a)^2)) := by
    field_simp [hv,hd]
  unfold density normal
  rw [hq,he]
  field_simp [hv,hd,Real.pi_pos.ne']

theorem integral_diagonal {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (∫ x : Plane, density a x x) = ((1-a)^2)⁻¹ := by
  have hv : 0 < (1-a^2)/(1-a)^2 :=
    div_pos (variance_pos ha ha1) (sq_pos_of_pos (sub_pos.mpr ha1))
  simp_rw [diagonal_rescale ha ha1]
  rw [integral_const_mul,OUFreeIntegration.integral_normal hv,mul_one]

theorem free_trace {t : ℝ} (ht : 0 < t) :
    (∫⁻ x : Plane, free t x x) = ENNReal.ofReal (((1-Real.exp (-t))^2)⁻¹) := by
  let a := Real.exp (-t)
  have h1 : a < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have h0 : 0 < a := Real.exp_pos _
  have he := integral_diagonal h0 h1
  have hp : 0 < ((1-a)^2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr h1))
  have hi : Integrable (fun x : Plane ↦ density a x x) :=
    Integrable.of_integral_ne_zero (he.trans_ne hp.ne')
  calc
    _ = ENNReal.ofReal (∫ x : Plane, density a x x) :=
      (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
        (fun x ↦ (density_pos h0 h1 x x).le))).symm
    _ = _ := congrArg ENNReal.ofReal he

theorem finite_diagonal (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫⁻ x : Plane, limit θ t x x) < ∞ := by
  have h := lintegral_mono (μ := (volume : Measure Plane)) (fun x : Plane ↦
    (show limit θ t x x ≤ killed θ 0 t x x from iInf_le _ 0).trans (killed_le_free θ 0 ht x x))
  exact (h.trans_eq (free_trace ht)).trans_lt ENNReal.ofReal_lt_top

end HearingTetrahedra.CrossMoment.OUKilledTrace
