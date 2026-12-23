import HearingTetrahedra.Wave.WedgeKernel.TraceBoundBessel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The heat-time majorant for the local wedge trace

After the axial Gaussian integral and Weber's radial integral, the time density
is controlled by `t ^ (-5 / 6)` times a polynomial and an exponential. The three
summands are integrable on the positive time ray.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
open HearingTetrahedra.Wave.WedgeFront

namespace HearingTetrahedra.Wave.WedgeKernel

/-- An integrable time majorant, with its order-independent constant factored out. -/
def traceTimeMajorant (A t : ℝ) : ℝ :=
  A * t ^ (-5 / 6 : ℝ) * (1 + t) ^ 2 * Real.exp (-t)

/-- The time majorant is integrable on the positive time ray. -/
theorem integrableOn_traceTimeMajorant (A : ℝ) :
    IntegrableOn (traceTimeMajorant A) (Ioi 0) := by
  have h (q : ℝ) (hq : -1 < q) :
      IntegrableOn (fun t : ℝ => t ^ q * Real.exp (-t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := q) (b := 1)
      hq one_pos one_pos
  have h0 := h (-5 / 6 : ℝ) (by norm_num)
  have h1 := h (1 / 6 : ℝ) (by norm_num)
  have h2 := h (7 / 6 : ℝ) (by norm_num)
  have hsum : IntegrableOn (fun t : ℝ => A *
      (t ^ (-5 / 6 : ℝ) * Real.exp (-t) +
        2 * (t ^ (1 / 6 : ℝ) * Real.exp (-t)) +
        t ^ (7 / 6 : ℝ) * Real.exp (-t))) (Ioi 0) :=
    ((h0.add (h1.const_mul 2)).add h2).const_mul A
  refine hsum.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  have e1 : t ^ (1 / 6 : ℝ) = t ^ (-5 / 6 : ℝ) * t := by
    rw [show (1 / 6 : ℝ) = -5 / 6 + 1 by norm_num, Real.rpow_add ht0, Real.rpow_one]
  have e2 : t ^ (7 / 6 : ℝ) = t ^ (-5 / 6 : ℝ) * t ^ 2 := by
    rw [show (7 / 6 : ℝ) = -5 / 6 + (2 : ℕ) by norm_num, Real.rpow_add ht0,
      Real.rpow_natCast]
  simp only [traceTimeMajorant, e1, e2]
  ring

/-- The time majorant is nonnegative when its constant is nonnegative. -/
theorem traceTimeMajorant_nonneg {A t : ℝ} (hA : 0 ≤ A) (ht : 0 < t) :
    0 ≤ traceTimeMajorant A t := by
  unfold traceTimeMajorant
  positivity

/-- The fractional Bessel estimate controls the heat-time density by the integrable
majorant. Here `A` majorizes both `1` and `r² / 2`. -/
theorem time_mul_modifiedBesselIAmp_le {μ r t A : ℝ} (hμ : 1 < μ) (hr : 0 < r)
    (ht : 0 < t) (hA : 1 ≤ A) (hrA : r ^ 2 / 2 ≤ A) :
    t ^ (1 / 2 : ℝ) * Real.exp (-t) * modifiedBesselIAmp μ (r ^ 2 / (2 * t)) ≤
      traceTimeMajorant (2 * A ^ (4 / 3 : ℝ)) t / μ ^ (4 / 3 : ℝ) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hs0 : 0 < r ^ 2 / (2 * t) := by positivity
  have hrAt : r ^ 2 / (2 * t) ≤ A / t := by
    calc
      _ = (r ^ 2 / 2) / t := by ring
      _ ≤ A / t := div_le_div_of_nonneg_right hrA ht.le
  have hAt : A * (1 + t) / t = A + A / t := by
    field_simp
    ring
  have hs : 1 + r ^ 2 / (2 * t) ≤ A * (1 + t) / t := by
    rw [hAt]
    linarith
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + r ^ 2 / (2 * t)) hs
    (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have hpoly : (1 + t) ^ (4 / 3 : ℝ) ≤ (1 + t) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hmid : t ^ (1 / 2 : ℝ) * Real.exp (-t) *
      (2 * (A * (1 + t) / t) ^ (4 / 3 : ℝ) / μ ^ (4 / 3 : ℝ)) =
      2 * A ^ (4 / 3 : ℝ) * t ^ (-5 / 6 : ℝ) * (1 + t) ^ (4 / 3 : ℝ) *
        Real.exp (-t) / μ ^ (4 / 3 : ℝ) := by
    rw [Real.div_rpow (mul_nonneg hA0.le (by positivity)) ht.le,
      Real.mul_rpow hA0.le (by positivity : 0 ≤ 1 + t)]
    have hp : t ^ (1 / 2 : ℝ) / t ^ (4 / 3 : ℝ) = t ^ (-5 / 6 : ℝ) := by
      rw [← Real.rpow_sub ht]
      norm_num
    calc
      _ = (2 * A ^ (4 / 3 : ℝ) * (1 + t) ^ (4 / 3 : ℝ) * Real.exp (-t) /
          μ ^ (4 / 3 : ℝ)) * (t ^ (1 / 2 : ℝ) / t ^ (4 / 3 : ℝ)) := by ring
      _ = _ := by rw [hp]; ring
  calc
    _ ≤ t ^ (1 / 2 : ℝ) * Real.exp (-t) *
        (2 * (1 + r ^ 2 / (2 * t)) ^ (4 / 3 : ℝ) / μ ^ (4 / 3 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (modifiedBesselIAmp_le_order hμ hs0) (by positivity)
    _ ≤ t ^ (1 / 2 : ℝ) * Real.exp (-t) *
        (2 * (A * (1 + t) / t) ^ (4 / 3 : ℝ) / μ ^ (4 / 3 : ℝ)) := by gcongr
    _ = _ := hmid
    _ ≤ traceTimeMajorant (2 * A ^ (4 / 3 : ℝ)) t / μ ^ (4 / 3 : ℝ) := by
      unfold traceTimeMajorant
      gcongr

/-- The exact Gaussian prefactor and exponential damping are bounded by the same time
majorant, after absorbing `√π / 4 ≤ 1 / 2`. -/
theorem heatTime_gaussian_le {μ r t A : ℝ} (hμ : 1 < μ) (hr : 0 < r)
    (ht : 0 < t) (hA : 1 ≤ A) (hrA : r ^ 2 / 2 ≤ A) :
    Real.exp (-t) * (t ^ 2 / 2 * (Real.sqrt (Real.pi / t) / (2 * t) *
      modifiedBesselIAmp μ (r ^ 2 / (2 * t)))) ≤
      traceTimeMajorant (A ^ (4 / 3 : ℝ)) t / μ ^ (4 / 3 : ℝ) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hsqrt : Real.sqrt (Real.pi / t) = Real.sqrt Real.pi * t ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow Real.pi, Real.sqrt_eq_rpow t,
      div_eq_mul_inv, ← Real.rpow_neg ht.le]
    norm_num
  have hpow : t ^ (2 : ℝ) * t ^ (-1 / 2 : ℝ) / t = t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add ht, ← Real.rpow_sub_one ht.ne']
    norm_num
  have hcoef : t ^ 2 / 2 * (Real.sqrt (Real.pi / t) / (2 * t) *
      modifiedBesselIAmp μ (r ^ 2 / (2 * t))) = Real.sqrt Real.pi / 4 *
        (t ^ (1 / 2 : ℝ) * modifiedBesselIAmp μ (r ^ 2 / (2 * t))) := by
    rw [hsqrt, ← Real.rpow_natCast t 2]
    calc
      _ = Real.sqrt Real.pi / 4 * ((t ^ (2 : ℝ) * t ^ (-1 / 2 : ℝ) / t) *
          modifiedBesselIAmp μ (r ^ 2 / (2 * t))) := by ring_nf
      _ = _ := by rw [hpow]
  have hpi : Real.sqrt Real.pi ≤ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    nlinarith [Real.pi_lt_four]
  rw [hcoef]
  calc
    _ = Real.sqrt Real.pi / 4 * (t ^ (1 / 2 : ℝ) * Real.exp (-t) *
        modifiedBesselIAmp μ (r ^ 2 / (2 * t))) := by ring
    _ ≤ 1 / 2 * (t ^ (1 / 2 : ℝ) * Real.exp (-t) *
        modifiedBesselIAmp μ (r ^ 2 / (2 * t))) := by
      apply mul_le_mul_of_nonneg_right _
        (mul_nonneg (by positivity)
          (modifiedBesselIAmp_nonneg (μ := μ) (z := r ^ 2 / (2 * t)) (by linarith) (by positivity)))
      linarith
    _ ≤ 1 / 2 * (traceTimeMajorant (2 * A ^ (4 / 3 : ℝ)) t / μ ^ (4 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (time_mul_modifiedBesselIAmp_le hμ hr ht hA hrA) (by norm_num)
    _ = traceTimeMajorant (A ^ (4 / 3 : ℝ)) t / μ ^ (4 / 3 : ℝ) := by
      unfold traceTimeMajorant
      ring

end HearingTetrahedra.Wave.WedgeKernel
