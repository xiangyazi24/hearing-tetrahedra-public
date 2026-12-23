import HearingTetrahedra.Wave.WedgeFrontKernel.AbelFront
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The Abel limit of the sum over the angular orders

A family of kernels along the rays, away from the optical rays, is summed over the angular
orders with signed cosine weights. The sum converges absolutely by hypothesis, so it equals its
Abel limit, and the limit is taken under the integral over the rays.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The Abel density is measurable in the ray. -/
theorem measurable_abelWeight (ν s s' a : ℝ) : Measurable (abelWeight ν s s' a) := by
  unfold abelWeight cosSum sinSum sumDenominator
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

/-- The majorant of the Abel densities. -/
def rayMajorant (ν c p : ℝ) : ℝ := if p ≤ 0 then 8 / c else 4 / c * Real.exp (-ν * p)

/-- The majorant is integrable. -/
theorem integrableOn_rayMajorant {ν : ℝ} (hν : 0 < ν) (c : ℝ) :
    IntegrableOn (rayMajorant ν c) (Ioi (-Real.pi)) := by
  rw [← Ioc_union_Ioi_eq_Ioi (neg_nonpos.mpr Real.pi_pos.le)]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_fun (f := fun _ => 8 / c) (integrableOn_const (by simp))
      (fun p hp => (if_pos hp.2).symm) measurableSet_Ioc
  · refine IntegrableOn.congr_fun (f := fun p => 4 / c * Real.exp (-ν * p))
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0).const_mul _)
      (fun p hp => (if_neg (not_le.mpr hp)).symm) measurableSet_Ioi

/-- The Abel densities are dominated away from the optical rays. -/
theorem abs_abelWeight_le {ν s s' a p c : ℝ} (ha : 0 < a) (ha1 : a < 1) (hc : 0 < c)
    (hcirc : p ≤ 0 → ∀ y ∈ ({s + p, s - p, s' + p, s' - p} : Set ℝ), c ≤ 1 - Real.cos (ν * y))
    (hhyp : ∀ y ∈ ({Real.pi + s, Real.pi - s, Real.pi + s', Real.pi - s'} : Set ℝ),
      c ≤ 1 - Real.cos (ν * y)) : |abelWeight ν s s' a p| ≤ rayMajorant ν c p := by
  by_cases hp : p ≤ 0
  · rw [abelWeight, if_pos hp, rayMajorant, if_pos hp]
    have h1 := abs_le.mp (abs_cosSum_le ha.le ha1.le hc (hcirc hp (s + p) (by simp)))
    have h2 := abs_le.mp (abs_cosSum_le ha.le ha1.le hc (hcirc hp (s - p) (by simp)))
    have h3 := abs_le.mp (abs_cosSum_le ha.le ha1.le hc (hcirc hp (s' + p) (by simp)))
    have h4 := abs_le.mp (abs_cosSum_le ha.le ha1.le hc (hcirc hp (s' - p) (by simp)))
    have h5 : 8 / c = 2 * (4 / c) := by ring
    rw [h5, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  · rw [abelWeight, if_neg hp, rayMajorant, if_neg hp]
    have hq : 0 ≤ a * Real.exp (-ν * p) := by positivity
    have h1 := abs_le.mp (abs_sinSum_le hq hc (hhyp (Real.pi + s) (by simp)))
    have h2 := abs_le.mp (abs_sinSum_le hq hc (hhyp (Real.pi - s) (by simp)))
    have h3 := abs_le.mp (abs_sinSum_le hq hc (hhyp (Real.pi + s') (by simp)))
    have h4 := abs_le.mp (abs_sinSum_le hq hc (hhyp (Real.pi - s') (by simp)))
    have h5 : 2 / c * (a * Real.exp (-ν * p)) ≤ 2 / c * Real.exp (-ν * p) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le ha1.le) (by positivity)
    have h6 : 4 / c * Real.exp (-ν * p) = 2 * (2 / c * Real.exp (-ν * p)) := by ring
    rw [h6, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- The Abel limit of the densities. The circular part cancels. -/
theorem tendsto_abelWeight {ν s s' p c : ℝ} (hc : 0 < c)
    (hcirc : p ≤ 0 → ∀ y ∈ ({s + p, s - p, s' + p, s' - p} : Set ℝ), c ≤ 1 - Real.cos (ν * y))
    (hhyp : ∀ y ∈ ({Real.pi + s, Real.pi - s, Real.pi + s', Real.pi - s'} : Set ℝ),
      c ≤ 1 - Real.cos (ν * y)) :
    Tendsto (fun a => abelWeight ν s s' a p) (𝓝[<] 1)
      (𝓝 (if p ≤ 0 then 0 else abelWeight ν s s' 1 p)) := by
  by_cases hp : p ≤ 0
  · simp only [abelWeight, if_pos hp]
    have h (y : ℝ) (hy : y ∈ ({s + p, s - p, s' + p, s' - p} : Set ℝ)) :
        Tendsto (fun a => cosSum a (ν * y)) (𝓝[<] 1) (𝓝 (-(1 / 2))) :=
      tendsto_cosSum (hc.trans_le (hcirc hp y hy))
    have h1 := (((h (s + p) (by simp)).add (h (s - p) (by simp))).sub
      ((h (s' + p) (by simp)).add (h (s' - p) (by simp)))).div_const 2
    simpa using h1
  · simp only [abelWeight, if_neg hp]
    have h (y : ℝ) (hy : y ∈ ({Real.pi + s, Real.pi - s, Real.pi + s', Real.pi - s'} : Set ℝ)) :
        Tendsto (fun a => sinSum (a * Real.exp (-ν * p)) (ν * y)) (𝓝[<] 1)
          (𝓝 (sinSum (1 * Real.exp (-ν * p)) (ν * y))) := by
      have h1 : ContinuousAt (fun q => sinSum q (ν * y)) (1 * Real.exp (-ν * p)) :=
        continuousAt_sinSum (by positivity) (hc.trans_le (hhyp y hy))
      have h2 : ContinuousAt (fun a : ℝ => a * Real.exp (-ν * p)) 1 := by fun_prop
      exact (ContinuousAt.comp (f := fun a : ℝ => a * Real.exp (-ν * p)) h1
        h2).tendsto.mono_left nhdsWithin_le_nhds
    exact ((((h _ (by simp)).add (h _ (by simp))).sub
      ((h _ (by simp)).add (h _ (by simp)))).div_const 2).neg

/-- The signed cosine weight of an angular order. -/
def orderWeight (ν s s' : ℝ) (j : ℕ) : ℝ :=
  Real.cos (((j : ℝ) + 1) * ν * s) - Real.cos (((j : ℝ) + 1) * ν * s')

/-- The signed cosine weights are bounded. -/
theorem abs_orderWeight_le (ν s s' : ℝ) (j : ℕ) : |orderWeight ν s s' j| ≤ 2 := by
  have h1 := Real.abs_cos_le_one (((j : ℝ) + 1) * ν * s)
  have h2 := Real.abs_cos_le_one (((j : ℝ) + 1) * ν * s')
  exact (abs_sub _ _).trans (by linarith)

variable {ν s s' M : ℝ} {G : ℝ → ℂ}

/-- The weighted sum with ratio `a` is an integral over the rays. -/
theorem tsum_abel_eq (hν : 1 ≤ ν) (hG : AEStronglyMeasurable G (volume.restrict (Ioi (-Real.pi))))
    (hM : ∀ p, ‖G p‖ ≤ M) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∑' j : ℕ, ((a ^ (j + 1) : ℝ) : ℂ) * ((orderWeight ν s s' j : ℂ) *
      ∫ p in Ioi (-Real.pi), (rayWeight (((j : ℝ) + 1) * ν) p : ℂ) * G p) =
        ∫ p in Ioi (-Real.pi), (abelWeight ν s s' a p : ℂ) * G p := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hμ (j : ℕ) : 1 ≤ ((j : ℝ) + 1) * ν :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) hν
  let F : ℕ → ℝ → ℂ := fun j p => ((a ^ (j + 1) * orderWeight ν s s' j *
    rayWeight (((j : ℝ) + 1) * ν) p : ℝ) : ℂ) * G p
  have hw (j : ℕ) : IntegrableOn (rayWeight (((j : ℝ) + 1) * ν)) (Ioi (-Real.pi)) :=
    integrableOn_rayWeight (by linarith [hμ j])
  have hF (j : ℕ) : Integrable (F j) (volume.restrict (Ioi (-Real.pi))) :=
    ((hw j).const_mul _).ofReal.mul_bdd (c := M) hG (ae_of_all _ hM)
  have hn (j : ℕ) : ∫ p in Ioi (-Real.pi), ‖F j p‖ ≤ a ^ (j + 1) * (2 * M * (Real.pi + 1)) := by
    have h1 : ∫ p in Ioi (-Real.pi), ‖F j p‖ ≤ ∫ p in Ioi (-Real.pi),
        a ^ (j + 1) * (2 * M) * ‖rayWeight (((j : ℝ) + 1) * ν) p‖ := by
      refine integral_mono (hF j).norm ((hw j).norm.const_mul _) fun p => ?_
      simp only [F]
      rw [norm_mul, Complex.norm_real, norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg ha.le]
      have h2 := abs_orderWeight_le ν s s' j
      calc _ ≤ a ^ (j + 1) * 2 * ‖rayWeight (((j : ℝ) + 1) * ν) p‖ * M := by
            gcongr
            · exact h2
            · exact hM p
        _ = _ := by ring
    refine h1.trans ?_
    rw [integral_const_mul]
    calc _ ≤ a ^ (j + 1) * (2 * M) * (Real.pi + 1) :=
          mul_le_mul_of_nonneg_left (integral_abs_rayWeight_le (hμ j)) (by positivity)
      _ = _ := by ring
  have hs : Summable fun j => ∫ p in Ioi (-Real.pi), ‖F j p‖ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun p => norm_nonneg _) hn ?_
    refine Summable.mul_right _ ?_
    simpa only [pow_succ] using (summable_geometric_of_lt_one ha.le ha1).mul_right a
  have h := (hasSum_integral_of_summable_integral_norm hF hs).tsum_eq
  have h3 (p : ℝ) : ∑' j, F j p = (abelWeight ν s s' a p : ℂ) * G p :=
    ((Complex.hasSum_ofReal.mpr
      (hasSum_abelWeight (by linarith) ha ha1 s s' p)).mul_right (G p)).tsum_eq
  simp only [h3] at h
  rw [← h]
  refine tsum_congr fun j => ?_
  rw [← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [F]
  push_cast
  ring

/-- The sum over the angular orders leaves only the hyperbolic rays. -/
theorem abel_front (hν : 1 ≤ ν) (hG : AEStronglyMeasurable G (volume.restrict (Ioi (-Real.pi))))
    (hM : ∀ p, ‖G p‖ ≤ M) {c : ℝ} (hc : 0 < c)
    (hcirc : ∀ p ∈ Ioc (-Real.pi) 0, G p ≠ 0 →
      ∀ y ∈ ({s + p, s - p, s' + p, s' - p} : Set ℝ), c ≤ 1 - Real.cos (ν * y))
    (hhyp : ∀ y ∈ ({Real.pi + s, Real.pi - s, Real.pi + s', Real.pi - s'} : Set ℝ),
      c ≤ 1 - Real.cos (ν * y))
    (hsum : Summable fun j : ℕ => (orderWeight ν s s' j : ℂ) *
      ∫ p in Ioi (-Real.pi), (rayWeight (((j : ℝ) + 1) * ν) p : ℂ) * G p) :
    ∑' j : ℕ, (orderWeight ν s s' j : ℂ) *
      ∫ p in Ioi (-Real.pi), (rayWeight (((j : ℝ) + 1) * ν) p : ℂ) * G p =
        ∫ p in Ioi (0 : ℝ), (abelWeight ν s s' 1 p : ℂ) * G p := by
  let L : ℝ → ℂ := fun p => ((if p ≤ 0 then 0 else abelWeight ν s s' 1 p : ℝ) : ℂ) * G p
  have hev : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a ∧ a < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)).and self_mem_nhdsWithin
  have h1 : Tendsto (fun a : ℝ => ∑' j : ℕ, ((a ^ (j + 1) : ℝ) : ℂ) * ((orderWeight ν s s' j : ℂ) *
      ∫ p in Ioi (-Real.pi), (rayWeight (((j : ℝ) + 1) * ν) p : ℂ) * G p)) (𝓝[<] 1)
      (𝓝 (∑' j : ℕ, (orderWeight ν s s' j : ℂ) *
        ∫ p in Ioi (-Real.pi), (rayWeight (((j : ℝ) + 1) * ν) p : ℂ) * G p)) := by
    refine tendsto_tsum_of_dominated_convergence hsum.norm (fun j => ?_) ?_
    · have h2 : Tendsto (fun a : ℝ => ((a ^ (j + 1) : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 1) := by
        have h3 : Continuous fun a : ℝ => ((a ^ (j + 1) : ℝ) : ℂ) := by fun_prop
        have h4 := (h3.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
        simpa using h4
      simpa using h2.mul_const ((orderWeight ν s s' j : ℂ) *
        ∫ p in Ioi (-Real.pi), (rayWeight (((j : ℝ) + 1) * ν) p : ℂ) * G p)
    · filter_upwards [hev] with a ha j
      rw [norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg ha.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha.1.le ha.2.le)
  have h5 : Tendsto (fun a : ℝ => ∫ p in Ioi (-Real.pi), (abelWeight ν s s' a p : ℂ) * G p)
      (𝓝[<] 1) (𝓝 (∫ p in Ioi (-Real.pi), L p)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => rayMajorant ν c p * M) ?_ ?_
      ((integrableOn_rayMajorant (by linarith) c).mul_const M) ?_
    · exact Eventually.of_forall fun a =>
        (Complex.measurable_ofReal.comp (measurable_abelWeight ν s s' a)).aestronglyMeasurable.mul
          hG
    · filter_upwards [hev] with a ha
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
      by_cases h0 : G p = 0
      · have h6 : 0 ≤ rayMajorant ν c p := by
          unfold rayMajorant
          split_ifs <;> positivity
        rw [h0, mul_zero, norm_zero]
        exact mul_nonneg h6 ((norm_nonneg _).trans (hM 0))
      · rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (abs_abelWeight_le ha.1 ha.2 hc
          (fun hp0 => hcirc p ⟨hp, hp0⟩ h0) hhyp) (hM p) (norm_nonneg _)
          ((abs_nonneg _).trans (abs_abelWeight_le ha.1 ha.2 hc
            (fun hp0 => hcirc p ⟨hp, hp0⟩ h0) hhyp))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
      by_cases h0 : G p = 0
      · simp only [L, h0, mul_zero]
        exact tendsto_const_nhds
      · exact ((Complex.continuous_ofReal.tendsto _).comp (tendsto_abelWeight hc
          (fun hp0 => hcirc p ⟨hp, hp0⟩ h0) hhyp)).mul_const (G p)
  have h6 := tendsto_nhds_unique (h1.congr' (by
    filter_upwards [hev] with a ha using tsum_abel_eq hν hG hM ha.1 ha.2)) h5
  have h7 : ∫ p in Ioi (-Real.pi), L p = ∫ p in Ioi (0 : ℝ), L p := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi (neg_nonpos.mpr Real.pi_pos.le)) fun p hp => ?_
    have hp0 : p ≤ 0 := not_lt.mp hp.2
    simp only [L, if_pos hp0, Complex.ofReal_zero, zero_mul]
  rw [h6, h7]
  refine setIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
  have hp0 : ¬p ≤ 0 := not_le.mpr hp
  simp only [L, if_neg hp0]

end HearingTetrahedra.Wave.WedgeFrontKernel
