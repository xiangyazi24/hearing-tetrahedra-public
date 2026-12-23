import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Principal values of functions with a simple pole

The principal value at a simple pole is written with the odd part of the numerator. It is small
if the numerator is small and has a Lipschitz constant of moderate size. It is also the limit of
the integrals in which `1 / h` is replaced by `h / (h ^ 2 + ε ^ 2)`, so it does not depend on
the coordinates in which the reflection at the pole is defined.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace HearingTetrahedra.Wave.PoleMoment

/-- The principal value of `e v / v`, written with the odd part of `e`. -/
def poleValue (e : ℝ → ℂ) : ℂ := ∫ v : ℝ, (e v - e (-v)) / (2 * (v : ℂ))

/-- **A small numerator gives a small principal value.** The numerator is bounded by `ε`, has the
Lipschitz constant `Λ` and vanishes for `ℓ < |v|`. -/
theorem norm_poleValue_le {e : ℝ → ℂ} {ε Λ ℓ r : ℝ} (hε : 0 ≤ ε) (hΛ : 0 ≤ Λ) (hr : 0 < r)
    (hrℓ : r ≤ ℓ) (hs : ∀ v, ℓ < |v| → e v = 0) (hb : ∀ v, ‖e v‖ ≤ ε)
    (hL : ∀ v v', ‖e v - e v'‖ ≤ Λ * |v - v'|) :
    ‖poleValue e‖ ≤ 2 * Λ * r + 2 * ε * ℓ / r := by
  have hℓ : 0 < ℓ := hr.trans_le hrℓ
  let g : ℝ → ℝ := fun v => (Icc (-r) r).indicator (fun _ => Λ) v +
    (Icc (-ℓ) ℓ).indicator (fun _ => ε / r) v
  have h1 : Integrable ((Icc (-r) r).indicator fun _ : ℝ => Λ) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 : Integrable ((Icc (-ℓ) ℓ).indicator fun _ : ℝ => ε / r) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have hg0 (v : ℝ) : 0 ≤ (Icc (-r) r).indicator (fun _ => Λ) v :=
    indicator_nonneg (fun _ _ => hΛ) v
  have hg1 (v : ℝ) : 0 ≤ (Icc (-ℓ) ℓ).indicator (fun _ => ε / r) v :=
    indicator_nonneg (fun _ _ => by positivity) v
  have hpt (v : ℝ) : ‖(e v - e (-v)) / (2 * (v : ℂ))‖ ≤ g v := by
    have h3 : ‖(2 * (v : ℂ))‖ = 2 * |v| := by simp
    rw [norm_div, h3]
    by_cases hv : |v| ≤ r
    · have h4 : ‖e v - e (-v)‖ ≤ Λ * (2 * |v|) := by
        refine (hL v (-v)).trans_eq ?_
        rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
      have h5 : (Icc (-r) r).indicator (fun _ => Λ) v = Λ :=
        indicator_of_mem (show v ∈ Icc (-r) r from abs_le.mp hv) _
      refine (div_le_of_le_mul₀ (by positivity) hΛ h4).trans ?_
      simp only [g, h5]
      linarith [hg1 v]
    · have hv' : r < |v| := not_le.mp hv
      by_cases hvℓ : |v| ≤ ℓ
      · have h5 : (Icc (-ℓ) ℓ).indicator (fun _ => ε / r) v = ε / r :=
          indicator_of_mem (show v ∈ Icc (-ℓ) ℓ from abs_le.mp hvℓ) _
        have h6 : ‖e v - e (-v)‖ ≤ 2 * ε := by
          linarith [norm_sub_le (e v) (e (-v)), hb v, hb (-v)]
        have h7 : ‖e v - e (-v)‖ / (2 * |v|) ≤ 2 * ε / (2 * r) := by gcongr
        have h8 : 2 * ε / (2 * r) = ε / r := by field_simp
        simp only [g, h5]
        linarith [hg0 v]
      · have h5 := hs v (not_le.mp hvℓ)
        have h6 := hs (-v) (by rw [abs_neg]; exact not_le.mp hvℓ)
        rw [h5, h6, sub_self, norm_zero, zero_div]
        exact add_nonneg (hg0 v) (hg1 v)
  refine (norm_integral_le_of_norm_le (h1.add h2) (ae_of_all _ hpt)).trans_eq ?_
  change ∫ v, ((Icc (-r) r).indicator (fun _ => Λ) v +
    (Icc (-ℓ) ℓ).indicator (fun _ => ε / r) v) = _
  rw [integral_add h1 h2, integral_indicator_const _ measurableSet_Icc,
    integral_indicator_const _ measurableSet_Icc, Measure.real, Measure.real, Real.volume_Icc,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul]
  ring

/-- The function `1 / t` without its pole. -/
def softInverse (ε t : ℝ) : ℝ := t / (t ^ 2 + ε ^ 2)

/-- The function without the pole is odd. -/
theorem softInverse_neg (ε t : ℝ) : softInverse ε (-t) = -softInverse ε t := by
  simp only [softInverse, neg_sq, neg_div]

/-- The function without the pole is continuous. -/
theorem continuous_softInverse {ε : ℝ} (hε : 0 < ε) : Continuous (softInverse ε) :=
  continuous_id.div (by fun_prop) fun t => (by positivity : 0 < t ^ 2 + ε ^ 2).ne'

/-- The function without the pole is bounded. -/
theorem abs_softInverse_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) : |softInverse ε t| ≤ 1 / ε := by
  have h1 : 0 < t ^ 2 + ε ^ 2 := by positivity
  rw [softInverse, abs_div, abs_of_pos h1, div_le_div_iff₀ h1 hε, one_mul]
  nlinarith [sq_nonneg (|t| - ε), sq_abs t, abs_nonneg t]

/-- The product with `t` is bounded by one. -/
theorem abs_softInverse_mul_le (ε t : ℝ) : |softInverse ε t| * |t| ≤ 1 := by
  rw [softInverse, abs_div, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 + ε ^ 2), div_mul_eq_mul_div]
  refine div_le_one_of_le₀ ?_ (by positivity)
  nlinarith [sq_abs t, sq_nonneg ε]

/-- The limit is `1 / t`. -/
theorem tendsto_softInverse {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun ε => softInverse ε t) (𝓝[>] 0) (𝓝 t⁻¹) := by
  have h1 : ContinuousAt (fun ε : ℝ => softInverse ε t) 0 := by
    unfold softInverse
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  have h2 : softInverse 0 t = t⁻¹ := by
    rw [softInverse]
    field_simp
    ring
  have h3 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [h2] at h3

/-- **The principal value as a limit.** The reflection `R` preserves the measure and changes the
sign of `h`. The function `S` vanishes outside a set `K` of finite measure. -/
theorem tendsto_principal {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : X → ℂ} {h : X → ℝ}
    {R : X → X} (hR : MeasurePreserving R μ μ) (hh : Measurable h) (hhR : ∀ x, h (R x) = -h x)
    (hS : Integrable S μ) {Λ : ℝ} (hL : ∀ x, ‖S x - S (R x)‖ ≤ Λ * |h x|) {K : Set X}
    (hK : MeasurableSet K) (hKμ : μ K ≠ ⊤) (hz : ∀ x ∉ K, S x = 0 ∧ S (R x) = 0) :
    Tendsto (fun ε : ℝ => ∫ x, S x * (softInverse ε (h x) : ℂ) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, (S x - S (R x)) / (2 * (h x : ℂ)) ∂μ)) := by
  let F : ℝ → X → ℂ := fun ε x => (S x - S (R x)) * (softInverse ε (h x) : ℂ) / 2
  have hSR : Integrable (fun x => S (R x)) μ := hR.integrable_comp_of_integrable hS
  have hm (ε : ℝ) (hε : 0 < ε) : Measurable fun x => (softInverse ε (h x) : ℂ) :=
    Complex.measurable_ofReal.comp ((continuous_softInverse hε).measurable.comp hh)
  have hbd (ε : ℝ) (hε : 0 < ε) (x : X) : ‖(softInverse ε (h x) : ℂ)‖ ≤ 1 / ε := by
    rw [Complex.norm_real]
    exact abs_softInverse_le hε _
  have heq (ε : ℝ) (hε : 0 < ε) : ∫ x, S x * (softInverse ε (h x) : ℂ) ∂μ = ∫ x, F ε x ∂μ := by
    have h1 : Integrable (fun x => S x * (softInverse ε (h x) : ℂ)) μ :=
      hS.mul_bdd (hm ε hε).aestronglyMeasurable (ae_of_all _ (hbd ε hε))
    have h2 : Integrable (fun x => S (R x) * (softInverse ε (h x) : ℂ)) μ :=
      hSR.mul_bdd (hm ε hε).aestronglyMeasurable (ae_of_all _ (hbd ε hε))
    have h3 : ∫ x, S (R x) * (softInverse ε (h x) : ℂ) ∂μ =
        -∫ x, S x * (softInverse ε (h x) : ℂ) ∂μ := by
      have h4 := integral_map (μ := μ) hR.measurable.aemeasurable
        (f := fun x => S x * (softInverse ε (h x) : ℂ)) (by
          rw [hR.map_eq]
          exact h1.aestronglyMeasurable)
      rw [hR.map_eq] at h4
      rw [h4, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hhR, softInverse_neg, Complex.ofReal_neg, mul_neg, neg_neg]
    simp only [F, sub_mul]
    rw [integral_div, integral_sub h1 h2, h3]
    ring
  have hlim : Tendsto (fun ε => ∫ x, F ε x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, (S x - S (R x)) / (2 * (h x : ℂ)) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => |Λ|) ?_ ?_
      ((integrable_indicator_iff hK).mpr (integrableOn_const hKμ)) (ae_of_all _ fun x => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have h1 := ((hS.sub hSR).aestronglyMeasurable.mul (hm ε hε).aestronglyMeasurable).mul_const
        (2⁻¹ : ℂ)
      exact h1
    · refine Eventually.of_forall fun ε => ae_of_all _ fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        simp only [F]
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
        have h1 : ‖S x - S (R x)‖ ≤ |Λ| * |h x| :=
          (hL x).trans (mul_le_mul_of_nonneg_right (le_abs_self Λ) (abs_nonneg _))
        have h2 := abs_softInverse_mul_le ε (h x)
        have h3 : ‖S x - S (R x)‖ * |softInverse ε (h x)| ≤ |Λ| := by
          calc _ ≤ |Λ| * |h x| * |softInverse ε (h x)| :=
                mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ = |Λ| * (|softInverse ε (h x)| * |h x|) := by ring
            _ ≤ |Λ| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
            _ = _ := mul_one _
        linarith [norm_nonneg (S x - S (R x)), abs_nonneg Λ]
      · rw [indicator_of_notMem hx]
        simp [F, (hz x hx).1, (hz x hx).2]
    · by_cases hx : h x = 0
      · have h1 : S x - S (R x) = 0 := by
          have h2 := hL x
          rw [hx, abs_zero, mul_zero] at h2
          exact norm_le_zero_iff.mp h2
        simp [F, h1]
      · have h1 := (Complex.continuous_ofReal.tendsto _).comp (tendsto_softInverse hx)
        have h2 := (h1.const_mul (S x - S (R x))).div_const 2
        have h3 : (S x - S (R x)) / (2 * (h x : ℂ)) =
            (S x - S (R x)) * ((h x)⁻¹ : ℝ) / 2 := by
          rw [Complex.ofReal_inv]
          field_simp
        rw [h3]
        exact h2
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (heq ε hε).symm

end HearingTetrahedra.Wave.PoleMoment
