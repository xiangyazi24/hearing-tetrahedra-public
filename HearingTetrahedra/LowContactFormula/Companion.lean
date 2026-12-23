import HearingTetrahedra.LowContactFormula.DriftTilt
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The positive companion of a lattice sum

The series of one configuration at a negative argument is the Gaussian mean of
the records at real transverse displacements of the drift.  All terms of this
mean are positive.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r : ℕ}

/-- The vector with given transverse coordinates. -/
def lift (e : Fin r → V) (g : EuclideanSpace ℝ (Fin r)) : V := ∑ c, g c • e c

theorem inner_lift (e : Fin r → V) (v : V) (g : EuclideanSpace ℝ (Fin r)) :
    ⟪v, lift e g⟫ = ⟪transverse e v, g⟫ := by
  rw [lift, inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [real_inner_smul_right, real_inner_comm (e c) v]
  simp [transverse]

theorem transverse_lift {e : Fin r → V} (he : Orthonormal ℝ e) (g : EuclideanSpace ℝ (Fin r)) :
    transverse e (lift e g) = g := by
  ext c
  simp only [transverse, lift]
  exact he.inner_right_fintype _ c

theorem norm_lift {e : Fin r → V} (he : Orthonormal ℝ e) (g : EuclideanSpace ℝ (Fin r)) :
    ‖lift e g‖ = ‖g‖ := by
  have h : ‖lift e g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_lift, transverse_lift he, real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem norm_transverse_le {e : Fin r → V} (he : Orthonormal ℝ e) (v : V) :
    ‖transverse e v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_transverse]
  have h := he.sum_inner_products_le (x := v) (s := Finset.univ)
  simpa [Real.norm_eq_abs, sq_abs] using h

theorem lift_smul (e : Fin r → V) (x : ℝ) (g : EuclideanSpace ℝ (Fin r)) :
    lift e (x • g) = x • lift e g := by
  simp only [lift, Finset.smul_sum, smul_smul, PiLp.smul_apply, smul_eq_mul]

theorem continuous_lift (e : Fin r → V) : Continuous (lift e) := by
  unfold lift
  fun_prop

/-- A Gaussian integral with a linear term. -/
theorem integral_gaussian_linear {β : ℝ} (hβ : 0 < β) (u : EuclideanSpace ℝ (Fin r)) :
    Integrable (fun g : EuclideanSpace ℝ (Fin r) => Real.exp (-(β * ‖g‖ ^ 2) + 2 * ⟪u, g⟫)) ∧
      ∫ g : EuclideanSpace ℝ (Fin r), Real.exp (-(β * ‖g‖ ^ 2) + 2 * ⟪u, g⟫) =
        (Real.pi / β) ^ (r / 2 : ℝ) * Real.exp (‖u‖ ^ 2 / β) := by
  have hβ' : 0 < (β : ℂ).re := by simpa using hβ
  have h1 (g : EuclideanSpace ℝ (Fin r)) : Complex.exp (-(β : ℂ) * ‖g‖ ^ 2 + 2 * ⟪u, g⟫) =
      ((Real.exp (-(β * ‖g‖ ^ 2) + 2 * ⟪u, g⟫) : ℝ) : ℂ) := by
    push_cast
    congr 1
    ring
  have h2 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hβ' 2 u
  have h3 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hβ' 2 u
  simp only [h1] at h2 h3
  refine ⟨by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using h2.re, ?_⟩
  rw [integral_complex_ofReal] at h3
  have h4 : ((Real.pi : ℂ) / (β : ℂ)) ^ ((finrank ℝ (EuclideanSpace ℝ (Fin r)) : ℂ) / 2) *
      Complex.exp (2 ^ 2 * (‖u‖ : ℂ) ^ 2 / (4 * (β : ℂ))) =
        (((Real.pi / β) ^ (r / 2 : ℝ) * Real.exp (‖u‖ ^ 2 / β) : ℝ) : ℂ) := by
    rw [finrank_euclideanSpace_fin, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 2
    have : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    field_simp
    ring
  rw [h4] at h3
  exact_mod_cast h3

variable [FiniteDimensional ℝ V] {I : Type*} [Fintype I]

/-- The records at a transverse displacement of the drift, with the phase of the short gaps. -/
def companionTerm (K : ℕ) (a : I → V) (S : I → ℕ) (θ q : V) (ξ : V) : ℝ :=
  Real.exp (-(2 * ⟪q, ξ⟫)) * recordMean K a S (θ + ξ)

theorem companionTerm_nonneg (K : ℕ) (a : I → V) (S : I → ℕ) (θ q ξ : V) :
    0 ≤ companionTerm K a S θ q ξ := mul_nonneg (Real.exp_pos _).le (recordMean_nonneg K a S _)

/-- **Gaussian means of the records at displaced drifts.** -/
theorem integral_companionTerm {e : Fin r → V} (he : Orthonormal ℝ e) {K P : ℕ} (hP : 0 < P)
    (a : I → V) {S : I → ℕ} (hS : ∀ i, K ≤ S i ∧ S i < P) (θ q : V) {σ x : ℝ} (hσ : 0 < σ)
    (hx : x ^ 2 / σ * (6 * (P + ‖q‖ ^ 2)) ≤ 1) :
    Integrable (fun g : EuclideanSpace ℝ (Fin r) => Real.exp (-(σ * ‖g‖ ^ 2)) *
      companionTerm K a S θ q (x • lift e g)) ∧
    ∫ g : EuclideanSpace ℝ (Fin r), Real.exp (-(σ * ‖g‖ ^ 2)) *
      companionTerm K a S θ q (x • lift e g) = (Real.pi / (σ + P * x ^ 2)) ^ (r / 2 : ℝ) *
        ∫ ω, recordWeight K a S θ ω * Real.exp (x ^ 2 / (σ + P * x ^ 2) * transverseSq e P q ω)
          ∂bridgeProb V := by
  have hP0 : (0 : ℝ) ≤ P := P.cast_nonneg
  set β := σ + P * x ^ 2 with hβdef
  have hσβ : σ ≤ β := le_add_of_nonneg_right (by positivity)
  have hβ : 0 < β := hσ.trans_le hσβ
  borelize V
  let w := recordWeight K a S θ
  let v : BridgeSpace V → V := fun ω => q - halfTotal P ω
  let f : EuclideanSpace ℝ (Fin r) × BridgeSpace V → ℝ := fun z =>
    Real.exp (-(β * ‖z.1‖ ^ 2) + 2 * ⟪transverse e (-x • v z.2), z.1⟫) * w z.2
  have hterm (g : EuclideanSpace ℝ (Fin r)) : Real.exp (-(σ * ‖g‖ ^ 2)) *
      companionTerm K a S θ q (x • lift e g) = ∫ ω, f (g, ω) ∂bridgeProb V := by
    rw [companionTerm, recordMean_add hP a hS, ← mul_assoc, ← Real.exp_add, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [f, w]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    rw [norm_smul, norm_lift he, mul_pow, Real.norm_eq_abs, sq_abs, ← inner_lift]
    simp only [v, real_inner_smul_right, real_inner_smul_left, inner_sub_left, β]
    ring
  have hfm : Measurable f := by
    have h1 : Measurable w := measurable_recordWeight K a S θ
    have h2 := measurable_halfTotal (V := V) P
    have h3 := (continuous_lift e).measurable
    have h4 : f = fun z => Real.exp (-(β * ‖z.1‖ ^ 2) + 2 * ⟪-x • v z.2, lift e z.1⟫) * w z.2 := by
      funext z
      simp only [f, inner_lift]
    rw [h4]
    simp only [v]
    fun_prop
  have hin (ω : BridgeSpace V) := integral_gaussian_linear hβ (transverse e (-x • v ω))
  have hnorm (ω : BridgeSpace V) : ‖transverse e (-x • v ω)‖ ^ 2 / β =
      x ^ 2 / β * transverseSq e P q ω := by
    rw [transverse_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, transverseSq]
    ring
  have hsec (ω : BridgeSpace V) : ∫ g, f (g, ω) = (Real.pi / β) ^ (r / 2 : ℝ) *
      (w ω * Real.exp (x ^ 2 / β * transverseSq e P q ω)) := by
    simp only [f]
    rw [integral_mul_const, (hin ω).2, hnorm]
    ring
  obtain ⟨C, -, hC⟩ := exists_transverse_moment a θ (norm_transverse_le he)
  have hη : x ^ 2 / β * (6 * (P + ‖q‖ ^ 2)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hx
    exact div_le_div_of_nonneg_left (sq_nonneg x) hσ hσβ
  have hI := (hC K P S q (x ^ 2 / β) hP (by positivity) hη).1
  have hw0 (ω) : 0 ≤ w ω := recordWeight_nonneg K a S θ ω
  have hf0 (z) : 0 ≤ f z := mul_nonneg (Real.exp_pos _).le (hw0 z.2)
  have hint : Integrable f (volume.prod (bridgeProb V)) := by
    rw [integrable_prod_iff' hfm.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun ω => (hin ω).1.mul_const (w ω), ?_⟩
    simp only [Real.norm_of_nonneg (hf0 _), hsec]
    exact hI.const_mul _
  simp only [hterm]
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  simp only [hsec]
  rw [integral_const_mul]

/-- **The series at a negative argument is a positive Gaussian mean.** -/
theorem configSeries_neg {e : Fin r → V} (he : Orthonormal ℝ e) {K P : ℕ} (hP : 0 < P)
    (a : I → V) {S : I → ℕ} (hS : ∀ i, K ≤ S i ∧ S i < P) (θ q : V) {x : ℝ}
    (hx : x ^ 2 * (6 * (P + ‖q‖ ^ 2)) ≤ 1) :
    (configSeries e K P a S θ q ((-(x ^ 2) : ℝ) : ℂ)).re =
      (Real.pi ^ (r / 2 : ℝ))⁻¹ * ∫ g : EuclideanSpace ℝ (Fin r), Real.exp (-‖g‖ ^ 2) *
        companionTerm K a S θ q (x • lift e g) := by
  have h := (integral_companionTerm he hP a hS θ q one_pos (x := x) (by rwa [div_one])).2
  simp only [one_mul] at h
  rw [h]
  have hP0 : (0 : ℝ) ≤ P := P.cast_nonneg
  have hβ : 0 < 1 + P * x ^ 2 := by positivity
  have hπ := Real.pi_pos
  have h2 : (1 : ℂ) - (P : ℝ) * ((-(x ^ 2) : ℝ) : ℂ) = ((1 + P * x ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have h3 : configSeries e K P a S θ q ((-(x ^ 2) : ℝ) : ℂ) =
      (((1 + P * x ^ 2) ^ (-(r / 2 : ℝ)) * ∫ ω, recordWeight K a S θ ω *
        Real.exp (x ^ 2 / (1 + P * x ^ 2) * transverseSq e P q ω) ∂bridgeProb V : ℝ) : ℂ) := by
    rw [configSeries, meanSeries, h2, Complex.ofReal_mul, ← Complex.ofReal_cpow hβ.le,
      ← integral_complex_ofReal]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [mul_comm]
    push_cast
    congr 2
    ring
  rw [h3, Complex.ofReal_re, ← mul_assoc]
  congr 1
  rw [Real.div_rpow hπ.le hβ.le, Real.rpow_neg hβ.le]
  have : Real.pi ^ (r / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hπ _).ne'
  field_simp

end HearingTetrahedra.LowContactFormula
