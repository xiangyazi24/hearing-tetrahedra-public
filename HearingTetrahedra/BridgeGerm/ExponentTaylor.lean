import HearingTetrahedra.BridgeGerm.BlockTail
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Small exponents that are polynomials in two groups of variables

An exponent is a sum of products of a small scalar, a monomial of a random vector and a monomial of a
deterministic vector, all of degree at most two.  Its exponential is replaced by the Taylor polynomial,
with an error controlled by an exponential moment of the random vector.
-/

noncomputable section

open Filter MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

variable {D : ℕ}

/-- Indices of the constant, of the sum of squares and of the coordinates. -/
abbrev MonIndex (D : ℕ) := Option (Option (Fin D))

/-- The constant, the sum of squares and the coordinates of a vector. -/
def mon (v : Fin D → ℝ) : MonIndex D → ℝ
  | none => 1
  | some none => ∑ c, v c ^ 2
  | some (some c) => v c

/-- One plus the sum of squares. -/
def growth (v : Fin D → ℝ) : ℝ := 1 + ∑ c, v c ^ 2

/-- The growth function is at least one. -/
theorem one_le_growth (v : Fin D → ℝ) : 1 ≤ growth v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Monomials are bounded by the growth function. -/
theorem abs_mon_le (v : Fin D → ℝ) (A : MonIndex D) : |mon v A| ≤ growth v := by
  match A with
  | none => simpa [mon] using one_le_growth v
  | some none =>
    rw [mon, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), growth]
    linarith
  | some (some c) =>
    have h : v c ^ 2 ≤ ∑ c, v c ^ 2 :=
      Finset.single_le_sum (f := fun c => v c ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    rw [mon, growth]
    nlinarith [sq_abs (v c), abs_nonneg (v c), sq_nonneg (|v c| - 1)]

/-- Monomials are measurable. -/
theorem measurable_mon (A : MonIndex D) : Measurable fun v : Fin D → ℝ => mon v A := by
  match A with
  | none => exact measurable_const
  | some none => exact Finset.measurable_fun_sum _ fun c _ => (measurable_pi_apply c).pow_const 2
  | some (some c) => exact measurable_pi_apply c

/-- The exponent with given scalar coefficients. -/
def smallExponent (X : MonIndex D × MonIndex D → ℝ) (ξ v : Fin D → ℝ) : ℝ :=
  ∑ P, X P * mon ξ P.1 * mon v P.2

/-- The exponent is bounded by the product of the growth functions. -/
theorem abs_smallExponent_le {X : MonIndex D × MonIndex D → ℝ} {η : ℝ} (hX : ∀ P, |X P| ≤ η)
    (ξ v : Fin D → ℝ) : |smallExponent X ξ v| ≤
      Fintype.card (MonIndex D × MonIndex D) * η * growth v * growth ξ := by
  have h0 := one_le_growth ξ
  have h1 := one_le_growth v
  calc |smallExponent X ξ v| ≤ ∑ _P : MonIndex D × MonIndex D, η * growth ξ * growth v := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ => ?_)
        have h2 : 0 ≤ η := (abs_nonneg _).trans (hX P)
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hX P) (abs_mon_le ξ _) (abs_nonneg _) h2)
          (abs_mon_le v _) (abs_nonneg _) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Powers of a sum. -/
theorem sum_pow_eq_sum_prod {κ : Type*} [Fintype κ] (F : κ → ℝ) (r : ℕ) :
    (∑ i, F i) ^ r = ∑ h : Fin r → κ, ∏ k, F (h k) := by
  classical
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp

/-- Powers are bounded by exponentials. -/
theorem pow_le_factorial_mul_exp {G c : ℝ} (hG : 0 ≤ G) (hc : 0 < c) (r : ℕ) :
    G ^ r ≤ r.factorial * c ^ r * Real.exp (G / c) := by
  have h := Real.pow_div_factorial_le_exp (G / c) (by positivity) r
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  linarith

/-- The Taylor polynomial of the exponential of an exponent. -/
def taylorSum (J : ℕ) (E : ℝ) : ℝ := ∑ r ∈ Finset.range (J + 1), E ^ r / r.factorial

/-- The remainder of the exponential series. -/
theorem abs_exp_sub_taylorSum_le (J : ℕ) (E : ℝ) :
    |Real.exp E - taylorSum J E| ≤ |E| ^ (J + 1) * Real.exp |E| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (E : ℂ) (J + 1)
  have h1 : Complex.exp (E : ℂ) - ∑ m ∈ Finset.range (J + 1), (E : ℂ) ^ m / m.factorial =
      ((Real.exp E - taylorSum J E : ℝ) : ℂ) := by
    simp only [taylorSum]
    push_cast
    rfl
  rwa [h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h

/-- The constant in the remainder estimate. -/
def taylorConst (J : ℕ) : ℝ := (J + 1).factorial * 12 ^ (J + 1) * Real.exp (1 / 6)

/-- The remainder for a small exponent. -/
theorem abs_exp_sub_taylorSum_le_of_small (J : ℕ) {E η : ℝ} {ξ : Fin D → ℝ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1 / 12) (hE : |E| ≤ η * growth ξ) :
    |Real.exp E - taylorSum J E| ≤
      η ^ (J + 1) * taylorConst J * Real.exp (∑ c, ξ c ^ 2 / 6) := by
  have hG := one_le_growth ξ
  have hG0 : 0 ≤ growth ξ := zero_le_one.trans hG
  have h1 : |E| ≤ growth ξ / 12 := hE.trans (by nlinarith)
  have h2 := pow_le_factorial_mul_exp hG0 (by norm_num : (0 : ℝ) < 12) (J + 1)
  have h3 : growth ξ / 12 + growth ξ / 12 = 1 / 6 + ∑ c, ξ c ^ 2 / 6 := by
    rw [growth, ← Finset.sum_div]
    ring
  calc _ ≤ |E| ^ (J + 1) * Real.exp |E| := abs_exp_sub_taylorSum_le J E
    _ ≤ (η * growth ξ) ^ (J + 1) * Real.exp (growth ξ / 12) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hE _) (Real.exp_le_exp.mpr h1)
          (Real.exp_pos _).le (by positivity)
    _ = η ^ (J + 1) * growth ξ ^ (J + 1) * Real.exp (growth ξ / 12) := by rw [mul_pow]
    _ ≤ η ^ (J + 1) * ((J + 1).factorial * 12 ^ (J + 1) * Real.exp (growth ξ / 12)) *
          Real.exp (growth ξ / 12) := by gcongr
    _ = η ^ (J + 1) * ((J + 1).factorial * 12 ^ (J + 1)) *
          Real.exp (growth ξ / 12 + growth ξ / 12) := by
        rw [Real.exp_add]
        ring
    _ = _ := by
        rw [h3, Real.exp_add, taylorConst]
        ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A nonnegative weight with an exponential moment of a random vector. -/
structure WeightData (μ : Measure Ω) (D : ℕ) (C : ℝ) where
  /-- The random vector. -/
  vec : Ω → Fin D → ℝ
  /-- The weight. -/
  weight : Ω → ℝ
  /-- The random vector is measurable. -/
  measurable_vec : Measurable vec
  /-- The weight is measurable. -/
  measurable_weight : Measurable weight
  /-- The weight is nonnegative. -/
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  /-- The exponential moment exists. -/
  integrable : Integrable (fun ω => weight ω * Real.exp (∑ c, vec ω c ^ 2 / 6)) μ
  /-- The exponential moment is bounded. -/
  integral_le : ∫ ω, weight ω * Real.exp (∑ c, vec ω c ^ 2 / 6) ∂μ ≤ C

namespace WeightData

variable {C : ℝ} (W : WeightData μ D C)

/-- Functions bounded by the exponential are integrable against the weight, with a bounded
integral. -/
theorem integrable_mul {φ : Ω → ℝ} (hφ : Measurable φ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ ω, |φ ω| ≤ A * Real.exp (∑ c, W.vec ω c ^ 2 / 6)) :
    Integrable (fun ω => W.weight ω * φ ω) μ ∧ |∫ ω, W.weight ω * φ ω ∂μ| ≤ A * C := by
  have h1 (ω : Ω) : ‖W.weight ω * φ ω‖ ≤
      A * (W.weight ω * Real.exp (∑ c, W.vec ω c ^ 2 / 6)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.weight_nonneg ω), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h ω) (W.weight_nonneg ω)
  have h2 := W.integrable.const_mul A
  refine ⟨Integrable.mono' h2 (W.measurable_weight.mul hφ).aestronglyMeasurable
    (Eventually.of_forall h1), ?_⟩
  refine (norm_integral_le_of_norm_le h2 (Eventually.of_forall h1)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left W.integral_le hA

/-- Products of monomials are bounded by the exponential. -/
theorem abs_prod_mon_le {r : ℕ} (A : Fin r → MonIndex D) (ξ : Fin D → ℝ) :
    |∏ k, mon ξ (A k)| ≤
      r.factorial * 6 ^ r * Real.exp (1 / 6) * Real.exp (∑ c, ξ c ^ 2 / 6) := by
  have hG0 : 0 ≤ growth ξ := zero_le_one.trans (one_le_growth ξ)
  rw [Finset.abs_prod]
  calc ∏ k, |mon ξ (A k)| ≤ ∏ _k : Fin r, growth ξ :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => abs_mon_le ξ (A k)
    _ = growth ξ ^ r := by simp
    _ ≤ r.factorial * 6 ^ r * Real.exp (growth ξ / 6) :=
        pow_le_factorial_mul_exp hG0 (by norm_num) r
    _ = _ := by
        rw [growth, add_div, Finset.sum_div, Real.exp_add]
        ring

/-- The integral of a product of monomials against the weight. -/
def moment {r : ℕ} (A : Fin r → MonIndex D) : ℝ :=
  ∫ ω, W.weight ω * ∏ k, mon (W.vec ω) (A k) ∂μ

/-- Products of monomials are integrable, with bounded integrals. -/
theorem integrable_moment {r : ℕ} (A : Fin r → MonIndex D) :
    Integrable (fun ω => W.weight ω * ∏ k, mon (W.vec ω) (A k)) μ ∧
      |W.moment A| ≤ r.factorial * 6 ^ r * Real.exp (1 / 6) * C :=
  W.integrable_mul (Finset.measurable_fun_prod _ fun k _ =>
    (measurable_mon (A k)).comp W.measurable_vec) (by positivity)
      fun ω => abs_prod_mon_le A (W.vec ω)

/-- The integral of the Taylor polynomial. -/
theorem integral_taylorSum (J : ℕ) (X : MonIndex D × MonIndex D → ℝ) (v : Fin D → ℝ) :
    Integrable (fun ω => W.weight ω * taylorSum J (smallExponent X (W.vec ω) v)) μ ∧
      ∫ ω, W.weight ω * taylorSum J (smallExponent X (W.vec ω) v) ∂μ =
        ∑ r ∈ Finset.range (J + 1), ∑ h : Fin r → MonIndex D × MonIndex D,
          (r.factorial : ℝ)⁻¹ * W.moment (fun k => (h k).1) *
            ((∏ k, X (h k)) * ∏ k, mon v (h k).2) := by
  have h1 (ω : Ω) : W.weight ω * taylorSum J (smallExponent X (W.vec ω) v) =
      ∑ r ∈ Finset.range (J + 1), ∑ h : Fin r → MonIndex D × MonIndex D,
        (r.factorial : ℝ)⁻¹ * ((∏ k, X (h k)) * ∏ k, mon v (h k).2) *
          (W.weight ω * ∏ k, mon (W.vec ω) (h k).1) := by
    rw [taylorSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smallExponent, sum_pow_eq_sum_prod, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  simp_rw [h1]
  have h2 (r : ℕ) (h : Fin r → MonIndex D × MonIndex D) :=
    (W.integrable_moment fun k => (h k).1).1.const_mul
      ((r.factorial : ℝ)⁻¹ * ((∏ k, X (h k)) * ∏ k, mon v (h k).2))
  refine ⟨integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun h _ => h2 r h, ?_⟩
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun h _ => h2 r h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun h _ => h2 r h]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [integral_const_mul, moment]
  ring

/-- The remainder of the integral of the exponential. -/
theorem abs_integral_exp_sub_le (J : ℕ) {X : MonIndex D × MonIndex D → ℝ} {v : Fin D → ℝ} {η : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1 / 12)
    (hE : ∀ ξ, |smallExponent X ξ v| ≤ η * growth ξ) :
    |∫ ω, W.weight ω * Real.exp (smallExponent X (W.vec ω) v) ∂μ -
      ∫ ω, W.weight ω * taylorSum J (smallExponent X (W.vec ω) v) ∂μ| ≤
        η ^ (J + 1) * taylorConst J * C := by
  have hme : Measurable fun ω => smallExponent X (W.vec ω) v :=
    Finset.measurable_fun_sum _ fun P _ => (((measurable_mon P.1).comp W.measurable_vec).const_mul
      _).mul_const _
  have h1 := W.integrable_mul (φ := fun ω => Real.exp (smallExponent X (W.vec ω) v))
    (Real.measurable_exp.comp hme) (Real.exp_pos (1 / 6)).le fun ω => by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
      have h2 := (le_abs_self _).trans (hE (W.vec ω))
      have h3 := one_le_growth (W.vec ω)
      have h4 : 1 / 6 + ∑ c, W.vec ω c ^ 2 / 6 = growth (W.vec ω) / 6 := by
        rw [growth, ← Finset.sum_div]
        ring
      rw [h4]
      nlinarith
  rw [← integral_sub h1.1 (W.integral_taylorSum J X v).1]
  have h5 := W.integrable_mul (φ := fun ω => Real.exp (smallExponent X (W.vec ω) v) -
    taylorSum J (smallExponent X (W.vec ω) v)) ((Real.measurable_exp.comp hme).sub
      (Finset.measurable_fun_sum _ fun r _ => (hme.pow_const r).div_const _))
    (A := η ^ (J + 1) * taylorConst J) (by unfold taylorConst; positivity)
    fun ω => abs_exp_sub_taylorSum_le_of_small J hη hη1 (hE _)
  simpa only [mul_sub] using h5.2

end WeightData

end HearingTetrahedra.BridgeGerm
