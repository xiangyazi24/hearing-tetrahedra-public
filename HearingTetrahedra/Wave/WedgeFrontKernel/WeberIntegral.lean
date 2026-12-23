import HearingTetrahedra.Wave.WedgeFront.BesselSeries
import HearingTetrahedra.Wave.WedgeFront.HankelCoefficients
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The Weber integral of two Bessel functions

The Gaussian integral of a product of two Bessel functions of the same order is a modified
Bessel function. The two power series are multiplied and integrated term by term; the
coefficients are summed by the generalized Vandermonde identity.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
open HearingTetrahedra.Wave.WedgeFront

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- A pointwise sum of integrable functions with summable norms is integrable, and the
integral is the sum of the integrals. -/
theorem integrable_of_hasSum {α ι : Type*} [MeasurableSpace α] [Countable ι] {μ : Measure α}
    {F : ι → α → ℝ} {f : α → ℝ} (hF : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ a, ‖F i a‖ ∂μ) (hf : ∀ᵐ a ∂μ, HasSum (fun i => F i a) (f a)) :
    Integrable f μ ∧ HasSum (fun i => ∫ a, F i a ∂μ) (∫ a, f a ∂μ) := by
  constructor
  · constructor
    · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
        (f := fun s a => ∑ i ∈ s, F i a) (fun s => ?_) ?_
      · exact (integrable_finsetSum s fun i _ => hF i).aestronglyMeasurable
      · filter_upwards [hf] with a ha using ha
    · have h1 : ∫⁻ a, ‖f a‖ₑ ∂μ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hf] with a ha
        rw [← ha.tsum_eq]
        exact enorm_tsum_le_tsum_enorm
      refine h1.trans_lt ?_
      rw [lintegral_tsum fun i => (hF i).aestronglyMeasurable.enorm]
      have h2 : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := fun i =>
        (ofReal_integral_norm_eq_lintegral_enorm (hF i)).symm
      simp only [h2]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun a => norm_nonneg _) hs]
      exact ENNReal.ofReal_lt_top
  · have h := hasSum_integral_of_summable_integral_norm hF hs
    have h3 : ∫ a, ∑' i, F i a ∂μ = ∫ a, f a ∂μ :=
      integral_congr_ae (by filter_upwards [hf] with a ha using ha.tsum_eq)
    rwa [h3] at h

/-- The Gaussian moments with a real exponent. -/
theorem integral_rpow_gaussian {q t : ℝ} (hq : -1 < q) (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), s ^ (2 * q + 1) * Real.exp (-t * s ^ 2) =
      t ^ (-(q + 1)) / 2 * Real.Gamma (q + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * q + 1) (b := t) two_pos
    (by linarith) ht
  simp only [Real.rpow_two] at h
  rw [h, show (2 * q + 1 + 1) / 2 = q + 1 by ring, show -(2 * q + 1 + 1) / 2 = -(q + 1) by ring]
  ring

/-- The triple series behind the product of two Bessel functions. -/
def tripleTerm (μ x y : ℝ) (i : ℕ × ℕ × ℕ) : ℝ :=
  x ^ i.1 / (i.1.factorial : ℝ) * (y ^ i.2.1 / (i.2.1.factorial : ℝ) *
    ((x * y) ^ i.2.2 / ((i.2.2.factorial : ℝ) * Real.Gamma (μ + i.2.2 + 1))))

/-- The diagonal series of a modified Bessel function without its leading power. -/
def besselCore (μ w : ℝ) : ℝ :=
  ∑' k : ℕ, w ^ k / ((k.factorial : ℝ) * Real.Gamma (μ + k + 1))

/-- The diagonal series converges absolutely. -/
theorem summable_besselCore {μ : ℝ} (hμ : 0 ≤ μ) (w : ℝ) :
    Summable fun k : ℕ => ‖w ^ k / ((k.factorial : ℝ) * Real.Gamma (μ + k + 1))‖ := by
  have hG : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    ((Real.summable_pow_div_factorial |w|).mul_left (Real.Gamma (μ + 1))⁻¹)
  have hk : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 := gamma_factorial_le hμ k
  have h2 : Real.Gamma (μ + 1) ≤ Real.Gamma (μ + k + 1) :=
    (le_mul_of_one_le_right hG.le hk).trans h1
  have h3 : 0 < Real.Gamma (μ + k + 1) := hG.trans_le h2
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  rw [← div_eq_inv_mul, div_div]
  gcongr

/-- The sum of a product of three absolutely convergent series. -/
theorem hasSum_mul_three {a b c : ℕ → ℝ} {A B C : ℝ} (ha : HasSum a A) (hb : HasSum b B)
    (hc : HasSum c C) :
    HasSum (fun i : ℕ × ℕ × ℕ => a i.1 * (b i.2.1 * c i.2.2)) (A * (B * C)) := by
  have hbc := hb.summable.norm.mul_norm hc.summable.norm
  have h1 : HasSum (fun i : ℕ × ℕ => b i.1 * c i.2) (B * C) := hb.mul hc hbc.of_norm
  exact ha.mul h1 (ha.summable.norm.mul_norm hbc).of_norm

/-- The exponential series. -/
theorem hasSum_exp (x : ℝ) : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- The triple series sums to a product of two exponentials and the diagonal series. -/
theorem hasSum_tripleTerm {μ : ℝ} (hμ : 0 ≤ μ) (x y : ℝ) :
    HasSum (tripleTerm μ x y) (Real.exp x * (Real.exp y * besselCore μ (x * y))) := by
  have hc : HasSum (fun k : ℕ => (x * y) ^ k / ((k.factorial : ℝ) * Real.Gamma (μ + k + 1)))
      (besselCore μ (x * y)) := (summable_besselCore hμ (x * y)).of_norm.hasSum
  have h := hasSum_mul_three (hasSum_exp x) (hasSum_exp y) hc
  exact (congrArg (fun f => HasSum f _) (funext fun i => rfl)).mpr h

/-- Resummation of the triple series over the pairs of total exponents. -/
theorem hasSum_pairs {μ : ℝ} (hμ : 0 ≤ μ) (x y : ℝ) :
    HasSum (fun p : ℕ × ℕ => x ^ p.1 * y ^ p.2 *
      ∑ k ∈ Finset.range (min p.1 p.2 + 1), weberSummand μ p.1 p.2 k)
      (Real.exp x * (Real.exp y * besselCore μ (x * y))) := by
  classical
  let φ : ℕ × ℕ × ℕ → ℕ × ℕ := fun i => (i.1 + i.2.2, i.2.1 + i.2.2)
  have h := (hasSum_tripleTerm hμ x y).tsum_fiberwise φ
  refine (congrArg (fun f => HasSum f _) (funext ?_)).mpr h
  rintro ⟨a, b⟩
  let e : ℕ → ℕ × ℕ × ℕ := fun k => (a - k, b - k, k)
  have hset : φ ⁻¹' {(a, b)} = ((Finset.range (min a b + 1)).image e : Finset (ℕ × ℕ × ℕ)) := by
    ext ⟨i, j, k⟩
    simp only [φ, e, mem_preimage, mem_singleton_iff, Prod.mk.injEq, Finset.coe_image,
      Finset.coe_range, mem_image, mem_Iio]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨k, by omega, by omega, by omega, rfl⟩
    · rintro ⟨l, h1, h2, h3, rfl⟩
      omega
  rw [hset, Finset.tsum_subtype' _ (tripleTerm μ x y), Finset.sum_image, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hka : k ≤ a := hk'.trans (min_le_left _ _)
    have hkb : k ≤ b := hk'.trans (min_le_right _ _)
    have hxa : x ^ a = x ^ (a - k) * x ^ k := by rw [← pow_add, Nat.sub_add_cancel hka]
    have hyb : y ^ b = y ^ (b - k) * y ^ k := by rw [← pow_add, Nat.sub_add_cancel hkb]
    simp only [e, tripleTerm, weberSummand, hxa, hyb, mul_pow, div_eq_mul_inv, mul_inv]
    ring
  · intro k _ l _ hkl
    exact congrArg (fun i : ℕ × ℕ × ℕ => i.2.2) hkl

/-- One term of the product of two modified series under the Gaussian weight. -/
def pairTerm (μ t r r' : ℝ) (p : ℕ × ℕ) (s : ℝ) : ℝ :=
  s * Real.exp (-t * s ^ 2) *
    (modifiedBesselTerm μ (s * r) p.1 * modifiedBesselTerm μ (s * r') p.2)

/-- The common factor of the integrated product. -/
def pairFactor (μ t r r' : ℝ) : ℝ :=
  (r / 2) ^ μ * (r' / 2) ^ μ * t ^ (-(μ + 1)) / 2

/-- A term of the product is a Gaussian moment. -/
theorem pairTerm_eq {μ t r r' s : ℝ} (hr : 0 < r) (hr' : 0 < r') (hs : 0 < s) (p : ℕ × ℕ) :
    pairTerm μ t r r' p s = (r / 2) ^ (μ + 2 * (p.1 : ℝ)) * (r' / 2) ^ (μ + 2 * (p.2 : ℝ)) /
      (((p.1.factorial : ℝ) * Real.Gamma (μ + p.1 + 1)) *
        ((p.2.factorial : ℝ) * Real.Gamma (μ + p.2 + 1))) *
      (s ^ (2 * (μ + p.1 + p.2) + 1) * Real.exp (-t * s ^ 2)) := by
  have h1 : (s * r / 2) ^ (μ + 2 * (p.1 : ℝ)) =
      s ^ (μ + 2 * (p.1 : ℝ)) * (r / 2) ^ (μ + 2 * (p.1 : ℝ)) := by
    rw [mul_div_assoc, Real.mul_rpow hs.le (by positivity)]
  have h2 : (s * r' / 2) ^ (μ + 2 * (p.2 : ℝ)) =
      s ^ (μ + 2 * (p.2 : ℝ)) * (r' / 2) ^ (μ + 2 * (p.2 : ℝ)) := by
    rw [mul_div_assoc, Real.mul_rpow hs.le (by positivity)]
  have h3 : s ^ (2 * (μ + p.1 + p.2) + 1) =
      s ^ (μ + 2 * (p.1 : ℝ)) * s ^ (μ + 2 * (p.2 : ℝ)) * s := by
    rw [← Real.rpow_add hs, ← Real.rpow_add_one hs.ne']
    congr 1
    ring
  unfold pairTerm modifiedBesselTerm
  rw [h1, h2, h3, div_mul_div_comm]
  ring

/-- The terms are integrable. -/
theorem integrable_pairTerm {μ t r r' : ℝ} (hμ : 0 ≤ μ) (ht : 0 < t) (hr : 0 < r)
    (hr' : 0 < r') (p : ℕ × ℕ) : IntegrableOn (pairTerm μ t r r' p) (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 2 * (μ + p.1 + p.2) + 1)
    (by have := Nat.cast_nonneg (α := ℝ) p.1; have := Nat.cast_nonneg (α := ℝ) p.2; linarith)
    two_pos ht)
  simp only [Real.rpow_two] at h
  refine IntegrableOn.congr_fun (h.const_mul _) (fun s hs => (pairTerm_eq hr hr' hs p).symm)
    measurableSet_Ioi

/-- The integral of a term. -/
theorem integral_pairTerm {μ t r r' : ℝ} (hμ : 0 ≤ μ) (ht : 0 < t) (hr : 0 < r)
    (hr' : 0 < r') (p : ℕ × ℕ) :
    ∫ s in Ioi (0 : ℝ), pairTerm μ t r r' p s = pairFactor μ t r r' *
      (((r / 2) ^ 2 / t) ^ p.1 * ((r' / 2) ^ 2 / t) ^ p.2 *
        ∑ k ∈ Finset.range (min p.1 p.2 + 1), weberSummand μ p.1 p.2 k) := by
  have ha := Nat.cast_nonneg (α := ℝ) p.1
  have hb := Nat.cast_nonneg (α := ℝ) p.2
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => pairTerm_eq hr hr' hs p,
    integral_const_mul, integral_rpow_gaussian (by linarith) ht,
    weberCoefficient (by linarith) p.1 p.2]
  have h1 : (r / 2) ^ (μ + 2 * (p.1 : ℝ)) = (r / 2) ^ μ * ((r / 2) ^ 2) ^ p.1 := by
    rw [Real.rpow_add (by positivity), ← pow_mul, ← Real.rpow_natCast]
    push_cast
    rfl
  have h2 : (r' / 2) ^ (μ + 2 * (p.2 : ℝ)) = (r' / 2) ^ μ * ((r' / 2) ^ 2) ^ p.2 := by
    rw [Real.rpow_add (by positivity), ← pow_mul, ← Real.rpow_natCast]
    push_cast
    rfl
  have h3 : t ^ (-(μ + p.1 + p.2 + 1)) = t ^ (-(μ + 1)) * (t ^ p.1)⁻¹ * (t ^ p.2)⁻¹ := by
    rw [show -(μ + p.1 + p.2 + 1) = -(μ + 1) + -(p.1 : ℝ) + -(p.2 : ℝ) by ring,
      Real.rpow_add ht, Real.rpow_add ht, Real.rpow_neg ht.le (p.1 : ℝ),
      Real.rpow_neg ht.le (p.2 : ℝ), Real.rpow_natCast, Real.rpow_natCast]
  unfold pairFactor
  rw [h1, h2, h3]
  generalize (r / 2) ^ 2 = A
  generalize (r' / 2) ^ 2 = B
  rw [div_pow, div_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The modified Bessel function with its leading power taken out. -/
theorem modifiedBesselI_eq_core {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 ≤ z) :
    modifiedBesselI μ z = (z / 2) ^ μ * besselCore μ ((z / 2) ^ 2) := by
  unfold modifiedBesselI besselCore
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [modifiedBesselTerm, bessel_radial_factor hμ hz, show z ^ 2 / 4 = (z / 2) ^ 2 by ring,
    mul_div_assoc]

/-- Weber's second exponential integral: the Gaussian integral of a product of two Bessel
functions of the same order. -/
theorem weber_integral {μ t r r' : ℝ} (hμ : 0 ≤ μ) (ht : 0 < t) (hr : 0 < r) (hr' : 0 < r') :
    IntegrableOn (fun s => s * Real.exp (-t * s ^ 2) *
        (besselJ μ (s * r) * besselJ μ (s * r'))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s * Real.exp (-t * s ^ 2) *
        (besselJ μ (s * r) * besselJ μ (s * r')) =
      1 / (2 * t) * Real.exp (-(r ^ 2 + r' ^ 2) / (4 * t)) *
        modifiedBesselI μ (r * r' / (2 * t)) := by
  let X := (r / 2) ^ 2 / t
  let Y := (r' / 2) ^ 2 / t
  let F : ℕ × ℕ → ℝ → ℝ := fun p s => (-1) ^ p.1 * (-1) ^ p.2 * pairTerm μ t r r' p s
  have hF (p : ℕ × ℕ) : Integrable (F p) (volume.restrict (Ioi 0)) :=
    (integrable_pairTerm hμ ht hr hr' p).const_mul _
  have hnn (p : ℕ × ℕ) (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : 0 ≤ pairTerm μ t r r' p s := by
    have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
    exact mul_nonneg (mul_nonneg hs0 (Real.exp_pos _).le)
      (mul_nonneg (modifiedBesselTerm_nonneg (by linarith) (by positivity) _)
        (modifiedBesselTerm_nonneg (by linarith) (by positivity) _))
  have hnorm (p : ℕ × ℕ) : ∫ s in Ioi (0 : ℝ), ‖F p s‖ = pairFactor μ t r r' * (X ^ p.1 *
      Y ^ p.2 * ∑ k ∈ Finset.range (min p.1 p.2 + 1), weberSummand μ p.1 p.2 k) := by
    rw [← integral_pairTerm hμ ht hr hr' p]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [F, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact Real.norm_of_nonneg (hnn p s hs)
  have hsum : Summable fun p : ℕ × ℕ => ∫ s in Ioi (0 : ℝ), ‖F p s‖ := by
    simp only [hnorm]
    exact (hasSum_pairs hμ X Y).summable.mul_left _
  have hpt : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), HasSum (fun p => F p s)
      (s * Real.exp (-t * s ^ 2) * (besselJ μ (s * r) * besselJ μ (s * r'))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
    have h1 := summable_besselTerm hμ (z := s * r) (by positivity)
    have h2 := summable_besselTerm hμ (z := s * r') (by positivity)
    have h3 := (h1.hasSum.mul h2.hasSum
      (summable_mul_of_summable_norm h1.norm h2.norm)).mul_left (s * Real.exp (-t * s ^ 2))
    refine (congrArg (fun f => HasSum f _) (funext fun p => ?_)).mpr h3
    simp only [F, pairTerm, besselTerm]
    ring
  obtain ⟨h1, h2⟩ := integrable_of_hasSum hF hsum hpt
  refine ⟨h1, ?_⟩
  have hval (p : ℕ × ℕ) : ∫ s in Ioi (0 : ℝ), F p s = pairFactor μ t r r' * ((-X) ^ p.1 *
      (-Y) ^ p.2 * ∑ k ∈ Finset.range (min p.1 p.2 + 1), weberSummand μ p.1 p.2 k) := by
    rw [integral_const_mul, integral_pairTerm hμ ht hr hr' p, neg_pow X, neg_pow Y]
    ring
  simp only [hval] at h2
  rw [h2.unique ((hasSum_pairs hμ (-X) (-Y)).mul_left _),
    modifiedBesselI_eq_core hμ (by positivity)]
  have h4 : -X * -Y = (r * r' / (2 * t) / 2) ^ 2 := by
    simp only [X, Y]
    field_simp
  have h5 : Real.exp (-(r ^ 2 + r' ^ 2) / (4 * t)) = Real.exp (-X) * Real.exp (-Y) := by
    rw [← Real.exp_add]
    congr 1
    simp only [X, Y]
    field_simp
    ring
  have h6 : (r * r' / (2 * t) / 2) ^ μ = (r / 2) ^ μ * (r' / 2) ^ μ * t ^ (-μ) := by
    rw [Real.rpow_neg ht.le, ← Real.inv_rpow ht.le, ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have h7 : t ^ (-(μ + 1)) = t ^ (-μ) * t⁻¹ := by
    rw [neg_add, Real.rpow_add ht, Real.rpow_neg_one]
  unfold pairFactor
  rw [h4, h5, h6, h7]
  field_simp

end HearingTetrahedra.Wave.WedgeFrontKernel
