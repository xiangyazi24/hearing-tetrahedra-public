import HearingTetrahedra.BridgeGerm.GaussianShift
import HearingTetrahedra.InsertionGerm.OrderCombination

/-!
# The drift sums in terms of records with a shifted drift

The exponential of the total increment in the normal direction is a change of measure which shifts
the drift of the short path.  The drift sums are therefore sums over the exceptional gap of the
mean records at the shifted drift, with a geometric weight.
-/

noncomputable section

open Finset MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- The vector whose Gaussian value is the total increment in a direction. -/
def driftVector (P : ℕ) (e : V) (l : ℝ) : TimeSpace V :=
  ∑ c, (l * √(2 * P : ℝ) * ⟪stdOrthonormalBasis ℝ V c, e⟫) • totalVector P c

/-- The Gaussian value of the drift vector. -/
theorem noise_driftVector (P : ℕ) (e : V) (l : ℝ) : ∀ᵐ ω ∂bridgeProb V,
    noise (timeBasis V) (driftVector P e l) ω = 2 * l * normalShift P e ω := by
  filter_upwards [noise_sum (timeBasis V) univ
    (fun c => l * √(2 * P : ℝ) * ⟪stdOrthonormalBasis ℝ V c, e⟫) (totalVector P)] with ω hω
  rw [driftVector, hω, normalShift, pathTotal, sum_inner]
  simp only [real_inner_smul_left]
  rw [show 2 * l * ((∑ c, √(2 * P : ℝ) * total P ω c * ⟪stdOrthonormalBasis ℝ V c, e⟫) / 2) =
    l * ∑ c, √(2 * P : ℝ) * total P ω c * ⟪stdOrthonormalBasis ℝ V c, e⟫ by ring, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [total]
  ring

/-- The norm of the drift vector. -/
theorem norm_sq_driftVector {P : ℕ} (hP : 0 < P) {e : V} (he : ‖e‖ = 1) (l : ℝ) :
    ‖driftVector P e l‖ ^ 2 = 2 * (P * l ^ 2) := by
  have h1 := orthonormal_totalVector (V := V) hP
  rw [← real_inner_self_eq_norm_sq, driftVector, h1.inner_sum]
  have h2 : ∑ c, ⟪stdOrthonormalBasis ℝ V c, e⟫ ^ 2 = 1 := by
    have h3 := (stdOrthonormalBasis ℝ V).sum_sq_norm_inner_right e
    simpa [he] using h3
  have h4 : √(2 * P : ℝ) ^ 2 = 2 * P := Real.sq_sqrt (by positivity)
  calc _ = ∑ c, (l ^ 2 * √(2 * P : ℝ) ^ 2) * ⟪stdOrthonormalBasis ℝ V c, e⟫ ^ 2 :=
        sum_congr rfl fun c _ => by simp only [conj_trivial]; ring
    _ = _ := by rw [← mul_sum, h2, h4]; ring

omit [Fintype I] in
/-- The components of the window increments along the drift vector. -/
theorem inner_driftVector {K P : ℕ} (hP : 0 < P) (a : I → V) {S : I → ℕ} {i : I}
    (hS : K ≤ S i ∧ S i < P) (e : V) (l : ℝ) (p : Fin (K + 1) × UnitTime) :
    ⟪driftVector P e l, shortIncrement K a S i p⟫ = 2 * offset K p * ⟪l • e, a i⟫ := by
  have h1 : √(2 * P : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [driftVector, sum_inner, real_inner_smul_left,
    ← (stdOrthonormalBasis ℝ V).sum_inner_mul_inner e (a i), mul_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [real_inner_smul_left, inner_totalVector a hS, real_inner_comm e]
  field_simp

/-- **Change of the drift.** -/
theorem lintegral_exp_mul_shortRecord {K P : ℕ} (hP : 0 < P) (a : I → V) {S : I → ℕ}
    (hS : ∀ i, K ≤ S i ∧ S i < P) (θ : V) {e : V} (he : ‖e‖ = 1) (l : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * l * normalShift P e ω)) * shortRecord K a S θ ω
      ∂bridgeProb V = ENNReal.ofReal (Real.exp (P * l ^ 2)) *
        ∫⁻ ω, shortRecord K a S (θ + l • e) ω ∂bridgeProb V := by
  let F : (I × (Fin (K + 1) × UnitTime) → ℝ) → ℝ≥0∞ := fun y =>
    ∏ i, windowRecord K fun p => y (i, p) + meanShift a S i (offset K p) +
      2 * offset K p * ⟪θ, a i⟫
  have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ =>
    (measurable_windowRecord K).comp (measurable_pi_lambda _ fun p => by fun_prop)
  have h1 := lintegral_exp_noise_mul (timeBasis V) (driftVector P e l)
    (fun s : I × (Fin (K + 1) × UnitTime) => shortIncrement K a S s.1 s.2) hF
  rw [norm_sq_driftVector hP he, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h1
  refine Eq.trans (lintegral_congr_ae ?_) (h1.trans ?_)
  · filter_upwards [noise_driftVector P e l] with ω hω
    rw [hω]
    rfl
  · congr 1
    refine lintegral_congr fun ω => ?_
    simp only [F, shortRecord, inner_driftVector hP a (hS _)]
    refine prod_congr rfl fun i _ => ?_
    congr 1
    funext p
    rw [shortPath, inner_add_left]
    ring

/-- The mean of the records of the short path. -/
def recordMean (K : ℕ) (a : I → V) (S : I → ℕ) (θ : V) : ℝ :=
  (∫⁻ ω, shortRecord K a S θ ω ∂bridgeProb V).toReal

/-- The average of one exponential summand is a mean record at the shifted drift. -/
theorem integral_mul_nearExp {K P : ℕ} (hP : 0 < P) (a : I → V) {S : I → ℕ}
    (hS : ∀ i, K ≤ S i ∧ S i < P) (θ : V) {e : V} (he : ‖e‖ = 1) (y l : ℝ) :
    ∫ ω, (shortRecord K a S θ ω).toReal * nearExp P (y - normalShift P e ω) l ∂bridgeProb V =
      Real.exp (-(2 * l * y)) * recordMean K a S (θ + l • e) := by
  obtain ⟨C, hC, hW⟩ := exists_weightData a θ
  have hfin := (hW K P S hP).1
  have h1 (ω : BridgeSpace V) : (shortRecord K a S θ ω).toReal *
      nearExp P (y - normalShift P e ω) l = Real.exp (-(P * l ^ 2)) * Real.exp (-(2 * l * y)) *
        (ENNReal.ofReal (Real.exp (2 * l * normalShift P e ω)) * shortRecord K a S θ ω).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, nearExp,
      show -(2 * l * (y - normalShift P e ω)) = -(2 * l * y) + 2 * l * normalShift P e ω by ring,
      Real.exp_add]
    ring
  simp only [h1]
  rw [integral_const_mul, integral_toReal, lintegral_exp_mul_shortRecord hP a hS θ he,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, recordMean]
  · have h2 : Real.exp (-(P * l ^ 2)) * Real.exp (P * l ^ 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination (Real.exp (-(2 * l * y)) *
      (∫⁻ ω, shortRecord K a S (θ + l • e) ω ∂bridgeProb V).toReal) * h2
  · exact ((((measurable_normalShift P e).const_mul (2 * l)).exp.ennreal_ofReal).mul
      (measurable_shortRecord K a S θ)).aemeasurable
  · filter_upwards [hfin] with ω hω
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω

/-- The average of a half-line of exponential summands. -/
theorem integral_mul_farExp {K P : ℕ} (hP : 0 < P) (a : I → V) {S : I → ℕ}
    (hS : ∀ i, K ≤ S i ∧ S i < P) (θ : V) {e : V} (he : ‖e‖ = 1) {ℓ l : ℝ} (hℓ : 0 < ℓ)
    (hl : 0 < l) (A : ℝ) :
    ∫ ω, (shortRecord K a S θ ω).toReal * farExp ℓ P (A - normalShift P e ω / ℓ) l
      ∂bridgeProb V = Real.exp (-(2 * l * (A * ℓ))) * (1 - Real.exp (-(2 * l * ℓ)))⁻¹ *
        recordMean K a S (θ + l • e) := by
  have h1 (ω : BridgeSpace V) : (shortRecord K a S θ ω).toReal *
      farExp ℓ P (A - normalShift P e ω / ℓ) l = (1 - Real.exp (-(2 * l * ℓ)))⁻¹ *
        ((shortRecord K a S θ ω).toReal * nearExp P (A * ℓ - normalShift P e ω) l) := by
    rw [farExp_eq hℓ hl, nearExp,
      show ℓ * (A - normalShift P e ω / ℓ) = A * ℓ - normalShift P e ω by field_simp]
    ring
  simp only [h1]
  rw [integral_const_mul, integral_mul_nearExp hP a hS θ he]
  ring

namespace NormalFrame

variable {n : ℕ} {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)} {k l₀ : Fin (n + 1)} {d : ℕ}
  (F : NormalFrame a σ k l₀ d)

omit [FiniteDimensional ℝ V] in
/-- The places of a slice lie in the short path. -/
theorem places_mem {m g : ℕ} (hg : g ≤ m ^ 2 + 1) (i : Fin (n + 1)) :
    m ^ 2 ≤ F.places m g i ∧ F.places m g i < shortLength n (m ^ 2) := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have h1 : truncate (m ^ 2) (slice l₀ m g) = slice l₀ m g := by
    funext l
    simp only [truncate, slice]
    split_ifs <;> omega
  have h2 := place_truncate_lt σ k (m ^ 2) (slice l₀ m g) i
  rwa [h1] at h2

/-- The mean record of a slice at a drift. -/
def sliceRecord (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m g : ℕ)
    (l : ℝ) : ℝ :=
  recordMean (m ^ 2) a (F.places m g) (cutDrift B k + l • F.normal)

open Classical in
/-- **The drift sums in terms of mean records.**  If the exceptional point is strictly inside the
sphere, the drift may have any sign. -/
theorem driftSum_eq (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m : ℕ) {l : ℝ}
    (hl : B.slack l₀ = 0 → 0 < l) : F.driftSum B m l =
      ∑ g ∈ range (m ^ 2 + 1), (if Admissible σ (slice l₀ m g) then
        Real.exp (-(g * (B.slack l₀ + 2 * l * F.height))) * F.sliceRecord B m g l else 0) +
          if B.slack l₀ = 0 then Real.exp (-((m ^ 2 + 1 : ℕ) * (2 * l * F.height))) *
            (1 - Real.exp (-(2 * l * F.height)))⁻¹ * F.sliceRecord B m (m ^ 2 + 1) l else 0 := by
  have hP : 0 < shortLength n (m ^ 2) := by rw [shortLength]; positivity
  rw [driftSum, combine]
  congr 1
  · refine sum_congr rfl fun g hg => ?_
    have hg' : g ≤ m ^ 2 + 1 := (mem_range.mp hg).le
    split_ifs
    · rw [mean, integral_mul_nearExp hP a (F.places_mem hg') _ F.norm_normal, ← mul_assoc,
        ← Real.exp_add, sliceRecord]
      congr 2
      ring
    · rfl
  · split_ifs with h0
    · rw [mean, integral_mul_farExp hP a (F.places_mem le_rfl) _ F.norm_normal
        (show 0 < F.height from F.height_pos) (hl h0), sliceRecord]
      congr 3
      ring
    · rfl

end NormalFrame

end HearingTetrahedra.InsertionGerm
