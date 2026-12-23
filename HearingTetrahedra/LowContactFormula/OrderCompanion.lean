import HearingTetrahedra.LowContactFormula.Companion
import HearingTetrahedra.LowContactFormula.OrderReduction

/-!
# The positive companion of one order

The series of one order is holomorphic and bounded on a disc whose radius is an
inverse polynomial in the window.  At negative arguments it is a Gaussian mean of
the records of the short gaps at displaced drifts.
-/

noncomputable section

open Finset MeasureTheory Module Filter Metric
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)} {r d : ℕ}

/-- The records of a family of configurations of one order at a displacement of the drift. -/
def orderCompanion (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1))
    (G : ℕ → Finset (Fin (n + 1) → ℕ)) (m : ℕ) (ξ : V) : ℝ :=
  ∑ c ∈ G m, Real.exp (-∑ l, c l * B.slack l) *
    companionTerm (m ^ 2) a (configPlaces σ k m c) (cutDrift B k) (configShift B k c) ξ

theorem orderCompanion_nonneg (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (k : Fin (n + 1)) (G : ℕ → Finset (Fin (n + 1) → ℕ)) (m : ℕ) (ξ : V) :
    0 ≤ orderCompanion B k G m ξ :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (companionTerm_nonneg _ _ _ _ _ _)

/-- The radius of the disc for windows of index `m`. -/
def discRadius (n : ℕ) (D : ℝ) (m : ℕ) : ℝ :=
  (12 * (((n : ℝ) + 1) * ((m : ℝ) ^ 2 + 1) + (D * ((m : ℝ) ^ 2 + 1)) ^ 2))⁻¹

theorem discRadius_pos (n : ℕ) (D : ℝ) (m : ℕ) : 0 < discRadius n D m := by
  unfold discRadius
  positivity

theorem moderate_inv_discRadius (n : ℕ) (D : ℝ) : Moderate fun m => (discRadius n D m)⁻¹ := by
  simp only [discRadius, inv_inv]
  have h : Moderate fun m : ℕ => (m : ℝ) ^ 2 + 1 := (moderate_id.pow 2).add (moderate_const 1)
  exact (moderate_const _).mul (((moderate_const _).mul h).add (((moderate_const D).mul h).pow 2))

/-- The places of a configuration lie in the short path. -/
theorem configPlaces_mem {m : ℕ} {c : Fin (n + 1) → ℕ} (hc : ∀ l, c l ≤ m ^ 2 + 1)
    (k i : Fin (n + 1)) :
    m ^ 2 ≤ configPlaces σ k m c i ∧ configPlaces σ k m c i < shortLength n (m ^ 2) := by
  have h : truncate (m ^ 2) c = c := by
    funext l
    rw [truncate]
    exact min_eq_left (hc l)
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have h1 := place_truncate_lt σ k (m ^ 2) c i
  rwa [h] at h1

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The constraint on the arguments, for all configurations of an order. -/
theorem discRadius_mul_le {D : ℝ} {m : ℕ} {q : V}
    (hq : ‖q‖ ≤ D * ((m : ℝ) ^ 2 + 1)) :
    2 * discRadius n D m * (6 * ((shortLength n (m ^ 2) : ℕ) + ‖q‖ ^ 2)) ≤ 1 := by
  set X := ((n : ℝ) + 1) * ((m : ℝ) ^ 2 + 1) + (D * ((m : ℝ) ^ 2 + 1)) ^ 2 with hX
  have hX0 : 0 < X := by positivity
  have h1 : ((shortLength n (m ^ 2) : ℕ) : ℝ) + ‖q‖ ^ 2 ≤ X := by
    rw [shortLength]
    push_cast
    exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hq 2)
  have h2 : discRadius n D m = (12 * X)⁻¹ := rfl
  rw [h2]
  calc 2 * (12 * X)⁻¹ * (6 * ((shortLength n (m ^ 2) : ℕ) + ‖q‖ ^ 2)) ≤
        2 * (12 * X)⁻¹ * (6 * X) := by gcongr
    _ = 1 := by field_simp; norm_num

omit [FiniteDimensional ℝ V] in
/-- The weights of the configurations are at most one. -/
theorem slackWeight_le_one (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (c : Fin (n + 1) → ℕ) : Real.exp (-∑ l, c l * B.slack l) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun l _ =>
    mul_nonneg (Nat.cast_nonneg _) (B.slack_nonneg l)))

/-- **The series of one order is holomorphic with a moderate bound.** -/
theorem exists_orderSeries_bound (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (k : Fin (n + 1)) {G : ℕ → Finset (Fin (n + 1) → ℕ)} (hG : Truncated G)
    {e : Fin r → V} (he : Orthonormal ℝ e) {D : ℝ}
    (hq : ∀ m, ∀ c ∈ G m, ‖configShift B k c‖ ≤ D * ((m : ℝ) ^ 2 + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, DifferentiableOn ℂ (orderSeries B k e G m) (ball 0 (discRadius n D m)) ∧
      ∀ t ∈ ball (0 : ℂ) (discRadius n D m),
        ‖orderSeries B k e G m t‖ ≤ ((m : ℝ) ^ 2 + 2) ^ (n + 1) * C := by
  obtain ⟨C, hC, h⟩ := exists_transverse_moment a (cutDrift B k) (norm_transverse_le he)
  refine ⟨2 ^ r * C, by positivity, fun m => ?_⟩
  have hP : 0 < shortLength n (m ^ 2) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hρ := discRadius_pos n D m
  have key (c) (hc : c ∈ G m) := by
    have h1 := discRadius_mul_le (n := n) (hq m c hc)
    have h2 := h (m ^ 2) (shortLength n (m ^ 2)) (configPlaces σ k m c) (configShift B k c)
      (2 * discRadius n D m) hP (by positivity) h1
    exact meanSeries_holomorphic (μ := bridgeProb V) (r := r)
      (P := (shortLength n (m ^ 2) : ℕ)) (η := 2 * discRadius n D m) (Nat.cast_nonneg _) hρ
      (by nlinarith [mul_nonneg hρ.le (sq_nonneg ‖configShift B k c‖)]) le_rfl
      (measurable_transverseSq e (shortLength n (m ^ 2)) (configShift B k c))
      (measurable_recordWeight (m ^ 2) a (configPlaces σ k m c) (cutDrift B k))
      (fun ω => sq_nonneg _) (recordWeight_nonneg _ _ _ _) h2.1 h2.2
  constructor
  · unfold orderSeries
    exact DifferentiableOn.fun_sum fun c hc => (key c hc).1.const_mul _
  · intro t ht
    rw [orderSeries]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (2 ^ r * C) fun c hc => ?_).trans ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (slackWeight_le_one B c)).trans
        ((key c hc).2 t ht)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hG.card_le m) (by positivity)

/-- **The series of one order at negative arguments.** -/
theorem orderSeries_neg (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (k : Fin (n + 1)) {G : ℕ → Finset (Fin (n + 1) → ℕ)} (hG : Truncated G)
    {e : Fin r → V} (he : Orthonormal ℝ e) {D : ℝ}
    (hq : ∀ m, ∀ c ∈ G m, ‖configShift B k c‖ ≤ D * ((m : ℝ) ^ 2 + 1)) {m : ℕ} {x : ℝ}
    (hx : x ^ 2 ≤ discRadius n D m) :
    Integrable (fun g : EuclideanSpace ℝ (Fin r) => Real.exp (-‖g‖ ^ 2) *
      orderCompanion B k G m (x • lift e g)) ∧
    (orderSeries B k e G m ((-(x ^ 2) : ℝ) : ℂ)).re =
      (Real.pi ^ (r / 2 : ℝ))⁻¹ * ∫ g : EuclideanSpace ℝ (Fin r), Real.exp (-‖g‖ ^ 2) *
        orderCompanion B k G m (x • lift e g) := by
  have hP : 0 < shortLength n (m ^ 2) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hcond (c) (hc : c ∈ G m) :
      x ^ 2 * (6 * ((shortLength n (m ^ 2) : ℕ) + ‖configShift B k c‖ ^ 2)) ≤ 1 := by
    have h1 := discRadius_mul_le (n := n) (hq m c hc)
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans h1
    linarith [discRadius_pos n D m]
  have hint (c) (hc : c ∈ G m) := (integral_companionTerm he hP a
    (fun i => configPlaces_mem (σ := σ) (hG m c hc) k i) (cutDrift B k) (configShift B k c) one_pos
        (x := x)
      (by rw [div_one]; exact hcond c hc)).1
  simp only [one_mul] at hint
  have hsum (g : EuclideanSpace ℝ (Fin r)) : Real.exp (-‖g‖ ^ 2) *
      orderCompanion B k G m (x • lift e g) = ∑ c ∈ G m,
        Real.exp (-∑ l, c l * B.slack l) * (Real.exp (-‖g‖ ^ 2) * companionTerm (m ^ 2) a
          (configPlaces σ k m c) (cutDrift B k) (configShift B k c) (x • lift e g)) := by
    rw [orderCompanion, mul_sum]
    exact sum_congr rfl fun c _ => by ring
  simp only [hsum]
  refine ⟨integrable_finsetSum _ fun c hc => (hint c hc).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun c hc => (hint c hc).const_mul _, orderSeries, Complex.re_sum,
      mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [Complex.re_ofReal_mul, configSeries_neg he hP a (fun i => configPlaces_mem (σ := σ) (hG m c
      hc) k i) _ _
    (hcond c hc), integral_const_mul]
  ring

/-- **A bound for the companion against a wider Gaussian.** -/
theorem exists_orderCompanion_wide (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (k : Fin (n + 1)) {G : ℕ → Finset (Fin (n + 1) → ℕ)} (hG : Truncated G)
    {e : Fin r → V} (he : Orthonormal ℝ e) {D : ℝ}
    (hq : ∀ m, ∀ c ∈ G m, ‖configShift B k c‖ ≤ D * ((m : ℝ) ^ 2 + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (x : ℝ), x ^ 2 ≤ discRadius n D m →
      Integrable (fun g : EuclideanSpace ℝ (Fin r) => Real.exp (-(1 / 2 * ‖g‖ ^ 2)) *
        orderCompanion B k G m (x • lift e g)) ∧
      ∫ g : EuclideanSpace ℝ (Fin r), Real.exp (-(1 / 2 * ‖g‖ ^ 2)) *
        orderCompanion B k G m (x • lift e g) ≤ ((m : ℝ) ^ 2 + 2) ^ (n + 1) * C := by
  obtain ⟨C, hC, h⟩ := exists_transverse_moment a (cutDrift B k) (norm_transverse_le he)
  have hπ := Real.pi_pos
  refine ⟨(Real.pi / (1 / 2)) ^ (r / 2 : ℝ) * C, by positivity, fun m x hx => ?_⟩
  have hP : 0 < shortLength n (m ^ 2) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hcond (c) (hc : c ∈ G m) :
      x ^ 2 / (1 / 2) * (6 * ((shortLength n (m ^ 2) : ℕ) + ‖configShift B k c‖ ^ 2)) ≤ 1 := by
    have h1 := discRadius_mul_le (n := n) (hq m c hc)
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans h1
    linarith
  have hint (c) (hc : c ∈ G m) := integral_companionTerm he hP a
    (fun i => configPlaces_mem (σ := σ) (hG m c hc) k i) (cutDrift B k) (configShift B k c)
      (by norm_num : (0 : ℝ) < 1 / 2) (x := x) (hcond c hc)
  have hsum (g : EuclideanSpace ℝ (Fin r)) : Real.exp (-(1 / 2 * ‖g‖ ^ 2)) *
      orderCompanion B k G m (x • lift e g) = ∑ c ∈ G m,
        Real.exp (-∑ l, c l * B.slack l) * (Real.exp (-(1 / 2 * ‖g‖ ^ 2)) *
          companionTerm (m ^ 2) a (configPlaces σ k m c) (cutDrift B k) (configShift B k c)
            (x • lift e g)) := by
    rw [orderCompanion, mul_sum]
    exact sum_congr rfl fun c _ => by ring
  simp only [hsum]
  refine ⟨integrable_finsetSum _ fun c hc => (hint c hc).1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun c hc => (hint c hc).1.const_mul _]
  refine (sum_le_card_nsmul _ _ ((Real.pi / (1 / 2)) ^ (r / 2 : ℝ) * C) fun c hc => ?_).trans ?_
  · rw [integral_const_mul]
    refine (mul_le_of_le_one_left (integral_nonneg fun g => mul_nonneg (Real.exp_pos _).le
      (companionTerm_nonneg _ _ _ _ _ _)) (slackWeight_le_one B c)).trans ?_
    rw [(hint c hc).2]
    set P : ℝ := ((shortLength n (m ^ 2) : ℕ) : ℝ)
    have hPx : 0 ≤ P * x ^ 2 := by positivity
    have hη : x ^ 2 / (1 / 2 + P * x ^ 2) * (6 * (P + ‖configShift B k c‖ ^ 2)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num)
        (by linarith)) (by positivity)).trans (hcond c hc)
    have h2 := (h (m ^ 2) (shortLength n (m ^ 2)) (configPlaces σ k m c) (configShift B k c)
      (x ^ 2 / (1 / 2 + P * x ^ 2)) hP (by positivity) hη).2
    refine mul_le_mul (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) h2
      (integral_nonneg fun ω => mul_nonneg (recordWeight_nonneg _ _ _ _ _) (Real.exp_pos _).le)
      (by positivity)
    exact div_le_div_of_nonneg_left hπ.le (by norm_num) (by linarith)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hG.card_le m) (by positivity)

end HearingTetrahedra.LowContactFormula
