import HearingTetrahedra.InsertionGerm.ClusterFactor

/-!
# The terms of a pair of neighbouring labels

The term of a relative place of two labels is the exponential weight of the place times the mean
record of the pair.  Beyond the window the mean record is constant, so that the terms form a
geometric sequence.
-/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The mean record depends only on short distances. -/
theorem lintegral_shortRecord_congr {I : Type*} [Fintype I] {K : ℕ} (a : I → V) {S T : I → ℕ}
    (hS : ∀ i, K ≤ S i) (hT : ∀ i, K ≤ T i) (h : SameWindows K S T) (θ : V) :
    ∫⁻ ω, shortRecord K a S θ ω ∂bridgeProb V = ∫⁻ ω, shortRecord K a T θ ω ∂bridgeProb V := by
  have hpos {S : I → ℕ} (hS : ∀ i, K ≤ S i) (i : I) (p : Fin (K + 1) × UnitTime) :
      0 ≤ (S i : ℝ) + offset K p := by
    have h1 : (K : ℝ) ≤ S i := by exact_mod_cast hS i
    linarith [(offset_bounds p).1]
  let F : (I × (Fin (K + 1) × UnitTime) → ℝ) → ℝ≥0∞ := fun y =>
    ∏ i, windowRecord K fun p => y (i, p) + meanShift a T i (offset K p) +
      2 * offset K p * ⟪θ, a i⟫
  have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ =>
    (measurable_windowRecord K).comp (measurable_pi_lambda _ fun p => by fun_prop)
  have h1 := lintegral_noise_family_eq (timeBasis V) (timeBasis V)
    (fun s : I × (Fin (K + 1) × UnitTime) => shortIncrement K a S s.1 s.2)
    (fun s => shortIncrement K a T s.1 s.2) (fun s r => by
      rw [shortIncrement, shortIncrement, shortIncrement, shortIncrement,
        inner_increment_increment (Nat.cast_nonneg _) (hpos hS _ _) (Nat.cast_nonneg _)
          (hpos hS _ _), inner_increment_increment (Nat.cast_nonneg _) (hpos hT _ _)
          (Nat.cast_nonneg _) (hpos hT _ _),
        h.overlap_eq _ _ (offset_bounds s.2) (offset_bounds r.2)]) hF
  refine Eq.trans (lintegral_congr fun ω => ?_) h1
  refine prod_congr rfl fun i _ => ?_
  congr 1
  funext p
  rw [shortPath, h.meanShift_eq a i (offset_bounds p)]

/-- The mean record of a pair with the second label at distance `g` after the first one. -/
def pairRecord (K : ℕ) (x y w : V) (g : ℕ) : ℝ := recordMean K ![x, y] ![K, K + g] w

/-- The exponent of one step of the second label. -/
def stepExponent (y w : V) : ℝ := 2 * ⟪w, y⟫ + ‖y‖ ^ 2

/-- The term of a pair with the second label at distance `g` after the first one. -/
def forwardTerm (K : ℕ) (x y w : V) (g : ℕ) : ℝ :=
  Real.exp (g * stepExponent y w) * pairRecord K x y w g

/-- The term of a pair at a relative place. -/
def pairTerm (K : ℕ) (x y w : V) : ℤ → ℝ
  | Int.ofNat g => forwardTerm K x y w g
  | Int.negSucc g => forwardTerm K y x w (g + 1)

/-- The mean record of a pair is invariant under translation. -/
theorem recordMean_pair_eq {K : ℕ} (x y w : V) {s g : ℕ} (hs : K ≤ s) :
    recordMean K ![x, y] ![s, s + g] w = pairRecord K x y w g := by
  rw [pairRecord, recordMean, recordMean]
  congr 1
  refine lintegral_shortRecord_congr _ (fun i => ?_) (fun i => ?_) (fun i j => Or.inl ?_) w
  · fin_cases i <;> simp <;> omega
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp <;> omega

/-- The mean record of a pair with the labels in the other order. -/
theorem recordMean_swap (K : ℕ) (x y w : V) (s t : ℕ) :
    recordMean K ![x, y] ![s, t] w = recordMean K ![y, x] ![t, s] w := by
  rw [recordMean, recordMean, ← lintegral_shortRecord_equiv (Equiv.swap (0 : Fin 2) 1)]
  have h1 : (fun j => (![x, y] : Fin 2 → V) (Equiv.swap (0 : Fin 2) 1 j)) = ![y, x] := by
    funext j
    fin_cases j <;> simp
  have h2 : (fun j => (![s, t] : Fin 2 → ℕ) (Equiv.swap (0 : Fin 2) 1 j)) = ![t, s] := by
    funext j
    fin_cases j <;> simp
  rw [h1, h2]

/-- The labels at the same place may be exchanged. -/
theorem forwardTerm_zero_swap (K : ℕ) (x y w : V) :
    forwardTerm K x y w 0 = forwardTerm K y x w 0 := by
  rw [forwardTerm, forwardTerm, pairRecord, pairRecord, recordMean_swap]
  simp

/-- Beyond the window the mean record is constant. -/
theorem pairRecord_far {K : ℕ} (x y w : V) {g : ℕ} (hg : K + 1 ≤ g) :
    pairRecord K x y w g = pairRecord K x y w (K + 1) := by
  rw [pairRecord, pairRecord, recordMean, recordMean]
  congr 1
  refine lintegral_shortRecord_congr _ (fun i => ?_) (fun i => ?_) (fun i j => ?_) w
  · fin_cases i <;> simp
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp <;> omega

/-- The terms are nonnegative. -/
theorem forwardTerm_nonneg (K : ℕ) (x y w : V) (g : ℕ) : 0 ≤ forwardTerm K x y w g :=
  mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg

/-- **The terms of a half-line.**  Beyond the window the sum is geometric. -/
theorem hasSum_forwardTerm {K : ℕ} {x y w : V} (h : stepExponent y w < 0) :
    HasSum (fun g : ℕ => forwardTerm K x y w (g + 1))
      (∑ g ∈ range K, forwardTerm K x y w (g + 1) +
        (1 - Real.exp (stepExponent y w))⁻¹ * forwardTerm K x y w (K + 1)) := by
  set c := stepExponent y w with hc
  have h1 : Real.exp c < 1 := Real.exp_lt_one_iff.mpr h
  have h2 := (hasSum_geometric_of_lt_one (Real.exp_pos c).le h1).mul_right
    (forwardTerm K x y w (K + 1))
  rw [← hasSum_nat_add_iff' K, add_sub_cancel_left]
  have h3 : (fun g : ℕ => forwardTerm K x y w (g + K + 1)) =
      fun g : ℕ => Real.exp c ^ g * forwardTerm K x y w (K + 1) := by
    funext g
    rw [forwardTerm, forwardTerm, pairRecord_far x y w (by omega : K + 1 ≤ g + K + 1),
      ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring
  change HasSum (fun g : ℕ => forwardTerm K x y w (g + K + 1)) _
  rw [h3]
  exact h2

/-- **The sum over all relative places.** -/
theorem hasSum_pairTerm {K : ℕ} {x y w : V} (hx : stepExponent x w < 0)
    (hy : stepExponent y w < 0) : HasSum (pairTerm K x y w)
      (forwardTerm K x y w 0 + ∑' g : ℕ, forwardTerm K x y w (g + 1) +
        ∑' g : ℕ, forwardTerm K y x w (g + 1)) := by
  have h1 : HasSum (fun g : ℕ => forwardTerm K x y w g)
      (forwardTerm K x y w 0 + ∑' g : ℕ, forwardTerm K x y w (g + 1)) := by
    rw [← hasSum_nat_add_iff' 1, sum_range_one, add_sub_cancel_left]
    exact (hasSum_forwardTerm hy).summable.hasSum
  exact HasSum.of_nat_of_neg_add_one (f := pairTerm K x y w) h1
    (hasSum_forwardTerm hx).summable.hasSum

end HearingTetrahedra.InsertionGerm
