import HearingTetrahedra.InsertionGerm.OrderReduction
import HearingTetrahedra.InsertionGerm.UniformExpansion

/-!
# Combinations of averages of one order

Both the one-dimensional sums of an order and the sum of exponentials in the drift are the same
combination of averages over short paths.  Expansions of the averaged functions are combined with
an error of moderate growth.
-/

noncomputable section

open Filter Finset MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

namespace NormalFrame

variable {k l₀ : Fin (n + 1)} {d : ℕ} (F : NormalFrame a σ k l₀ d)

/-- The average of a function of the short path for a configuration of places. -/
def mean (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m g : ℕ)
    (f : ℝ → ℝ) : ℝ :=
  ∫ ω, (shortRecord (m ^ 2) a (F.places m g) (cutDrift B k) ω).toReal *
    f (normalShift (shortLength n (m ^ 2)) F.normal ω) ∂bridgeProb V

open Classical in
/-- Combination of the averages of an order: one function for each short exceptional gap and one
for the long exceptional gaps. -/
def combine (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m : ℕ) (f : ℕ → ℝ → ℝ)
    (f' : ℝ → ℝ) : ℝ :=
  ∑ g ∈ range (m ^ 2 + 1), (if Admissible σ (slice l₀ m g) then
    Real.exp (-(g * B.slack l₀)) * F.mean B m g (f g) else 0) +
      if B.slack l₀ = 0 then F.mean B m (m ^ 2 + 1) f' else 0

/-- The coefficients of an order. -/
def orderCoeff (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (M m j : ℕ) : ℝ :=
  F.combine B m (fun g x => nearCoeff M (shortLength n (m ^ 2)) (g * F.height - x) j) fun x =>
    farCoeff M F.height (shortLength n (m ^ 2)) ((m ^ 2 + 1 : ℕ) - x / F.height) j

/-- The sum of exponentials in the drift of an order. -/
def driftSum (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m : ℕ) (l : ℝ) : ℝ :=
  F.combine B m (fun g x => nearExp (shortLength n (m ^ 2)) (g * F.height - x) l) fun x =>
    farExp F.height (shortLength n (m ^ 2)) ((m ^ 2 + 1 : ℕ) - x / F.height) l

/-- The one-dimensional sums as a combination. -/
theorem reduced_eq (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m : ℕ) (t : ℝ) :
    F.reduced B m t = planeMass F.dir * F.combine B m
      (fun g x => nearGauss (shortLength n (m ^ 2)) (g * F.height - x) t) fun x =>
        farGauss F.height (shortLength n (m ^ 2)) ((m ^ 2 + 1 : ℕ) - x / F.height) t := rfl

/-- The square of the normal displacement in terms of the total increment. -/
theorem normalShift_sq_le_half (P : ℕ) {e : V} (he : ‖e‖ = 1) (ω : BridgeSpace V) :
    normalShift P e ω ^ 2 ≤ (P : ℝ) / 2 * ∑ c, total (V := V) P ω c ^ 2 := by
  have h2 := abs_real_inner_le_norm (pathTotal P ω) e
  rw [he, mul_one] at h2
  have h1 : ⟪pathTotal P ω, e⟫ ^ 2 ≤ ‖pathTotal P ω‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [norm_sq_pathTotal] at h1
  rw [normalShift]
  linarith

/-- **Expansions of combinations.** -/
theorem exists_combine_error (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (ι : Type) (s : Finset ι) (c : ι → ℝ) (f : ℕ → ℝ → ℝ) (f' : ℝ → ℝ)
      (κ : ι → ℕ → ℝ → ℝ) (κ' : ι → ℝ → ℝ) (A A' : ℝ), 0 ≤ A → 0 ≤ A' →
      (∀ g, Measurable (f g)) → Measurable f' → (∀ i g, Measurable (κ i g)) →
      (∀ i, Measurable (κ' i)) →
      (∀ x q : ℝ, x ^ 2 ≤ (shortLength n (m ^ 2) : ℝ) / 2 * q →
        (∀ g ≤ m ^ 2, |f g x - ∑ i ∈ s, c i * κ i g x| ≤ A * Real.exp (q / 6) ∧
          ∀ i, |κ i g x| ≤ A' * Real.exp (q / 6)) ∧
        |f' x - ∑ i ∈ s, c i * κ' i x| ≤ A * Real.exp (q / 6) ∧
          ∀ i, |κ' i x| ≤ A' * Real.exp (q / 6)) →
        |F.combine B m f f' - ∑ i ∈ s, c i * F.combine B m (κ i) (κ' i)| ≤
          ((m : ℝ) ^ 2 + 2) * (A * C) := by
  classical
  obtain ⟨C, hC, hW⟩ := exists_weightData a (cutDrift B k)
  refine ⟨C, hC, fun m ι s c f f' κ κ' A A' hA hA' hf hf' hκ hκ' h => ?_⟩
  set P := shortLength n (m ^ 2) with hP
  have hP0 : 0 < P := by rw [hP, shortLength]; positivity
  have hx := measurable_normalShift (V := V) P F.normal
  have hone (g : ℕ) (f : ℝ → ℝ) (κ : ι → ℝ → ℝ) (hf : Measurable f) (hκ : ∀ i, Measurable (κ i))
      (h : ∀ x q : ℝ, x ^ 2 ≤ (P : ℝ) / 2 * q → |f x - ∑ i ∈ s, c i * κ i x| ≤
        A * Real.exp (q / 6) ∧ ∀ i, |κ i x| ≤ A' * Real.exp (q / 6)) :
      |F.mean B m g f - ∑ i ∈ s, c i * F.mean B m g (κ i)| ≤ A * C := by
    obtain ⟨-, W, hvec, hweight⟩ := hW (m ^ 2) P (F.places m g) hP0
    have hw (ω) : (shortRecord (m ^ 2) a (F.places m g) (cutDrift B k) ω).toReal =
        W.weight ω := by rw [hweight]
    have h1 (ω) := h (normalShift P F.normal ω) _ (normalShift_sq_le_half P F.norm_normal ω)
    simp only [Finset.sum_div] at h1
    simp only [mean, hw, ← hP]
    exact abs_mean_sub_le W s c (hf.comp hx) (fun i _ => (hκ i).comp hx) hA hA'
      (fun i _ ω => by rw [hvec]; exact (h1 ω).2 i) fun ω => by rw [hvec]; exact (h1 ω).1
  let e : ℕ → ℝ := fun g => if Admissible σ (slice l₀ m g) then Real.exp (-(g * B.slack l₀)) else 0
  let e' : ℝ := if B.slack l₀ = 0 then 1 else 0
  have he (g : ℕ) : 0 ≤ e g ∧ e g ≤ 1 := by
    simp only [e]
    split_ifs
    · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) g) (B.slack_nonneg l₀)
      linarith
    · exact ⟨le_rfl, zero_le_one⟩
  have he' : 0 ≤ e' ∧ e' ≤ 1 := by
    simp only [e']
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hcomb (f : ℕ → ℝ → ℝ) (f' : ℝ → ℝ) : F.combine B m f f' =
      ∑ g ∈ range (m ^ 2 + 1), e g * F.mean B m g (f g) + e' * F.mean B m (m ^ 2 + 1) f' := by
    simp only [combine, e, e', ite_mul, zero_mul, one_mul]
  have h2 : F.combine B m f f' - ∑ i ∈ s, c i * F.combine B m (κ i) (κ' i) =
      ∑ g ∈ range (m ^ 2 + 1), e g *
        (F.mean B m g (f g) - ∑ i ∈ s, c i * F.mean B m g (κ i g)) +
          e' * (F.mean B m (m ^ 2 + 1) f' - ∑ i ∈ s, c i * F.mean B m (m ^ 2 + 1) (κ' i)) := by
    simp only [hcomb, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_sum]
    rw [sum_comm (s := s)]
    simp only [mul_left_comm (c _) (e _), mul_left_comm (c _) e']
    ring
  have hAC : 0 ≤ A * C := mul_nonneg hA hC
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  have h3 : |∑ g ∈ range (m ^ 2 + 1), e g *
      (F.mean B m g (f g) - ∑ i ∈ s, c i * F.mean B m g (κ i g))| ≤
        ((m : ℝ) ^ 2 + 1) * (A * C) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => A * C) fun g hg => ?_).trans
      (le_of_eq ?_))
    · have hg' : g ≤ m ^ 2 := by have := mem_range.mp hg; omega
      rw [abs_mul, abs_of_nonneg (he g).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (he g).2).trans
        (hone g (f g) (fun i => κ i g) (hf g) (fun i => hκ i g) fun x q hq => (h x q hq).1 g hg')
    · rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
  have h4 : |e' * (F.mean B m (m ^ 2 + 1) f' -
      ∑ i ∈ s, c i * F.mean B m (m ^ 2 + 1) (κ' i))| ≤ A * C := by
    rw [abs_mul, abs_of_nonneg he'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) he'.2).trans
      (hone _ f' κ' hf' hκ' fun x q hq => (h x q hq).2)
  linarith

/-- The length of the short path dominates the window. -/
theorem shortLength_ge (n m : ℕ) : (m : ℝ) ^ 2 + 1 ≤ (shortLength n (m ^ 2) : ℝ) := by
  rw [shortLength]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (by positivity : 0 ≤ (m : ℝ) ^ 2 + 1)]

end NormalFrame

end HearingTetrahedra.InsertionGerm
