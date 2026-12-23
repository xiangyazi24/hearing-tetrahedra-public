import HearingTetrahedra.BridgeGerm.ModelMoment

/-!
# Independent parts of a Gaussian family

Two mutually orthogonal families of Gaussian values have the law of two independent
families.  Consequently the mean of the window records of two separated blocks is the
product of the two means; the labels of the later block add their sum to the drift of
the earlier one.
-/

noncomputable section

open MeasureTheory Finset ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

universe u

/-- **Orthogonal families on a product space.** -/
theorem lintegral_noise_sum {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {κ₁ κ₂ : Type u} {k₁ k₁' : κ₁ → H} {k₂ k₂' : κ₂ → H}
    (h₁ : ∀ s r, ⟪k₁ s, k₁ r⟫ = ⟪k₁' s, k₁' r⟫) (h₂ : ∀ s r, ⟪k₂ s, k₂ r⟫ = ⟪k₂' s, k₂' r⟫)
    (h₁₂ : ∀ s r, ⟪k₁ s, k₂ r⟫ = 0) {F : (κ₁ → ℝ) × (κ₂ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (fun s => noise b (k₁ s) ω, fun s => noise b (k₂ s) ω) ∂coordLaw ι =
      ∫⁻ z, F (fun s => noise b (k₁' s) z.1, fun s => noise b (k₂' s) z.2)
        ∂(coordLaw ι).prod (coordLaw ι) := by
  have hm₁ (k : κ₁ → H) : Measurable fun ω s => noise b (k s) ω :=
    measurable_pi_lambda _ fun s => measurable_noise b (k s)
  have hm₂ (k : κ₂ → H) : Measurable fun ω s => noise b (k s) ω :=
    measurable_pi_lambda _ fun s => measurable_noise b (k s)
  let S : Bool → Type u := fun i => Bool.rec κ₁ κ₂ i
  let k : ∀ i, S i → H := fun i => match i with
    | false => k₁
    | true => k₂
  have h := (iIndepFun_noise b k (fun i j hij => by
    match i, j with
    | false, false => exact absurd rfl hij
    | false, true => exact h₁₂
    | true, false => exact fun s r => (real_inner_comm _ _).trans (h₁₂ r s)
    | true, true => exact absurd rfl hij)).indepFun (show false ≠ true by decide)
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map (hm₁ k₁).aemeasurable
    (hm₂ k₂).aemeasurable).mp h
  rw [map_noise_family_eq b b k₁ k₁' h₁, map_noise_family_eq b b k₂ k₂' h₂,
    Measure.map_prod_map _ _ (hm₁ k₁') (hm₂ k₂')] at h3
  rw [← lintegral_map hF ((hm₁ k₁).prodMk (hm₂ k₂)), h3,
    lintegral_map hF ((hm₁ k₁').prodMap (hm₂ k₂'))]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I₁ I₂ : Type u} [Fintype I₁] [Fintype I₂]

/-- The product of the window records of a block, as a function of the Gaussian values. -/
private def blockValue {I : Type*} [Fintype I] (K : ℕ) (a : I → V) (S : I → ℕ) (θ : V)
    (y : I × (Fin (K + 1) × UnitTime) → ℝ) : ℝ≥0∞ :=
  ∏ i, windowRecord K fun p =>
    y (i, p) + meanShift a S i (offset K p) + 2 * offset K p * ⟪θ, a i⟫

omit [FiniteDimensional ℝ V] in
private theorem measurable_blockValue {I : Type*} [Fintype I] (K : ℕ) (a : I → V) (S : I → ℕ)
    (θ : V) : Measurable (blockValue K a S θ) := by
  have := Finite.to_countable (α := I)
  refine Finset.measurable_fun_prod _ fun i _ => (measurable_windowRecord K).comp ?_
  exact measurable_pi_lambda _ fun p =>
    ((measurable_pi_apply (i, p)).add_const _).add_const _

private theorem shortRecord_eq_blockValue {I : Type*} [Fintype I] (K : ℕ) (a : I → V) (S : I → ℕ)
    (θ : V) (ω : BridgeSpace V) : shortRecord K a S θ ω = blockValue K a S θ fun p =>
      noise (timeBasis V) (shortIncrement K a S p.1 p.2) ω := rfl

section Separated

variable {K : ℕ} (a : I₁ ⊕ I₂ → V) {S : I₁ ⊕ I₂ → ℕ} (hS : ∀ i, K ≤ S i)
  (hsep : ∀ i j, S (.inl i) + K + 1 ≤ S (.inr j))

omit [Fintype I₁] [Fintype I₂] in
include hS hsep in
/-- Increments of separated blocks are orthogonal. -/
private theorem inner_separated (i : I₁) (j : I₂) (p q : Fin (K + 1) × UnitTime) :
    ⟪shortIncrement K (fun i => a (.inl i)) (fun i => S (.inl i)) i p,
      shortIncrement K (fun i => a (.inr i)) (fun i => S (.inr i)) j q⟫ = 0 := by
  have hK (i : I₁ ⊕ I₂) (p : Fin (K + 1) × UnitTime) : 0 ≤ (S i : ℝ) + offset K p := by
    have h1 : (K : ℝ) ≤ S i := by exact_mod_cast hS i
    linarith [(offset_bounds p).1]
  have hs (i : I₁ ⊕ I₂) : (0 : ℝ) ≤ S i := Nat.cast_nonneg _
  have hKn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 : (S (.inl i) : ℝ) + K + 1 ≤ S (.inr j) := by exact_mod_cast hsep i j
  have h2 := (offset_bounds p).2
  have h3 := (offset_bounds q).1
  simp only [shortIncrement]
  rw [inner_increment (hK (.inl i) p) (hs (.inl i)) (hK (.inr j) q) (hs (.inr j)),
    min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith),
    min_eq_left (by linarith)]
  ring

omit [FiniteDimensional ℝ V] in
include hsep in
/-- The later labels shift the drift of the earlier ones. -/
private theorem shift_left (θ : V) (i : I₁) (p : Fin (K + 1) × UnitTime) :
    meanShift a S (.inl i) (offset K p) + 2 * offset K p * ⟪θ, a (.inl i)⟫ =
      meanShift (fun i => a (.inl i)) (fun i => S (.inl i)) i (offset K p) +
        2 * offset K p * ⟪θ + ∑ j, a (.inr j), a (.inl i)⟫ := by
  have h2 : ∑ j : I₂, 2 * (min (S (.inr j) : ℝ) (S (.inl i) + offset K p) -
      min (S (.inr j) : ℝ) (S (.inl i))) * ⟪a (.inr j), a (.inl i)⟫ =
        ∑ j : I₂, 2 * offset K p * ⟪a (.inr j), a (.inl i)⟫ := Finset.sum_congr rfl fun j _ => by
    have h3 : (S (.inl i) : ℝ) + K + 1 ≤ S (.inr j) := by exact_mod_cast hsep i j
    have h4 := (offset_bounds p).2
    have hKn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    rw [min_eq_right (a := (S (.inr j) : ℝ)) (by linarith),
      min_eq_right (a := (S (.inr j) : ℝ)) (by linarith)]
    ring
  rw [meanShift, Fintype.sum_sum_type, h2, meanShift, inner_add_left, sum_inner, mul_add,
    Finset.mul_sum]
  ring

omit [FiniteDimensional ℝ V] in
include hsep in
/-- The earlier labels do not act on the later ones. -/
private theorem shift_right (i : I₂) (p : Fin (K + 1) × UnitTime) :
    meanShift a S (.inr i) (offset K p) =
      meanShift (fun i => a (.inr i)) (fun i => S (.inr i)) i (offset K p) := by
  have h2 : ∑ j : I₁, 2 * (min (S (.inl j) : ℝ) (S (.inr i) + offset K p) -
      min (S (.inl j) : ℝ) (S (.inr i))) * ⟪a (.inl j), a (.inr i)⟫ = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have h3 : (S (.inl j) : ℝ) + K + 1 ≤ S (.inr i) := by exact_mod_cast hsep j i
      have h4 := (offset_bounds p).1
      have hKn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      rw [min_eq_left (a := (S (.inl j) : ℝ)) (by linarith),
        min_eq_left (a := (S (.inl j) : ℝ)) (by linarith)]
      ring
  rw [meanShift, Fintype.sum_sum_type, h2, zero_add, meanShift]

include hsep in
/-- The record of two separated blocks in terms of the Gaussian values of the blocks. -/
private theorem shortRecord_separated (θ : V) (ω : BridgeSpace V) : shortRecord K a S θ ω =
    shortRecord K (fun i => a (.inl i)) (fun i => S (.inl i)) (θ + ∑ j, a (.inr j)) ω *
      shortRecord K (fun i => a (.inr i)) (fun i => S (.inr i)) θ ω := by
  rw [shortRecord, Fintype.prod_sum_type, shortRecord, shortRecord]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => congrArg (windowRecord K) ?_)
    (Finset.prod_congr rfl fun i _ => congrArg (windowRecord K) ?_)
  · funext p
    rw [shortPath, shortPath, add_assoc, shift_left a hsep, ← add_assoc]
    rfl
  · funext p
    rw [shortPath, shortPath, shift_right a hsep]
    rfl

include hS hsep in
/-- **Separated blocks.** -/
theorem lintegral_shortRecord_sum (θ : V) : ∫⁻ ω, shortRecord K a S θ ω ∂bridgeProb V =
    (∫⁻ ω, shortRecord K (fun i => a (.inl i)) (fun i => S (.inl i)) (θ + ∑ j, a (.inr j)) ω
      ∂bridgeProb V) *
      ∫⁻ ω, shortRecord K (fun i => a (.inr i)) (fun i => S (.inr i)) θ ω ∂bridgeProb V := by
  have hF₁ := measurable_blockValue K (fun i => a (.inl i)) (fun i => S (.inl i))
    (θ + ∑ j, a (.inr j))
  have hF₂ := measurable_blockValue K (fun i => a (.inr i)) (fun i => S (.inr i)) θ
  have h := lintegral_noise_sum (timeBasis V)
    (k₁ := fun p : I₁ × (Fin (K + 1) × UnitTime) =>
      shortIncrement K (fun i => a (.inl i)) (fun i => S (.inl i)) p.1 p.2)
    (k₂ := fun p : I₂ × (Fin (K + 1) × UnitTime) =>
      shortIncrement K (fun i => a (.inr i)) (fun i => S (.inr i)) p.1 p.2)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun p q => inner_separated a hS hsep p.1 q.1 p.2 q.2)
    ((hF₁.comp measurable_fst).mul (hF₂.comp measurable_snd))
  have hm₁ : Measurable fun ω => shortRecord K (fun i => a (.inl i)) (fun i => S (.inl i))
      (θ + ∑ j, a (.inr j)) ω := by
    simp only [shortRecord_eq_blockValue]
    exact hF₁.comp (measurable_pi_lambda _ fun p => measurable_noise _ _)
  have hm₂ : Measurable fun ω => shortRecord K (fun i => a (.inr i)) (fun i => S (.inr i)) θ ω := by
    simp only [shortRecord_eq_blockValue]
    exact hF₂.comp (measurable_pi_lambda _ fun p => measurable_noise _ _)
  rw [← lintegral_prod_mul hm₁.aemeasurable hm₂.aemeasurable]
  simp only [shortRecord_separated a hsep]
  exact h

end Separated

end HearingTetrahedra.LowContactFormula
