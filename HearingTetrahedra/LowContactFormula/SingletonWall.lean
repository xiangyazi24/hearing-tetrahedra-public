import HearingTetrahedra.LowContactFormula.BlockReindex
import HearingTetrahedra.LowContact.Pair

/-!
# The walls of three labels opposite a singleton

Three labels have minus the label `0` as their sum.  The exponent of one label and of its
complement are opposite linear functions of the transverse displacement, up to the excess of the
label.  At the wall of one label the density has a simple pole, whose numerator is the squared
length of the label times the density of the other two labels.
-/

noncomputable section

open Finset MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology

namespace HearingTetrahedra.LowContactFormula

open GermFormula.BlockAmplitude

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {a : Fin 4 → V} {ξ : V}

/-- The three labels opposite the label `0`. -/
def triple (a : Fin 4 → V) (j : Fin 3) : V := a j.succ

/-- The excess of a label over the singleton. -/
def tripleExcess (a : Fin 4 → V) (j : Fin 3) : ℝ := ‖triple a j‖ ^ 2 + ⟪a 0, triple a j⟫

/-- The drift of the three labels at a transverse displacement. -/
def tripleDrift (a : Fin 4 → V) (ξ : V) : V := (1 / 2 : ℝ) • a 0 + ξ

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The three labels sum to the opposite of the singleton. -/
theorem sum_triple (ha : ∑ i, a i = 0) : ∑ j, triple a j = -a 0 := by
  rw [Fin.sum_univ_succ] at ha
  exact eq_neg_of_add_eq_zero_right ha

/-- A proper set of three labels is a single label or the complement of one. -/
theorem triple_sets : ∀ T : Finset (Fin 3), T.Nonempty → T ≠ univ → ∃ i, T = {i} ∨ T = {i}ᶜ := by
  decide

omit [FiniteDimensional ℝ V] in
/-- For displacements orthogonal to the singleton, the total exponent of the three labels is zero.
-/
theorem exponent_triple_univ (ha : ∑ i, a i = 0) (hξ : ⟪ξ, a 0⟫ = 0) :
    subsetExponent (triple a) (tripleDrift a ξ) univ = 0 := by
  rw [subsetExponent, sum_triple ha, norm_neg, inner_neg_right, tripleDrift, inner_add_left,
    real_inner_smul_left, hξ, real_inner_self_eq_norm_sq]
  ring

omit [FiniteDimensional ℝ V] in
/-- The exponent of one label is its excess plus twice its inner product with the displacement. -/
theorem exponent_triple_single (a : Fin 4 → V) (ξ : V) (i : Fin 3) :
    subsetExponent (triple a) (tripleDrift a ξ) {i} =
      tripleExcess a i + 2 * ⟪ξ, triple a i⟫ := by
  rw [subsetExponent, sum_singleton, tripleDrift, inner_add_left, real_inner_smul_left,
    tripleExcess]
  ring

omit [FiniteDimensional ℝ V] in
/-- The exponent of two labels, in terms of the excess of the third label. -/
theorem exponent_triple_compl (ha : ∑ i, a i = 0) (hξ : ⟪ξ, a 0⟫ = 0) (i : Fin 3) :
    subsetExponent (triple a) (tripleDrift a ξ) {i}ᶜ =
      tripleExcess a i - 2 * ⟪ξ, triple a i⟫ := by
  have h1 : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), triple a j = -(a 0 + triple a i) := by
    have h2 := sum_compl_add_sum {i} (triple a)
    rw [sum_singleton, sum_triple ha] at h2
    rw [eq_sub_of_add_eq h2]
    abel
  rw [subsetExponent, h1, norm_neg, inner_neg_right, tripleDrift, norm_add_sq_real,
    inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    hξ, real_inner_self_eq_norm_sq, tripleExcess]
  ring

omit [FiniteDimensional ℝ V] in
/-- The drift is strict if the displacement is between all walls. -/
theorem triple_strict (ha : ∑ i, a i = 0) (hξ : ⟪ξ, a 0⟫ = 0)
    (h : ∀ i, |2 * ⟪ξ, triple a i⟫| < -tripleExcess a i) :
    IsStrict (triple a) (tripleDrift a ξ) := by
  intro T h1 h2
  obtain ⟨i, rfl | rfl⟩ := triple_sets T h1 h2
  · rw [exponent_triple_single]
    linarith [le_abs_self (2 * ⟪ξ, triple a i⟫), h i]
  · rw [exponent_triple_compl ha hξ]
    linarith [neg_abs_le (2 * ⟪ξ, triple a i⟫), h i]

/-- The first label behind the two others. -/
def lastEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun := Sum.elim ![1, 2] fun _ => 0
  invFun := ![.inr 0, .inl 0, .inl 1]
  left_inv := by decide
  right_inv := by decide

/-- The first label before the two others. -/
def firstEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3 where
  toFun := Sum.elim (fun _ => 0) ![1, 2]
  invFun := ![.inl 0, .inr 0, .inr 1]
  left_inv := by decide
  right_inv := by decide

variable {e : Fin 2 → V}

omit [FiniteDimensional ℝ V] in
/-- The displacements in a frame orthogonal to the singleton are orthogonal to it. -/
theorem frameShift_perp (h : ∀ k, ⟪e k, a 0⟫ = 0) (x : ℝ × ℝ) : ⟪frameShift e x, a 0⟫ = 0 := by
  rw [frameShift, inner_add_left, real_inner_smul_left, real_inner_smul_left, h, h]
  ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The last two steps sum to the opposite of the first two. -/
private theorem pair_sum (ha : ∑ i, a i = 0) : a 2 + a 3 = -(a 0 + a 1) := by
  rw [Fin.sum_univ_four] at ha
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← ha]
  abel

/-- **The pole at the wall of the first label**, for displacements in its direction. -/
theorem exists_first_wall (hr : PlanarRecordLimit) (hk : PlanarKernelLimit) (ha : ∑ i, a i = 0)
    (ha0 : ∀ i, a i ≠ 0) (hm : 0 < gramMinor (a 2) (a 3)) (he : Orthonormal ℝ e)
    (hperp : ∀ k, ⟪e k, a 0⟫ = 0) {x₀ : ℝ × ℝ}
    (h0 : tripleExcess a 0 + 2 * ⟪frameShift e x₀, triple a 0⟫ = 0)
    (hneg : tripleExcess a 0 < 0)
    (h : ∀ i ≠ 0, |2 * ⟪frameShift e x₀, triple a i⟫| < -tripleExcess a i) :
    ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (x₀.1, x₀.2) ∧ ∀ᶠ x : ℝ × ℝ in 𝓝 x₀,
      (tripleExcess a 0 + 2 * ⟪frameShift e x, triple a 0⟫ < 0 →
        IsStrict (triple a) (tripleDrift a (frameShift e x)) ∧ G (x.1, x.2) =
        (((1 - Real.exp (tripleExcess a 0 + 2 * ⟪frameShift e x, triple a 0⟫)) *
          blockDensity 0 (triple a) (tripleDrift a (frameShift e x)) : ℝ) : ℂ)) ∧
      (tripleExcess a 0 + 2 * ⟪frameShift e x, triple a 0⟫ = 0 → G (x.1, x.2) =
        ((‖a 1‖ ^ 2 * pairLimit (a 2) (a 3) (frameShift e x + (1 / 2 : ℝ) • a 1) : ℝ) : ℂ)) := by
  have hξ := frameShift_perp hperp
  obtain ⟨G, hG, h1⟩ := exists_wall_series_of lastEquiv (0 : Fin 3) (0 : Fin 2) (0 : Fin 1)
    (b := triple a) (fun j => ha0 _) ((1 / 2 : ℝ) • a 0) he
    (fun x => exponent_triple_univ ha (hξ x)) (J₀ := {0}) (by decide) (x₀ := x₀)
    (fun T b₁ b₂ b₃ => by
      change subsetExponent (triple a) (tripleDrift a (frameShift e x₀)) T < 0
      obtain ⟨i, rfl | rfl⟩ := triple_sets T b₁ b₂
      · have hi : i ≠ 0 := fun h' => b₃ (by rw [h'])
        rw [exponent_triple_single]
        linarith [le_abs_self (2 * ⟪frameShift e x₀, triple a i⟫), h i hi]
      · rw [exponent_triple_compl ha (hξ x₀)]
        by_cases hi : i = 0
        · subst hi
          linarith
        · linarith [neg_abs_le (2 * ⟪frameShift e x₀, triple a i⟫), h i hi])
    ((exponent_triple_single a _ 0).trans h0)
  refine ⟨G, hG, h1.mono fun x hx => ?_⟩
  obtain ⟨h2, h3, h4⟩ := hx
  have hexp : subsetExponent (triple a) ((1 / 2 : ℝ) • a 0 + frameShift e x) {0} =
      tripleExcess a 0 + 2 * ⟪frameShift e x, triple a 0⟫ := exponent_triple_single a _ 0
  rw [hexp] at h3 h4
  refine ⟨fun hx => ⟨fun T b₁ b₂ => ?_, h3 hx⟩, fun hx => ?_⟩
  · by_cases h' : T = {0}
    · rw [h', exponent_triple_single]
      exact hx
    · exact h2 T b₁ b₂ h'
  · obtain ⟨⟨⟨-, s₁⟩, c₂, -⟩, h5⟩ := h4 hx
    rw [h5]
    have e₁ : (fun i : Fin 2 => triple a (lastEquiv (.inl i))) = ![a 2, a 3] := by
      funext i
      fin_cases i <;> rfl
    have e₂ : (fun j : Fin 1 => triple a (lastEquiv (.inr j))) = fun _ => a 1 := rfl
    have e₃ : (1 / 2 : ℝ) • a 0 + frameShift e x + ∑ j : Fin 1, triple a (lastEquiv (.inr j)) =
        pairDrift (a 2) (a 3) (frameShift e x + (1 / 2 : ℝ) • a 1) := by
      rw [e₂, Fin.sum_univ_one, pairDrift, pair_sum ha]
      module
    rw [e₁, e₃] at s₁ ⊢
    rw [e₂] at c₂ ⊢
    rw [subsetExponent_single] at c₂
    have h6 : ⟪frameShift e x + (1 / 2 : ℝ) • a 1, a 2 + a 3⟫ = 0 := by
      have h7 : ‖a 1‖ ^ 2 + ⟪a 0, a 1⟫ + 2 * ⟪frameShift e x, a 1⟫ = 0 := hx
      rw [pair_sum ha, inner_neg_right, inner_add_left, inner_add_right, inner_add_right, hξ,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_comm (a 0) (a 1)]
      linarith
    rw [blockDensity_pair hr hk hm h6 s₁, blockDensity_single (ha0 1) c₂, mul_comm]

/-- **The pole at the wall of the first label**, for displacements against its direction. -/
theorem exists_first_wall_neg (hr : PlanarRecordLimit) (hk : PlanarKernelLimit)
    (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0) (hm : 0 < gramMinor (a 2) (a 3))
    (he : Orthonormal ℝ e) (hperp : ∀ k, ⟪e k, a 0⟫ = 0) {x₀ : ℝ × ℝ}
    (h0 : tripleExcess a 0 - 2 * ⟪frameShift e x₀, triple a 0⟫ = 0)
    (hneg : tripleExcess a 0 < 0)
    (h : ∀ i ≠ 0, |2 * ⟪frameShift e x₀, triple a i⟫| < -tripleExcess a i) :
    ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (x₀.1, x₀.2) ∧ ∀ᶠ x : ℝ × ℝ in 𝓝 x₀,
      (tripleExcess a 0 - 2 * ⟪frameShift e x, triple a 0⟫ < 0 →
        IsStrict (triple a) (tripleDrift a (frameShift e x)) ∧ G (x.1, x.2) =
        (((1 - Real.exp (tripleExcess a 0 - 2 * ⟪frameShift e x, triple a 0⟫)) *
          blockDensity 0 (triple a) (tripleDrift a (frameShift e x)) : ℝ) : ℂ)) ∧
      (tripleExcess a 0 - 2 * ⟪frameShift e x, triple a 0⟫ = 0 → G (x.1, x.2) =
        ((‖a 1‖ ^ 2 * pairLimit (a 2) (a 3) (-frameShift e x + (1 / 2 : ℝ) • a 1) : ℝ) : ℂ)) := by
  have hξ := frameShift_perp hperp
  obtain ⟨G, hG, h1⟩ := exists_wall_series_of firstEquiv (0 : Fin 3) (0 : Fin 1) (0 : Fin 2)
    (b := triple a) (fun j => ha0 _) ((1 / 2 : ℝ) • a 0) he
    (fun x => exponent_triple_univ ha (hξ x)) (J₀ := {0}ᶜ) (by decide) (x₀ := x₀)
    (fun T b₁ b₂ b₃ => by
      change subsetExponent (triple a) (tripleDrift a (frameShift e x₀)) T < 0
      obtain ⟨i, rfl | rfl⟩ := triple_sets T b₁ b₂
      · rw [exponent_triple_single]
        by_cases hi : i = 0
        · subst hi
          linarith
        · linarith [le_abs_self (2 * ⟪frameShift e x₀, triple a i⟫), h i hi]
      · have hi : i ≠ 0 := fun h' => b₃ (by rw [h'])
        rw [exponent_triple_compl ha (hξ x₀)]
        linarith [neg_abs_le (2 * ⟪frameShift e x₀, triple a i⟫), h i hi])
    ((exponent_triple_compl ha (hξ x₀) 0).trans h0)
  refine ⟨G, hG, h1.mono fun x hx => ?_⟩
  obtain ⟨h2, h3, h4⟩ := hx
  have hexp : subsetExponent (triple a) ((1 / 2 : ℝ) • a 0 + frameShift e x) {0}ᶜ =
      tripleExcess a 0 - 2 * ⟪frameShift e x, triple a 0⟫ := exponent_triple_compl ha (hξ x) 0
  rw [hexp] at h3 h4
  refine ⟨fun hx => ⟨fun T b₁ b₂ => ?_, h3 hx⟩, fun hx => ?_⟩
  · by_cases h' : T = {0}ᶜ
    · rw [h', exponent_triple_compl ha (hξ x)]
      exact hx
    · exact h2 T b₁ b₂ h'
  · obtain ⟨⟨⟨c₁, -⟩, -, s₂⟩, h5⟩ := h4 hx
    rw [h5]
    have e₁ : (fun j : Fin 2 => triple a (firstEquiv (.inr j))) = ![a 2, a 3] := by
      funext i
      fin_cases i <;> rfl
    have e₂ : (fun i : Fin 1 => triple a (firstEquiv (.inl i))) = fun _ => a 1 := rfl
    have e₃ : (1 / 2 : ℝ) • a 0 + frameShift e x =
        pairDrift (a 2) (a 3) (-(-frameShift e x + (1 / 2 : ℝ) • a 1)) := by
      rw [pairDrift, pair_sum ha]
      module
    rw [e₂, subsetExponent_single] at c₁
    rw [e₁, e₃] at s₂
    have h6 : ⟪-(-frameShift e x + (1 / 2 : ℝ) • a 1), a 2 + a 3⟫ = 0 := by
      have h7 : ‖a 1‖ ^ 2 + ⟪a 0, a 1⟫ - 2 * ⟪frameShift e x, a 1⟫ = 0 := hx
      rw [pair_sum ha, inner_neg_neg, inner_add_left, inner_add_right, inner_add_right,
        inner_neg_left, inner_neg_left, hξ, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm (a 0) (a 1)]
      linarith
    have h7 : blockDensity (0 : Fin 2) (fun j : Fin 2 => triple a (firstEquiv (.inr j)))
        ((1 / 2 : ℝ) • a 0 + frameShift e x) =
          pairLimit (a 2) (a 3) (-frameShift e x + (1 / 2 : ℝ) • a 1) := by
      rw [e₁, e₃, blockDensity_pair hr hk hm h6 s₂, pairLimit_neg]
    rw [h7, e₂, blockDensity_single (ha0 1) c₁]

end HearingTetrahedra.LowContactFormula
