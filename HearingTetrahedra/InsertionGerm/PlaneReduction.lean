import HearingTetrahedra.InsertionGerm.FullLineSum
import HearingTetrahedra.InsertionGerm.GaussianAverage

/-!
# Summation over the gaps along full lines

The sum of the amplitude over a complete lattice of codimension one is the integral over the
hyperplane.  What remains is the average of one-dimensional Gaussians in the normal direction.
-/

noncomputable section

open Finset MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I] {d : ℕ}

/-- Decomposition of a vector along independent directions and a common normal. -/
theorem exists_normal_split {b : Fin d → V} (hb : LinearIndependent ℝ b)
    (hdim : finrank ℝ V = d + 1) {e : V} (he : ‖e‖ = 1) (hbe : ∀ i, ⟪b i, e⟫ = 0) :
    ∃ (Y : V → Fin d → ℝ) (A : ℝ), 0 ≤ A ∧ ∀ v, v = ∑ i, Y v i • b i + ⟪v, e⟫ • e ∧
      ∀ i, |Y v i| ≤ A * ‖v‖ := by
  classical
  let f : Fin (d + 1) → V := Fin.cons e b
  have hf : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ] at hg
    simp only [f, Fin.cons_zero, Fin.cons_succ] at hg
    have h1 : g 0 = 0 := by
      have h2 := congrArg (fun v => ⟪v, e⟫) hg
      simp only [inner_add_left, sum_inner, real_inner_smul_left, hbe, mul_zero,
        Finset.sum_const_zero, add_zero, inner_zero_left, real_inner_self_eq_norm_sq, he] at h2
      simpa using h2
    rw [h1, zero_smul, zero_add] at hg
    have h3 := Fintype.linearIndependent_iff.mp hb _ hg
    exact fun i => Fin.cases h1 h3 i
  let B : Basis (Fin (d + 1)) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank hf (by rw [Fintype.card_fin, hdim])
  have hB (i) : B i = f i := by simp [B]
  let Y : V → Fin d → ℝ := fun v i => B.repr v i.succ
  let T (i : Fin d) : V →L[ℝ] ℝ := (B.coord i.succ).toContinuousLinearMap
  refine ⟨Y, ∑ i, ‖T i‖, Finset.sum_nonneg fun i _ => norm_nonneg _, fun v => ?_⟩
  have h1 : v = B.repr v 0 • e + ∑ i, Y v i • b i := by
    conv_lhs => rw [← B.sum_repr v]
    rw [Fin.sum_univ_succ]
    simp [hB, f, Y]
  have h2 : ⟪v, e⟫ = B.repr v 0 := by
    conv_lhs => rw [h1]
    simp only [inner_add_left, sum_inner, real_inner_smul_left, hbe, mul_zero,
      Finset.sum_const_zero, add_zero, real_inner_self_eq_norm_sq, he]
    norm_num
  constructor
  · rw [h2, add_comm]
    exact h1
  · intro i
    have h3 : Y v i = T i v := rfl
    rw [h3, ← Real.norm_eq_abs]
    refine ((T i).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    exact Finset.single_le_sum (f := fun i => ‖T i‖) (fun _ _ => norm_nonneg _) (mem_univ i)

omit [FiniteDimensional ℝ V] in
/-- The square of the norm splits along the normal. -/
theorem norm_sq_normal_split {b : Fin d → V} {e : V} (he : ‖e‖ = 1) (hbe : ∀ i, ⟪b i, e⟫ = 0)
    (y : Fin d → ℝ) (u : ℝ) : ‖∑ i, y i • b i + u • e‖ ^ 2 = ‖∑ i, y i • b i‖ ^ 2 + u ^ 2 := by
  have h : ∑ i, ⟪y i • b i, e⟫ = 0 := Finset.sum_eq_zero fun i _ => by
    rw [real_inner_smul_left, hbe, mul_zero]
  rw [norm_add_sq_real, real_inner_smul_right, sum_inner, norm_smul, he, mul_one,
    Real.norm_eq_abs, sq_abs, h]
  ring

/-- **Summation of one displaced Gaussian over the hyperplane.** -/
theorem exists_plane_sum {b : Fin d → V} (hb : LinearIndependent ℝ b)
    (hdim : finrank ℝ V = d + 1) {e : V} (he : ‖e‖ = 1) (hbe : ∀ i, ⟪b i, e⟫ = 0) (M : ℕ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∀ s ∈ Set.Icc (1 : ℝ) 2, ∀ (r : Fin d → ℝ) (m : ℝ) (G : Finset (Fin d → ℤ)) (v : V),
        0 ≤ m → (∀ h : Fin d → ℤ, (∀ i, |t * (h i + r i)| ≤ m) → h ∈ G) →
          |(s * t) ^ d * ∑ h ∈ G, Real.exp (-‖s • (∑ i, (t * (h i + r i)) • b i + v)‖ ^ 2) -
            planeMass b * Real.exp (-(s * ⟪v, e⟫) ^ 2)| ≤
              C * (t ^ M + Real.exp (-(c * m ^ 2)) *
                Real.exp (δ * ‖v‖ ^ 2 - (s * ⟪v, e⟫) ^ 2)) := by
  obtain ⟨Y, A, hA, hY⟩ := exists_normal_split hb hdim he hbe
  obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := exists_fullSum hb M
  obtain ⟨C₂, hC₂, h2⟩ := exists_fullSum_le hb
  let c := min c₁ (δ / (4 * A ^ 2 + 1))
  have hc : 0 < c := lt_min hc₁ (by positivity)
  have hcδ : c * (2 * A) ^ 2 ≤ δ := by
    calc c * (2 * A) ^ 2 ≤ δ / (4 * A ^ 2 + 1) * (4 * A ^ 2 + 1) :=
          mul_le_mul (min_le_right _ _) (by nlinarith) (by positivity) (by positivity)
      _ = δ := by field_simp
  refine ⟨C₁ * 2 ^ M + C₁ + C₂ + |planeMass b|, c / 2, by positivity, half_pos hc,
    fun t ht s hs r m G v hm hG => ?_⟩
  have hs0 : 0 < s := zero_lt_one.trans_le hs.1
  have ht0 := ht.1
  set x := s * t with hx
  have hxmem : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨by positivity, by nlinarith [hs.2, ht.2]⟩
  set u := s * ⟪v, e⟫ with hu
  let r' : Fin d → ℝ := fun i => r i + s * Y v i / x
  have hsplit (h : Fin d → ℤ) : ‖s • (∑ i, (t * (h i + r i)) • b i + v)‖ ^ 2 =
      ‖∑ i, (x * (h i + r' i)) • b i‖ ^ 2 + u ^ 2 := by
    rw [← norm_sq_normal_split he hbe]
    congr 2
    conv_lhs => rw [(hY v).1]
    rw [smul_add, smul_add, ← add_assoc, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    have hx0 : x ≠ 0 := hxmem.1.ne'
    simp only [r']
    field_simp
    rw [hx]
    ring
  have hsum : x ^ d * ∑ h ∈ G, Real.exp (-‖s • (∑ i, (t * (h i + r i)) • b i + v)‖ ^ 2) =
      (x ^ d * ∑ h ∈ G, Real.exp (-‖∑ i, (x * (h i + r' i)) • b i‖ ^ 2)) * Real.exp (-u ^ 2) := by
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hsplit, neg_add, Real.exp_add]
  rw [hsum, ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hyb (i : Fin d) : |s * Y v i| ≤ 2 * A * ‖v‖ := by
    rw [abs_mul, abs_of_pos hs0, mul_assoc]
    exact mul_le_mul hs.2 ((hY v).2 i) (abs_nonneg _) zero_le_two
  set S := x ^ d * ∑ h ∈ G, Real.exp (-‖∑ i, (x * (h i + r' i)) • b i‖ ^ 2) with hS
  have hS0 : 0 ≤ S := mul_nonneg (pow_nonneg hxmem.1.le _)
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hexp : Real.exp (-(c / 2 * m ^ 2)) * Real.exp (δ * ‖v‖ ^ 2 - u ^ 2) =
      Real.exp (δ * ‖v‖ ^ 2 - c / 2 * m ^ 2) * Real.exp (-u ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hu1 : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg u])
  have hv0 := norm_nonneg v
  have hmain : |S - planeMass b| ≤ C₁ * 2 ^ M * t ^ M +
      (C₁ + C₂ + |planeMass b|) * Real.exp (δ * ‖v‖ ^ 2 - c / 2 * m ^ 2) := by
    rcases le_total (2 * A * ‖v‖) m with hcase | hcase
    · have h3 := h1 x hxmem r' (m - 2 * A * ‖v‖) G (by linarith) fun h hh => hG h fun i => by
        have h4 := hh i
        have hx0 : x ≠ 0 := hxmem.1.ne'
        have h5 : x * (h i + r' i) = s * (t * (h i + r i)) + s * Y v i := by
          simp only [r']
          field_simp
          rw [hx]
          ring
        rw [h5] at h4
        have h6 : |s * (t * (h i + r i))| ≤ m := by
          have h7 := abs_sub_abs_le_abs_sub (s * (t * (h i + r i))) (-(s * Y v i))
          rw [sub_neg_eq_add, abs_neg] at h7
          linarith [hyb i]
        rw [abs_mul, abs_of_pos hs0] at h6
        exact (le_mul_of_one_le_left (abs_nonneg _) hs.1).trans h6
      refine h3.trans ?_
      rw [mul_add]
      have h8 : x ^ M ≤ 2 ^ M * t ^ M := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hxmem.1.le (mul_le_mul_of_nonneg_right hs.2 ht0.le) M
      have h9 : Real.exp (-(c₁ * (m - 2 * A * ‖v‖) ^ 2)) ≤
          Real.exp (δ * ‖v‖ ^ 2 - c / 2 * m ^ 2) := by
        rw [Real.exp_le_exp]
        have h10 : c * (m - 2 * A * ‖v‖) ^ 2 ≤ c₁ * (m - 2 * A * ‖v‖) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        have h11 : c * (2 * A) ^ 2 * ‖v‖ ^ 2 ≤ δ * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcδ (sq_nonneg _)
        nlinarith [mul_nonneg hc.le (sq_nonneg (m - 2 * (2 * A * ‖v‖)))]
      calc C₁ * x ^ M + C₁ * _ ≤ C₁ * (2 ^ M * t ^ M) +
            C₁ * Real.exp (δ * ‖v‖ ^ 2 - c / 2 * m ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left h8 hC₁) (mul_le_mul_of_nonneg_left h9 hC₁)
        _ ≤ C₁ * 2 ^ M * t ^ M +
            (C₁ + C₂ + |planeMass b|) * Real.exp (δ * ‖v‖ ^ 2 - c / 2 * m ^ 2) := by
            rw [← mul_assoc]
            have := (Real.exp_pos (δ * ‖v‖ ^ 2 - c / 2 * m ^ 2)).le
            gcongr
            linarith [abs_nonneg (planeMass b)]
    · have h3 : S ≤ C₂ := h2 x hxmem r' G
      have h4 : |S - planeMass b| ≤ C₂ + |planeMass b| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hS0]
        linarith
      have h5 : 1 ≤ Real.exp (δ * ‖v‖ ^ 2 - c / 2 * m ^ 2) := by
        refine Real.one_le_exp ?_
        have h6 : m ^ 2 ≤ (2 * A * ‖v‖) ^ 2 := pow_le_pow_left₀ hm hcase 2
        have h7 : c * m ^ 2 ≤ c * ((2 * A) ^ 2 * ‖v‖ ^ 2) := by
          rw [← mul_pow]
          exact mul_le_mul_of_nonneg_left h6 hc.le
        have h8 : c * (2 * A) ^ 2 * ‖v‖ ^ 2 ≤ δ * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcδ (sq_nonneg _)
        nlinarith [mul_nonneg hc.le (sq_nonneg m)]
      calc |S - planeMass b| ≤ (C₁ + C₂ + |planeMass b|) * 1 := by linarith
        _ ≤ (C₁ + C₂ + |planeMass b|) * Real.exp (δ * ‖v‖ ^ 2 - c / 2 * m ^ 2) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  refine (mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le).trans ?_
  rw [hexp, add_mul, mul_add]
  have h12 := (Real.exp_pos (-u ^ 2)).le
  have h13 := pow_nonneg ht0.le M
  refine add_le_add ?_ ?_
  · calc C₁ * 2 ^ M * t ^ M * Real.exp (-u ^ 2) ≤ C₁ * 2 ^ M * t ^ M :=
          mul_le_of_le_one_right (by positivity) hu1
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (planeMass b)]) h13
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ C₁ * 2 ^ M := by positivity
    linarith

end HearingTetrahedra.InsertionGerm
