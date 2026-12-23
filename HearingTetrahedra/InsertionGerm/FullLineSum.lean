import HearingTetrahedra.BridgeGerm.GoodGaps

/-!
# Gaussian sums over complete lattices

The normalized sum of a Gaussian over a complete shifted lattice agrees with the integral up to
every power of the mesh, uniformly in the shift.  A finite sum that contains all points of a box
has in addition a Gaussian tail.
-/

noncomputable section

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The integral of the Gaussian over all combinations of the directions. -/
def planeMass (b : Fin d → V) : ℝ := coneIntegral b ∅ 1

/-- The coefficients of positive index of a complete lattice sum vanish. -/
theorem latticeCoeff_succ_eq_zero {b : Fin d → V} (hb : LinearIndependent ℝ b) (j : ℕ)
    (p : MvPolynomial (Fin d) ℝ) (s : Fin d → ℝ) : latticeCoeff b ∅ (j + 1) p s = 0 := by
  rw [latticeCoeff, shiftAverage]
  simp [latticeCoeff_gaussDeriv hb (Finset.notMem_empty _)]

/-- The Gaussian as a weight with the constant polynomial. -/
theorem polyGauss_one (b : Fin d → V) (y : Fin d → ℝ) :
    polyGauss b 1 y = Real.exp (-‖∑ i, y i • b i‖ ^ 2) := by simp [polyGauss]

/-- The complete lattice sum agrees with the integral up to every power of the mesh. -/
theorem exists_latticeSum_full {b : Fin d → V} (hb : LinearIndependent ℝ b) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : Fin d → ℝ) 1,
      |latticeSum b ∅ x s 1 - planeMass b| ≤ C * x ^ M := by
  obtain ⟨C, hC, h⟩ := exists_latticeSum_expansion hb ∅ (M + 1) 1
  refine ⟨C, hC, fun x hx s hs => ?_⟩
  have h1 := h x hx s hs
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [latticeCoeff_succ_eq_zero hb, zero_mul], zero_add, pow_zero, mul_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.1.le hx.2 M.le_succ) hC)

/-- **Finite sums over a shifted lattice.** -/
theorem exists_fullSum {b : Fin d → V} (hb : LinearIndependent ℝ b) (M : ℕ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ (r : Fin d → ℝ) (L : ℝ)
      (G : Finset (Fin d → ℤ)), 0 ≤ L → (∀ h : Fin d → ℤ, (∀ i, |x * (h i + r i)| ≤ L) → h ∈ G) →
        |x ^ d * ∑ h ∈ G, Real.exp (-‖∑ i, (x * (h i + r i)) • b i‖ ^ 2) - planeMass b| ≤
          C * (x ^ M + Real.exp (-(c * L ^ 2))) := by
  classical
  obtain ⟨C₁, hC₁, h1⟩ := exists_latticeSum_full hb M
  obtain ⟨c, hc, h2⟩ := exists_finite_sum_error hb ∅
  obtain ⟨C₂, hC₂, h3⟩ := h2 1
  refine ⟨C₁ + C₂, c, by positivity, hc, fun x hx r L G hL hG => ?_⟩
  let s : Fin d → ℝ := fun i => Int.fract (r i)
  have hs : s ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  let e : (Fin d → ℤ) ↪ (Fin d → ℤ) := (Equiv.addRight fun i => ⌊r i⌋).toEmbedding
  have he (h : Fin d → ℤ) (i : Fin d) : ((e h i : ℤ) : ℝ) + s i = h i + r i := by
    simp only [e, s, Equiv.toEmbedding_apply, Equiv.coe_addRight, Pi.add_apply]
    push_cast
    linarith [Int.floor_add_fract (r i)]
  have h4 := h3 x hx s hs L (G.map e) hL (fun g _ i hi => absurd hi (Finset.notMem_empty i))
    fun g _ hg => by
      refine Finset.mem_map.mpr ⟨fun i => g i - ⌊r i⌋, hG _ fun i => ?_, ?_⟩
      · have h5 := hg i
        have h6 : ((g i - ⌊r i⌋ : ℤ) : ℝ) + r i = g i + s i := by
          simp only [s]
          push_cast
          linarith [Int.floor_add_fract (r i)]
        rwa [h6]
      · funext i
        simp [e]
  rw [Finset.sum_map] at h4
  simp only [polyGauss_one, he] at h4
  have h5 := h1 x hx s hs
  refine (abs_sub_le _ (latticeSum b ∅ x s 1) _).trans ((add_le_add h4 h5).trans ?_)
  have h6 := pow_nonneg hx.1.le M
  have h7 := (Real.exp_pos (-(c * L ^ 2))).le
  nlinarith [mul_nonneg hC₁ h7, mul_nonneg hC₂ h6]

/-- Finite sums over a shifted lattice are bounded. -/
theorem exists_fullSum_le {b : Fin d → V} (hb : LinearIndependent ℝ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ (r : Fin d → ℝ) (G : Finset (Fin d → ℤ)),
      x ^ d * ∑ h ∈ G, Real.exp (-‖∑ i, (x * (h i + r i)) • b i‖ ^ 2) ≤ C := by
  classical
  obtain ⟨C, c, hC, hc, h⟩ := exists_fullSum hb 0
  refine ⟨C * 2 + |planeMass b|, by positivity, fun x hx r G => ?_⟩
  let G' := G ∪ boxPoints x r 0 ∅
  have h1 := h x hx r 0 G' le_rfl fun g hg => Finset.mem_union_right _
    ((mem_boxPoints hx.1 r 0 ∅ g).mpr ⟨hg, fun i hi => absurd hi (Finset.notMem_empty i)⟩)
  have h2 : x ^ d * ∑ h ∈ G, Real.exp (-‖∑ i, (x * (h i + r i)) • b i‖ ^ 2) ≤
      x ^ d * ∑ h ∈ G', Real.exp (-‖∑ i, (x * (h i + r i)) • b i‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun _ _ _ => (Real.exp_pos _).le) (pow_nonneg hx.1.le d)
  have h3 := (abs_le.mp h1).2
  have h4 := le_abs_self (planeMass b)
  simp only [pow_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
    Real.exp_zero] at h3
  linarith

end HearingTetrahedra.InsertionGerm
