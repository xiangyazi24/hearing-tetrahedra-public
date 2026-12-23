import HearingTetrahedra.InsertionGerm.ReflectedLattice

/-!
# Parity of lattice sums with small exponents

If the coefficients of a small exponent have the parity of the monomials in the displacement which
they multiply, then the sum over a region and its reflection has the parity of the sign.
-/

noncomputable section

open Finset MeasureTheory Module MvPolynomial
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm

/-- The parity of a monomial. -/
def monParity {D : ℕ} : MonIndex D → ℕ
  | some (some _) => 1
  | _ => 0

/-- Monomials at the negative vector. -/
theorem mon_neg {D : ℕ} (v : Fin D → ℝ) (A : MonIndex D) :
    mon (fun c => -v c) A = (-1) ^ monParity A * mon v A := by
  match A with
  | none => simp [mon, monParity]
  | some none => simp [mon, monParity]
  | some (some c) => simp [mon, monParity]

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Values of products of the monomial polynomials at the negative point. -/
theorem eval_prod_monPoly_neg (b : Fin d → V) {r : ℕ} (A : Fin r → MonIndex (finrank ℝ V))
    (y : Fin d → ℝ) : eval (fun i => -y i) (∏ k, monPoly b (A k)) =
      (-1) ^ (∑ k, monParity (A k)) * eval y (∏ k, monPoly b (A k)) := by
  rw [map_prod, map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [eval_monPoly, eval_monPoly, ← mon_neg]
  congr 1
  funext c
  simp only [coords, neg_smul, Finset.sum_neg_distrib, inner_neg_right]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The summand at a point: the Gaussian times the average of the exponential. -/
def latticeSummand {C : ℝ} (b : Fin d → V) (W : WeightData μ (finrank ℝ V) C)
    (X : MonIndex (finrank ℝ V) × MonIndex (finrank ℝ V) → ℝ) (y : Fin d → ℝ) : ℝ :=
  Real.exp (-‖∑ i, y i • b i‖ ^ 2) * exponentTerm W X (coords (∑ i, y i • b i))

/-- **Parity of lattice sums with small exponents.** -/
theorem exists_parityApprox_exponent {b : Fin d → V} (hb : LinearIndependent ℝ b)
    (H : Finset (Fin d)) (J : ℕ) {Λ : ℕ → ℝ} (hΛ : Moderate Λ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ (Λ' : ℕ → ℝ) (m₀ : ℕ), Moderate Λ' ∧ ∀ m ≥ m₀, ∀ (W : WeightData μ (finrank ℝ V) C)
      (X : SmallCoefficients J m (Λ m) (finrank ℝ V)),
        (∀ P, ParityApprox (monParity P.2) J m (Λ m) (X.coeff P)) → ∀ (δ : ℕ) (s : ℕ → Fin d → ℝ),
          (∀ N, s N ∈ Set.Icc (0 : Fin d → ℝ) 1) → (∀ N, ∀ i ∈ H, s N i = 0) →
            ParityApprox δ J m (Λ' m) fun N =>
              boxPair δ H (mesh N) (s N) m (latticeSummand b W fun P => X.coeff P N) := by
  classical
  let κ := MonIndex (finrank ℝ V) × MonIndex (finrank ℝ V)
  let n : ℝ := Fintype.card κ
  let M : ℕ → ℝ := fun m => n * Λ m * (1 + ((m : ℝ) * ∑ i, ‖b i‖) ^ 2)
  have hM : Moderate M := ((moderate_const n).mul hΛ).mul
    ((moderate_const 1).add ((moderate_id.mul (moderate_const _)).pow 2))
  obtain ⟨m₀, hm₀⟩ := hM.eventually_mesh_le J (by norm_num : (0 : ℝ) < 1 / 12)
  let q (r : ℕ) (h : Fin r → κ) : MvPolynomial (Fin d) ℝ := ∏ k, monPoly b (h k).2
  choose L hL0 hL using fun (r : ℕ) (h : Fin r → κ) => exists_parityApprox_lattice hb H J (q r h)
    (∑ k, monParity (h k).2) (eval_prod_monPoly_neg b fun k => (h k).2)
  obtain ⟨L₁, hL₁, hone⟩ := exists_parityApprox_lattice hb H J 1 0 (by simp)
  let c (r : ℕ) : ℝ := r.factorial * 6 ^ r * Real.exp (1 / 6) * C
  let Λ₁ : ℕ → ℝ := fun m => ∑ r ∈ Finset.range (J + 1), ∑ h : Fin r → κ,
    c r * ((J + 2) ^ 2 * (((J + 2) ^ 2 * Λ m) ^ r * L r h))
  let Λ₂ : ℕ → ℝ := fun m => M m ^ (J + 1) * taylorConst J * C * ((J + 2) * L₁)
  have hΛ₁ : Moderate Λ₁ := moderate_sum _ fun r _ => moderate_sum _ fun h _ =>
    (moderate_const _).mul ((moderate_const _).mul
      ((((moderate_const _).mul hΛ).pow r).mul (moderate_const _)))
  have hΛ₂ : Moderate Λ₂ :=
    (((hM.pow (J + 1)).mul (moderate_const _)).mul (moderate_const _)).mul (moderate_const _)
  refine ⟨fun m => Λ₁ m + Λ₂ m, m₀, hΛ₁.add hΛ₂, fun m hm W X hXp δ s hs hs0 => ?_⟩
  have hΛm : 0 ≤ Λ m := (X.approx (none, none)).nonneg
  have hMm : 0 ≤ M m := by positivity
  have hT0 : 0 ≤ taylorConst J := by unfold taylorConst; positivity
  let T (N : ℕ) (y : Fin d → ℝ) : ℝ := Real.exp (-‖∑ i, y i • b i‖ ^ 2) * ∫ ω, W.weight ω *
    taylorSum J (smallExponent (fun P => X.coeff P N) (W.vec ω) (coords (∑ i, y i • b i))) ∂μ
  -- the main part
  have hmain : ParityApprox δ J m (Λ₁ m) fun N => boxPair δ H (mesh N) (s N) m (T N) := by
    have h1 (r : ℕ) (h : Fin r → κ) : ParityApprox δ J m
        (c r * ((J + 2) ^ 2 * (((J + 2) ^ 2 * Λ m) ^ r * L r h))) fun N =>
          (r.factorial : ℝ)⁻¹ * W.moment (fun k => (h k).1) * ((∏ k, X.coeff (h k) N) *
            boxPair δ H (mesh N) (s N) m (polyGauss b (q r h))) := by
      have h2 := ((parityApprox_prod fun k => hXp (h k)).mul (hL r h δ m s hs hs0)).const_mul
        ((r.factorial : ℝ)⁻¹ * W.moment fun k => (h k).1)
      refine (h2.mono (mul_le_mul_of_nonneg_right ?_
        (by have := hL0 r h; positivity))).of_even ?_
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ ?_)).trans
          (W.integrable_moment _).2
        exact_mod_cast Nat.succ_le_of_lt r.factorial_pos
      · rw [Nat.even_iff]
        omega
    refine (parityApprox_sum _ fun r _ => parityApprox_sum _ fun h _ => h1 r h).congr
      fun N _ => ?_
    have h3 : T N = fun y => ∑ r ∈ Finset.range (J + 1), 1 * ∑ h : Fin r → κ,
        ((r.factorial : ℝ)⁻¹ * W.moment (fun k => (h k).1) * ∏ k, X.coeff (h k) N) *
          polyGauss b (q r h) y := by
      funext y
      simp only [T, (W.integral_taylorSum J _ _).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun h _ => ?_
      simp only [polyGauss, q, map_prod, eval_monPoly]
      ring
    rw [h3, boxPair_sum _ δ H _ _ _ (fun _ => 1)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [one_mul, boxPair_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  refine hmain.of_close (by positivity) fun N hN => ?_
  -- the remainder
  have hx := mesh_nonneg N
  have hx0 : 0 < mesh N := mesh_pos ((pow_pos two_pos m).trans_le hN.1)
  have hηle : M m * mesh N ≤ 1 / 12 := by
    have := hm₀ m hm N hN
    rwa [abs_of_nonneg hMm] at this
  have hrem (y : Fin d → ℝ) (hy : ∀ i, |y i| ≤ m) :
      |latticeSummand b W (fun P => X.coeff P N) y - T N y| ≤
        (M m * mesh N) ^ (J + 1) * taylorConst J * C * polyGauss b 1 y := by
    have h1 := W.abs_integral_exp_sub_le J (X := fun P => X.coeff P N)
      (v := coords (∑ i, y i • b i)) (by positivity) hηle fun ξ => by
        refine (abs_smallExponent_le (fun P => X.small P N hN) ξ _).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_growth ξ))
        have h2 := growth_coords_le b hy
        calc n * (Λ m * mesh N) * growth (coords (∑ i, y i • b i)) ≤
              n * (Λ m * mesh N) * (1 + ((m : ℝ) * ∑ i, ‖b i‖) ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = M m * mesh N := by
              simp only [M]
              ring
    have h2 : polyGauss b 1 y = Real.exp (-‖∑ i, y i • b i‖ ^ 2) := by simp [polyGauss]
    simp only [T]
    rw [latticeSummand, exponentTerm, h2, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hbound := (hone 0 m s hs hs0).blockApprox.abs_le hN
  rw [← boxPair_sub]
  calc _ ≤ (M m * mesh N) ^ (J + 1) * taylorConst J * C *
        boxPair 0 H (mesh N) (s N) m (polyGauss b 1) := abs_boxPair_le hx0 hrem
    _ ≤ (M m * mesh N) ^ (J + 1) * taylorConst J * C * ((J + 2) * L₁) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbound) (by positivity)
    _ = _ := by
        simp only [Λ₂]
        rw [mul_pow]
        ring

end HearingTetrahedra.InsertionGerm
