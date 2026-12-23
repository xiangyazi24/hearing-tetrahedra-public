import HearingTetrahedra.BridgeGerm.ExponentTaylor

/-!
# Lattice sums with small exponents

A lattice sum over a growing box of a Gaussian, times the expectation of the exponential of a small
exponent, has an expansion in the mesh on every dyadic range, with constants of moderate growth.
-/

noncomputable section

open Filter MeasureTheory MvPolynomial Module
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Coordinates in an orthonormal basis. -/
def coords (z : V) (c : Fin (finrank ℝ V)) : ℝ := ⟪stdOrthonormalBasis ℝ V c, z⟫

/-- The sum of the squares of the coordinates. -/
theorem sum_sq_coords (z : V) : ∑ c, coords z c ^ 2 = ‖z‖ ^ 2 := by
  rw [← (stdOrthonormalBasis ℝ V).sum_sq_norm_inner_right z]
  exact Finset.sum_congr rfl fun c _ => by rw [coords, Real.norm_eq_abs, sq_abs]

/-- The polynomial of a coordinate of a combination of directions. -/
def coordPoly (b : Fin d → V) (c : Fin (finrank ℝ V)) : MvPolynomial (Fin d) ℝ :=
  ∑ i, C (coords (b i) c) * X i

/-- The polynomial of a monomial of a combination of directions. -/
def monPoly (b : Fin d → V) : MonIndex (finrank ℝ V) → MvPolynomial (Fin d) ℝ
  | none => 1
  | some none => ∑ c, coordPoly b c ^ 2
  | some (some c) => coordPoly b c

/-- Values of the coordinate polynomials. -/
theorem eval_coordPoly (b : Fin d → V) (c : Fin (finrank ℝ V)) (y : Fin d → ℝ) :
    eval y (coordPoly b c) = coords (∑ i, y i • b i) c := by
  rw [coordPoly, map_sum, coords, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, eval_C, eval_X, real_inner_smul_right, mul_comm]
  rfl

/-- Values of the monomial polynomials. -/
theorem eval_monPoly (b : Fin d → V) (A : MonIndex (finrank ℝ V)) (y : Fin d → ℝ) :
    eval y (monPoly b A) = mon (coords (∑ i, y i • b i)) A := by
  match A with
  | none => simp [monPoly, mon]
  | some none => simp only [monPoly, mon, map_sum, map_pow, eval_coordPoly]
  | some (some c) => exact eval_coordPoly b c y

/-- The growth function on a box. -/
theorem growth_coords_le (b : Fin d → V) {y : Fin d → ℝ} {L : ℝ}
    (hy : ∀ i, |y i| ≤ L) : growth (coords (∑ i, y i • b i)) ≤ 1 + (L * ∑ i, ‖b i‖) ^ 2 := by
  rw [growth, sum_sq_coords]
  refine add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hy i) (norm_nonneg _)

/-- A moderate function times the mesh is eventually small. -/
theorem Moderate.eventually_mesh_le {Λ : ℕ → ℝ} (h : Moderate Λ) (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀, ∀ m ≥ m₀, ∀ N, InBlock J m N → |Λ m| * mesh N ≤ ε := by
  obtain ⟨C, hC, h1⟩ := h.exists_mul_pow_le dyadicRoot_pos.le dyadicRoot_lt_one
  have h2 : Tendsto (fun m : ℕ => C * dyadicRoot ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one dyadicRoot_pos.le
      dyadicRoot_lt_one).const_mul C
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (h2.eventually_le_const hε)
  refine ⟨m₀, fun m hm N hN => ?_⟩
  have h3 := pow_nonneg dyadicRoot_pos.le m
  calc |Λ m| * mesh N ≤ |Λ m| * dyadicRoot ^ (2 * m) :=
        mul_le_mul_of_nonneg_left (mesh_le_dyadicRoot hN.1) (abs_nonneg _)
    _ = |Λ m| * dyadicRoot ^ m * dyadicRoot ^ m := by
        rw [two_mul, pow_add]
        ring
    _ ≤ C * dyadicRoot ^ m := mul_le_mul_of_nonneg_right (h1 m) h3
    _ ≤ ε := hm₀ m hm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Scalar coefficients of a small exponent on a dyadic range: each has an expansion, and each is at most
a multiple of the mesh. -/
structure SmallCoefficients (J m : ℕ) (Λ : ℝ) (D : ℕ) where
  /-- The coefficients. -/
  coeff : MonIndex D × MonIndex D → ℕ → ℝ
  /-- The coefficients have expansions. -/
  approx : ∀ P, BlockApprox J m Λ (coeff P)
  /-- The coefficients are small. -/
  small : ∀ P N, InBlock J m N → |coeff P N| ≤ Λ * mesh N

/-- The summand at one lattice point. -/
def exponentTerm {D : ℕ} {C : ℝ} (W : WeightData μ D C) (X : MonIndex D × MonIndex D → ℝ)
    (v : Fin D → ℝ) : ℝ := ∫ ω, W.weight ω * Real.exp (smallExponent X (W.vec ω) v) ∂μ

/-- **Expansion of lattice sums with small exponents.** -/
theorem exists_blockApprox_exponent {b : Fin d → V} (hb : LinearIndependent ℝ b)
    (H : Finset (Fin d)) (J : ℕ) {Λ : ℕ → ℝ} (hΛ : Moderate Λ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ (Λ' : ℕ → ℝ) (m₀ : ℕ), Moderate Λ' ∧ ∀ m ≥ m₀, ∀ (W : WeightData μ (finrank ℝ V) C)
      (X : SmallCoefficients J m (Λ m) (finrank ℝ V)) (B : BoxData H J m),
        BlockApprox J m (Λ' m) fun N => mesh N ^ d * ∑ g ∈ B.points N,
          Real.exp (-‖∑ i, B.point N g i • b i‖ ^ 2) *
            exponentTerm W (fun P => X.coeff P N) (coords (∑ i, B.point N g i • b i)) := by
  classical
  let κ := MonIndex (finrank ℝ V) × MonIndex (finrank ℝ V)
  let n : ℝ := Fintype.card κ
  let M : ℕ → ℝ := fun m => n * Λ m * (1 + ((m : ℝ) * ∑ i, ‖b i‖) ^ 2)
  have hM : Moderate M := ((moderate_const n).mul hΛ).mul
    ((moderate_const 1).add ((moderate_id.mul (moderate_const _)).pow 2))
  obtain ⟨m₀, hm₀⟩ := hM.eventually_mesh_le J (by norm_num : (0 : ℝ) < 1 / 12)
  choose L hL0 hL using exists_blockApprox_lattice hb H J
  let q (r : ℕ) (h : Fin r → κ) : MvPolynomial (Fin d) ℝ := ∏ k, monPoly b (h k).2
  let c (r : ℕ) : ℝ := r.factorial * 6 ^ r * Real.exp (1 / 6) * C
  let Λ₁ : ℕ → ℝ := fun m => ∑ r ∈ Finset.range (J + 1), ∑ h : Fin r → κ,
    c r * ((J + 2) ^ 2 * (((J + 2) ^ 2 * Λ m) ^ r * L (q r h)))
  let Λ₂ : ℕ → ℝ := fun m => M m ^ (J + 1) * taylorConst J * C * ((J + 2) * L 1)
  have hΛ₁ : Moderate Λ₁ := moderate_sum _ fun r _ => moderate_sum _ fun h _ =>
    (moderate_const _).mul ((moderate_const _).mul
      ((((moderate_const _).mul hΛ).pow r).mul (moderate_const _)))
  have hΛ₂ : Moderate Λ₂ :=
    (((hM.pow (J + 1)).mul (moderate_const _)).mul (moderate_const _)).mul (moderate_const _)
  refine ⟨fun m => Λ₁ m + Λ₂ m, m₀, hΛ₁.add hΛ₂, fun m hm W X B => ?_⟩
  have hΛm : 0 ≤ Λ m := (X.approx (none, none)).nonneg
  have hMm : 0 ≤ M m := by positivity
  have hT0 : 0 ≤ taylorConst J := by unfold taylorConst; positivity
  let z (N : ℕ) (g : Fin d → ℤ) : V := ∑ i, B.point N g i • b i
  -- the main part
  have hmain : BlockApprox J m (Λ₁ m) fun N => mesh N ^ d * ∑ g ∈ B.points N,
      Real.exp (-‖z N g‖ ^ 2) * ∫ ω, W.weight ω *
        taylorSum J (smallExponent (fun P => X.coeff P N) (W.vec ω) (coords (z N g))) ∂μ := by
    have h1 (r : ℕ) (h : Fin r → κ) : BlockApprox J m
        (c r * ((J + 2) ^ 2 * (((J + 2) ^ 2 * Λ m) ^ r * L (q r h)))) fun N =>
          (r.factorial : ℝ)⁻¹ * W.moment (fun k => (h k).1) * ((∏ k, X.coeff (h k) N) *
            (mesh N ^ d * ∑ g ∈ B.points N, polyGauss b (q r h) (B.point N g))) := by
      have h2 := ((blockApprox_prod fun k => X.approx (h k)).mul (hL (q r h) m B)).const_mul
        ((r.factorial : ℝ)⁻¹ * W.moment fun k => (h k).1)
      refine h2.mono (mul_le_mul_of_nonneg_right ?_ (by have := hL0 (q r h); positivity))
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ ?_)).trans
        (W.integrable_moment _).2
      exact_mod_cast Nat.succ_le_of_lt r.factorial_pos
    refine (blockApprox_sum _ fun r _ => blockApprox_sum _ fun h _ => h1 r h).congr fun N _ => ?_
    simp only [(W.integral_taylorSum J _ _).2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => ?_
    simp only [polyGauss, q, map_prod, eval_monPoly, z]
    ring
  refine hmain.of_close (by have := hL0 1; positivity) fun N hN => ?_
  -- the remainder
  have hx := mesh_nonneg N
  have hηle : M m * mesh N ≤ 1 / 12 := by
    have := hm₀ m hm N hN
    rwa [abs_of_nonneg hMm] at this
  have hrem (g) (hg : g ∈ B.points N) :
      |exponentTerm W (fun P => X.coeff P N) (coords (z N g)) - ∫ ω, W.weight ω *
        taylorSum J (smallExponent (fun P => X.coeff P N) (W.vec ω) (coords (z N g))) ∂μ| ≤
          (M m * mesh N) ^ (J + 1) * taylorConst J * C := by
    refine W.abs_integral_exp_sub_le J (by positivity) hηle fun ξ => ?_
    refine (abs_smallExponent_le (fun P => X.small P N hN) ξ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_growth ξ))
    have h2 := growth_coords_le b (B.le_box N hN g hg)
    calc n * (Λ m * mesh N) * growth (coords (z N g)) ≤
          n * (Λ m * mesh N) * (1 + ((m : ℝ) * ∑ i, ‖b i‖) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = M m * mesh N := by
          simp only [M]
          ring
  have hone := (hL 1 m B).abs_le hN
  have hpoly (g : Fin d → ℤ) : polyGauss b 1 (B.point N g) = Real.exp (-‖z N g‖ ^ 2) := by
    simp [polyGauss, z]
  simp only [hpoly] at hone
  rw [abs_of_nonneg (by positivity)] at hone
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (pow_nonneg hx d)]
  calc _ ≤ mesh N ^ d * ∑ g ∈ B.points N, Real.exp (-‖z N g‖ ^ 2) *
        ((M m * mesh N) ^ (J + 1) * taylorConst J * C) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun g hg => ?_)) (pow_nonneg hx d)
        rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hrem g hg) (Real.exp_pos _).le
    _ = (mesh N ^ d * ∑ g ∈ B.points N, Real.exp (-‖z N g‖ ^ 2)) *
        ((M m * mesh N) ^ (J + 1) * taylorConst J * C) := by
        rw [← Finset.sum_mul, ← mul_assoc (mesh N ^ d)]
    _ ≤ (J + 2) * L 1 * ((M m * mesh N) ^ (J + 1) * taylorConst J * C) :=
        mul_le_mul_of_nonneg_right hone (by positivity)
    _ = _ := by
        simp only [Λ₂]
        rw [mul_pow]
        ring

end HearingTetrahedra.BridgeGerm
