import HearingTetrahedra.BridgeGerm.ConfigExpansion
import HearingTetrahedra.FourContactZero.EvenApprox

/-!
# Full lattice sums of one configuration

Over a complete shifted lattice the first Taylor term of the amplitude of a short path is odd and the first
correction of the lattice sum of a Gaussian vanishes.  The sum of the values of one configuration is
therefore a constant up to an error of the order of the square of the mesh, on every dyadic range.
-/

noncomputable section

open Filter Finset MeasureTheory Module MvPolynomial
open scoped RealInnerProductSpace

namespace HearingTetrahedra.FourContactZero

open BridgeGerm BridgeLaw

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Gaussian integral of an odd polynomial over the full space vanishes. -/
theorem coneIntegral_full_odd (b : Fin d → V) (p : MvPolynomial (Fin d) ℝ)
    (hp : ∀ y, eval (-y) p = -eval y p) : coneIntegral b ∅ p = 0 := by
  have hodd (y : Fin d → ℝ) : polyGauss b p (-y) = -polyGauss b p y := by
    have hsum : (∑ j, (-y) j • b j) = -(∑ j, y j • b j) := by
      simp only [Pi.neg_apply, neg_smul, sum_neg_distrib]
    rw [polyGauss, polyGauss, hp, hsum, norm_neg, neg_mul]
  have h := integral_neg_eq_self (polyGauss b p) volume
  simp_rw [hodd] at h
  rw [integral_neg] at h
  have hz : ∫ y, polyGauss b p y = 0 := by linarith
  simpa [coneIntegral, orthant] using hz

/-- The first correction of the sum of a Gaussian over a full lattice vanishes, for every shift. -/
theorem latticeCoeff_full_one (b : Fin d → V) (s : Fin d → ℝ) : latticeCoeff b ∅ 1 1 s = 0 := by
  have h (i : Fin d) : coneIntegral b ∅ (gaussDeriv b i 1) = 0 := by
    apply coneIntegral_full_odd
    intro y
    have he (x : Fin d → ℝ) : eval x (gaussDeriv b i 1) = -∑ j, (2 * ⟪b i, b j⟫) * x j := by
      simp only [gaussDeriv, map_neg, map_mul, map_sum, eval_C, eval_X, one_mul,
        Derivation.map_one_eq_zero, zero_sub]
    rw [he, he]
    simp only [Pi.neg_apply, mul_neg, sum_neg_distrib]
  simp only [latticeCoeff, h, shiftAverage, mul_zero, sum_const_zero, integral_zero, neg_zero]

/-- The sum of a polynomial times a Gaussian over the boxes of a full lattice, with its first two
coefficients. -/
theorem exists_box_expansion {b : Fin d → V} (hb : LinearIndependent ℝ b)
    (p : MvPolynomial (Fin d) ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (B : BoxData ∅ 1 m) (N : ℕ),
      InBlock 1 m N → |mesh N ^ d * ∑ g ∈ B.points N, polyGauss b p (B.point N g) -
        (coneIntegral b ∅ p + latticeCoeff b ∅ 1 p 0 * mesh N)| ≤ C * mesh N ^ 2 := by
  obtain ⟨c, hc, htail⟩ := exists_finite_sum_error hb ∅
  obtain ⟨C₁, hC₁, h1⟩ := htail p
  obtain ⟨C₂, hC₂, h2⟩ := exists_latticeSum_expansion hb ∅ 2 p
  obtain ⟨C₃, hC₃, h3⟩ := exists_tail_le 1 0 hc
  refine ⟨C₁ * C₃ + C₂, by positivity, fun m B N hN => ?_⟩
  have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
  have hx : mesh N ∈ Set.Ioc (0 : ℝ) 1 := ⟨mesh_pos hN0, mesh_le_one N⟩
  have k1 := h1 _ hx _ (B.shift_mem N hN) m (B.points N) m.cast_nonneg (B.inOrthant N hN)
    (B.mem_points N hN)
  have k2 := h2 _ hx _ (B.shift_mem N hN)
  have k3 := h3 m N hN
  rw [pow_zero, mul_one] at k3
  have k4 : latticeCoeff b ∅ 1 p (B.shift N) = latticeCoeff b ∅ 1 p 0 :=
    latticeCoeff_congr hb 1 p fun i hi => B.shift_zero N hN i hi
  have k5 : latticeCoeff b ∅ 0 p (B.shift N) = coneIntegral b ∅ p := rfl
  rw [sum_range_succ, sum_range_one, k4, k5, pow_zero, mul_one, pow_one] at k2
  calc _ ≤ C₁ * Real.exp (-(c * (m : ℝ) ^ 2)) + C₂ * mesh N ^ 2 := by
        refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add k1 k2))
        congr 1
        exact (sub_add_sub_cancel _ _ _).symm
    _ ≤ C₁ * (C₃ * mesh N ^ 2) + C₂ * mesh N ^ 2 := by gcongr
    _ = _ := by ring

/-- The value of the coordinate polynomials is odd. -/
theorem eval_neg_coordPoly [FiniteDimensional ℝ V] (b : Fin d → V) (c : Fin (finrank ℝ V))
    (y : Fin d → ℝ) : eval (-y) (coordPoly b c) = -eval y (coordPoly b c) := by
  simp only [coordPoly, map_sum, map_mul, eval_C, eval_X, Pi.neg_apply, mul_neg, sum_neg_distrib]

/-- Powers near one. -/
theorem one_add_pow_le {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (r : ℕ) :
    (1 + y) ^ r ≤ 1 + 3 ^ r * y := by
  induction r with
  | zero => simpa using hy
  | succ r ih =>
    have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    calc (1 + y) ^ (r + 1) ≤ (1 + 3 ^ r * y) * (1 + y) := by
          rw [pow_succ]
          gcongr
      _ = 1 + y * (1 + 3 ^ r + 3 ^ r * y) := by ring
      _ ≤ 1 + y * (3 ^ r + 3 ^ r + 3 ^ r * 1) := by gcongr
      _ = _ := by ring

/-- The square of the normalizing factor is at most two. -/
theorem normFactor_sq_le {P N : ℕ} (h : P * mesh N ^ 2 ≤ 1 / 2) :
    normFactor P N ^ 2 ≤ 1 + 2 * (P * mesh N ^ 2) := by
  have h1 := normFactor_sq h
  have h2 : 0 ≤ (P : ℝ) * mesh N ^ 2 := by positivity
  have h3 := sq_nonneg (normFactor P N)
  nlinarith

/-- Powers of the normalizing factor are one up to a quadratic error. -/
theorem abs_normFactor_pow_sub_one_le {P N : ℕ} (h : P * mesh N ^ 2 ≤ 1 / 2) (r : ℕ) :
    |normFactor P N ^ r - 1| ≤ 3 ^ r * 2 * P * mesh N ^ 2 := by
  have h2 : 0 ≤ (P : ℝ) * mesh N ^ 2 := by positivity
  have h0 : 0 ≤ normFactor P N := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h1 : 1 ≤ normFactor P N := by
    have h3 := normFactor_sq h
    by_contra h4
    have h5 : normFactor P N ^ 2 < 1 := by
      rw [not_le] at h4
      nlinarith
    nlinarith [sq_nonneg (normFactor P N)]
  have h3 : normFactor P N ≤ 1 + 2 * (P * mesh N ^ 2) :=
    (le_self_pow₀ h1 two_ne_zero).trans (normFactor_sq_le h)
  rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ h1))]
  have h4 := (pow_le_pow_left₀ h0 h3 r).trans (one_add_pow_le (by linarith) (by linarith) r)
  linarith

/-- The coefficients of the exponent at displacement zero: all are at most of the order of the mesh, and
only those of the coordinates of the lattice point are not of the order of its square. -/
theorem abs_exponentCoefficient_le {D : ℕ} {P : ℕ} {x s A : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hs0 : 0 ≤ s) (hs : s ≤ 2) (hP : (P : ℝ) ≤ A) (T : MonIndex D × MonIndex D) :
    |exponentCoefficient P (0 : Fin D → ℝ) x s T| ≤ 4 * (1 + A) * x ∧
      ((∀ c, T.2 ≠ some (some c)) →
        |exponentCoefficient P (0 : Fin D → ℝ) x s T| ≤ 4 * (1 + A) * x ^ 2) := by
  have hP0 : (0 : ℝ) ≤ P := P.cast_nonneg
  have hA0 : 0 ≤ A := hP0.trans hP
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hroot : √(2 * P : ℝ) ≤ 1 + 2 * A := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hroot0 := Real.sqrt_nonneg (2 * P : ℝ)
  have hPs : P * s ≤ 2 * A := by nlinarith
  have hsq {y : ℝ} (hy : |y| ≤ 4 * (1 + A) * x ^ 2) : |y| ≤ 4 * (1 + A) * x ∧
      ((∀ c, T.2 ≠ some (some c)) → |y| ≤ 4 * (1 + A) * x ^ 2) :=
    ⟨hy.trans (mul_le_mul_of_nonneg_left hx2 (by positivity)), fun _ => hy⟩
  have hzero {y : ℝ} (hy : y = 0) : |y| ≤ 4 * (1 + A) * x ∧
      ((∀ c, T.2 ≠ some (some c)) → |y| ≤ 4 * (1 + A) * x ^ 2) := hsq (by
    rw [hy, abs_zero]
    positivity)
  match T with
  | (none, none) => exact hzero (by simp [exponentCoefficient, reducedCoefficient])
  | (none, some none) =>
    refine hsq ?_
    have h : exponentCoefficient P (0 : Fin D → ℝ) x s (none, some none) = -(P * s * x ^ 2) := by
      simp only [exponentCoefficient, reducedCoefficient]
      ring
    rw [h, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
  | (none, some (some c)) => exact hzero (by simp [exponentCoefficient, reducedCoefficient])
  | (some none, none) =>
    refine hsq ?_
    have h : exponentCoefficient P (0 : Fin D → ℝ) x s (some none, none) =
        -(P * s / 2 * x ^ 2) := by
      simp only [exponentCoefficient, reducedCoefficient]
      ring
    rw [h, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
  | (some none, some _) => exact hzero (by simp [exponentCoefficient, reducedCoefficient])
  | (some (some c), none) => exact hzero (by simp [exponentCoefficient, reducedCoefficient])
  | (some (some _), some none) => exact hzero (by simp [exponentCoefficient, reducedCoefficient])
  | (some (some c), some (some c')) =>
    refine ⟨?_, fun h => absurd rfl (h c')⟩
    have h : exponentCoefficient P (0 : Fin D → ℝ) x s (some (some c), some (some c')) =
        (if c = c' then √(2 * P) else 0) * s * x := by
      simp only [exponentCoefficient, reducedCoefficient]
      ring
    rw [h]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hx
    · rw [zero_mul, zero_mul, abs_zero]
      positivity

variable [FiniteDimensional ℝ V] {I : Type*} [Fintype I]

/-- **The full lattice sum of one configuration.**  It is a constant up to a quadratic error on every dyadic
range, with constants of moderate growth that depend only on a bound for the length of the short path. -/
theorem exists_evenApprox_config (a : I → V) (θ : V) {b : Fin d → V} (hb : LinearIndependent ℝ b)
    {A : ℕ → ℝ} (hA : Moderate A) : ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀,
      ∀ (K P : ℕ) (S : I → ℕ) (B : BoxData ∅ 1 m), 0 < P → (P : ℝ) ≤ A m →
        EvenApprox m (Λ m) fun N => mesh N ^ d * ∑ g ∈ B.points N,
          configValue K a S θ P N (∑ i, B.point N g i • b i) := by
  classical
  let D := finrank ℝ V
  let κ := MonIndex D × MonIndex D
  let n : ℝ := Fintype.card κ
  obtain ⟨C, hC, hW⟩ := exists_weightData a θ
  let E : ℕ → ℝ := fun m => 4 * (1 + A m)
  let M : ℕ → ℝ := fun m => n * E m * (1 + ((m : ℝ) * ∑ i, ‖b i‖) ^ 2)
  have hE : Moderate E := (moderate_const 4).mul ((moderate_const 1).add hA)
  have hM : Moderate M := ((moderate_const n).mul hE).mul
    ((moderate_const 1).add ((moderate_id.mul (moderate_const _)).pow 2))
  obtain ⟨m₁, hm₁⟩ := hM.eventually_mesh_le 1 (by norm_num : (0 : ℝ) < 1 / 12)
  obtain ⟨m₂, hm₂⟩ := hA.eventually_mesh_le 1 (by norm_num : (0 : ℝ) < 1 / 2)
  -- the lattice sums of the monomials
  choose L hL0 hL using fun T : MonIndex D => exists_box_expansion hb (monPoly b T)
  let G : ℝ := coneIntegral b ∅ (1 : MvPolynomial (Fin d) ℝ)
  let R : MonIndex D → ℝ := fun T => |coneIntegral b ∅ (monPoly b T)| +
    |latticeCoeff b ∅ 1 (monPoly b T) 0| + L T
  have hR0 (T) : 0 ≤ R T := by have := hL0 T; positivity
  let c₁ : ℝ := (1 : ℕ).factorial * 6 ^ 1 * Real.exp (1 / 6) * C
  have hc₁ : 0 ≤ c₁ := by positivity
  let Λ₁ : ℕ → ℝ := fun m => c₁ * |G| + (c₁ * L none + ∑ T : κ, E m * c₁ * R T.2)
  let Λ₂ : ℕ → ℝ := fun m => M m ^ 2 * taylorConst 1 * C * R none
  let Λ₃ : ℕ → ℝ := fun m => 1 + 3 ^ D * 2 * A m
  have hΛ₁ : Moderate Λ₁ := (moderate_const _).add ((moderate_const _).add
    (moderate_sum _ fun T _ => (hE.mul (moderate_const _)).mul (moderate_const _)))
  have hΛ₂ : Moderate Λ₂ := (((hM.pow 2).mul (moderate_const _)).mul (moderate_const _)).mul
    (moderate_const _)
  have hΛ₃ : Moderate Λ₃ := (moderate_const _).add ((moderate_const _).mul hA)
  refine ⟨fun m => 3 * (Λ₃ m * (Λ₁ m + Λ₂ m)), max m₁ m₂,
    (moderate_const 3).mul (hΛ₃.mul (hΛ₁.add hΛ₂)), fun m hm K P S B hP hPA => ?_⟩
  have hP0 : (0 : ℝ) ≤ P := P.cast_nonneg
  have hA0 : 0 ≤ A m := hP0.trans hPA
  have hE0 : 0 ≤ E m := by positivity
  have hMm : 0 ≤ M m := by positivity
  have hT0 : 0 ≤ taylorConst 1 := by unfold taylorConst; positivity
  have hsmall (N : ℕ) (hN : InBlock 1 m N) : P * mesh N ^ 2 ≤ 1 / 2 := by
    have h1 := hm₂ m ((le_max_right _ _).trans hm) N hN
    rw [abs_of_nonneg hA0] at h1
    have hx := mesh_nonneg N
    calc P * mesh N ^ 2 ≤ A m * mesh N ^ 2 := by gcongr
      _ ≤ A m * mesh N := mul_le_mul_of_nonneg_left
          (pow_le_of_le_one hx (mesh_le_one N) two_ne_zero) hA0
      _ ≤ _ := h1
  obtain ⟨hfin, W, hvec, hweight⟩ := hW K P S hP
  let X : ℕ → κ → ℝ := fun N => exponentCoefficient P (0 : Fin D → ℝ) (mesh N) (normFactor P N ^ 2)
  have hX (N) (hN : InBlock 1 m N) (T : κ) := abs_exponentCoefficient_le (D := D) (mesh_nonneg N)
    (mesh_le_one N) (sq_nonneg (normFactor P N))
    ((normFactor_sq_le (hsmall N hN)).trans (by linarith [hsmall N hN])) hPA T
  let z (N : ℕ) (g : Fin d → ℤ) : V := ∑ i, B.point N g i • b i
  let box (N : ℕ) (T : MonIndex D) : ℝ :=
    mesh N ^ d * ∑ g ∈ B.points N, polyGauss b (monPoly b T) (B.point N g)
  have hbox (N) (hN : InBlock 1 m N) (T) : |box N T| ≤ R T := by
    have h1 := hL T m B N hN
    have hx := mesh_nonneg N
    have hx1 := mesh_le_one N
    have h2 : L T * mesh N ^ 2 ≤ L T :=
      mul_le_of_le_one_right (hL0 T) (pow_le_one₀ hx hx1)
    have h3 : |latticeCoeff b ∅ 1 (monPoly b T) 0 * mesh N| ≤
        |latticeCoeff b ∅ 1 (monPoly b T) 0| := by
      rw [abs_mul, abs_of_nonneg hx]
      exact mul_le_of_le_one_right (abs_nonneg _) hx1
    have h4 := abs_add_le (coneIntegral b ∅ (monPoly b T))
      (latticeCoeff b ∅ 1 (monPoly b T) 0 * mesh N)
    have h5 := abs_sub_abs_le_abs_sub (box N T) (coneIntegral b ∅ (monPoly b T) +
      latticeCoeff b ∅ 1 (monPoly b T) 0 * mesh N)
    simp only [R]
    linarith
  have hboxodd (N) (hN : InBlock 1 m N) (c) : |box N (some (some c))| ≤ R (some (some c)) * mesh N := by
    have h1 := hL (some (some c)) m B N hN
    have hodd : coneIntegral b ∅ (monPoly b (some (some c))) = 0 :=
      coneIntegral_full_odd b _ (eval_neg_coordPoly b c)
    rw [hodd, zero_add] at h1
    have hx := mesh_nonneg N
    have hx1 := mesh_le_one N
    have h2 : L (some (some c)) * mesh N ^ 2 ≤ L (some (some c)) * mesh N :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one hx hx1 two_ne_zero) (hL0 _)
    have h5 := abs_sub_abs_le_abs_sub (box N (some (some c)))
      (latticeCoeff b ∅ 1 (monPoly b (some (some c))) 0 * mesh N)
    have h6 : |latticeCoeff b ∅ 1 (monPoly b (some (some c))) 0 * mesh N| =
        |latticeCoeff b ∅ 1 (monPoly b (some (some c))) 0| * mesh N := by
      rw [abs_mul, abs_of_nonneg hx]
    rw [h6] at h5
    simp only [R, hodd, abs_zero, zero_add]
    rw [add_mul]
    linarith
  have hboxone (N) (hN : InBlock 1 m N) : |box N none - G| ≤ L none * mesh N ^ 2 := by
    have h1 := hL none m B N hN
    have h2 : latticeCoeff b ∅ 1 (monPoly b (none : MonIndex D)) 0 = 0 := latticeCoeff_full_one b 0
    rw [h2, zero_mul, add_zero] at h1
    exact h1
  let μ₁ : MonIndex D → ℝ := fun T => W.moment fun _ : Fin 1 => T
  have hμ₁ (T) : |μ₁ T| ≤ c₁ := (W.integrable_moment fun _ : Fin 1 => T).2
  have hint (T : MonIndex D) : Integrable (fun ω => W.weight ω * mon (W.vec ω) T) (bridgeProb V) ∧
      ∫ ω, W.weight ω * mon (W.vec ω) T ∂bridgeProb V = μ₁ T := by
    have h1 := (W.integrable_moment fun _ : Fin 1 => T).1
    simp only [Fin.prod_univ_one] at h1
    refine ⟨h1, ?_⟩
    simp only [μ₁, WeightData.moment, Fin.prod_univ_one]
  have htaylor (N) (v : Fin D → ℝ) : ∫ ω, W.weight ω * taylorSum 1 (smallExponent (X N) (W.vec ω) v)
      ∂bridgeProb V = μ₁ none + ∑ T : κ, X N T * μ₁ T.1 * mon v T.2 := by
    have h1 (ω) : W.weight ω * taylorSum 1 (smallExponent (X N) (W.vec ω) v) =
        W.weight ω * mon (W.vec ω) none + ∑ T : κ, X N T * mon v T.2 *
          (W.weight ω * mon (W.vec ω) T.1) := by
      simp only [taylorSum, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
        Nat.factorial, Nat.cast_one, div_one, mul_one, mon, smallExponent, mul_add, mul_sum]
      congr 1
      exact sum_congr rfl fun T _ => by ring
    simp_rw [h1]
    rw [integral_add (hint none).1 (integrable_finsetSum _ fun T _ => (hint T.1).1.const_mul _),
      integral_finsetSum _ fun T _ => (hint T.1).1.const_mul _, (hint none).2]
    congr 1
    refine sum_congr rfl fun T _ => ?_
    rw [integral_const_mul, (hint T.1).2]
    ring
  -- the main part
  have hmain : EvenApprox m (Λ₁ m) fun N => mesh N ^ d * ∑ g ∈ B.points N,
      Real.exp (-‖z N g‖ ^ 2) * ∫ ω, W.weight ω *
        taylorSum 1 (smallExponent (X N) (W.vec ω) (coords (z N g))) ∂bridgeProb V := by
    have hnn : 0 ≤ c₁ * L none + ∑ T : κ, E m * c₁ * R T.2 :=
      add_nonneg (mul_nonneg hc₁ (hL0 _)) (sum_nonneg fun T _ => by have := hR0 T.2; positivity)
    refine ⟨μ₁ none * G, ?_, fun N hN => ?_⟩
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hμ₁ none) (abs_nonneg _)).trans (le_add_of_nonneg_right hnn)
    · have h1 : mesh N ^ d * ∑ g ∈ B.points N, Real.exp (-‖z N g‖ ^ 2) * ∫ ω, W.weight ω *
          taylorSum 1 (smallExponent (X N) (W.vec ω) (coords (z N g))) ∂bridgeProb V =
            μ₁ none * box N none + ∑ T : κ, X N T * μ₁ T.1 * box N T.2 := by
        have hp (T : MonIndex D) (g : Fin d → ℤ) : polyGauss b (monPoly b T) (B.point N g) =
            mon (coords (z N g)) T * Real.exp (-‖z N g‖ ^ 2) := by
          rw [polyGauss, eval_monPoly]
        simp only [htaylor, box, hp, mul_sum, mul_add, sum_add_distrib]
        congr 1
        · refine sum_congr rfl fun g _ => ?_
          simp only [mon]
          ring
        · rw [sum_comm]
          exact sum_congr rfl fun T _ => sum_congr rfl fun g _ => by ring
      beta_reduce
      rw [h1, show μ₁ none * box N none + ∑ T : κ, X N T * μ₁ T.1 * box N T.2 - μ₁ none * G =
        μ₁ none * (box N none - G) + ∑ T : κ, X N T * μ₁ T.1 * box N T.2 by ring]
      have hx := mesh_nonneg N
      have h2 : |μ₁ none * (box N none - G)| ≤ c₁ * L none * mesh N ^ 2 := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul (hμ₁ none) (hboxone N hN) (abs_nonneg _) hc₁
      have h3 (T : κ) : |X N T * μ₁ T.1 * box N T.2| ≤ E m * c₁ * R T.2 * mesh N ^ 2 := by
        rw [abs_mul, abs_mul]
        have hRT := hR0 T.2
        by_cases hT : ∃ c, T.2 = some (some c)
        · obtain ⟨c, hc⟩ := hT
          have h4 := hboxodd N hN c
          rw [← hc] at h4
          calc |X N T| * |μ₁ T.1| * |box N T.2| ≤ E m * mesh N * c₁ * (R T.2 * mesh N) := by
                refine mul_le_mul (mul_le_mul (hX N hN T).1 (hμ₁ _) (abs_nonneg _) (by positivity))
                  h4 (abs_nonneg _) (by positivity)
            _ = _ := by ring
        · push Not at hT
          calc |X N T| * |μ₁ T.1| * |box N T.2| ≤ E m * mesh N ^ 2 * c₁ * R T.2 := by
                refine mul_le_mul (mul_le_mul ((hX N hN T).2 hT) (hμ₁ _) (abs_nonneg _)
                  (by positivity)) (hbox N hN _) (abs_nonneg _) (by positivity)
            _ = _ := by ring
      refine (abs_add_le _ _).trans ((add_le_add h2 ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun T _ => h3 T))).trans ?_)
      rw [← sum_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
  -- the remainder
  have hfull : EvenApprox m (Λ₁ m + Λ₂ m) fun N => mesh N ^ d * ∑ g ∈ B.points N,
      Real.exp (-‖z N g‖ ^ 2) * exponentTerm W (X N) (coords (z N g)) := by
    refine hmain.of_close (by have := hR0 none; positivity) fun N hN => ?_
    have hx := mesh_nonneg N
    have hηle : M m * mesh N ≤ 1 / 12 := by
      have := hm₁ m ((le_max_left _ _).trans hm) N hN
      rwa [abs_of_nonneg hMm] at this
    have hrem (g) (hg : g ∈ B.points N) :
        |exponentTerm W (X N) (coords (z N g)) - ∫ ω, W.weight ω *
          taylorSum 1 (smallExponent (X N) (W.vec ω) (coords (z N g))) ∂bridgeProb V| ≤
            (M m * mesh N) ^ 2 * taylorConst 1 * C := by
      refine W.abs_integral_exp_sub_le 1 (by positivity) hηle fun ξ => ?_
      refine (abs_smallExponent_le (fun T => (hX N hN T).1) ξ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_growth ξ))
      have h2 := growth_coords_le b (B.le_box N hN g hg)
      calc n * (E m * mesh N) * growth (coords (z N g)) ≤
            n * (E m * mesh N) * (1 + ((m : ℝ) * ∑ i, ‖b i‖) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = M m * mesh N := by
            simp only [M]
            ring
    have hone := hbox N hN none
    have hpoly (g : Fin d → ℤ) : polyGauss b (monPoly b (none : MonIndex D)) (B.point N g) =
        Real.exp (-‖z N g‖ ^ 2) := by simp [polyGauss, monPoly, z]
    simp only [box, hpoly] at hone
    rw [abs_of_nonneg (by positivity)] at hone
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (pow_nonneg hx d)]
    calc _ ≤ mesh N ^ d * ∑ g ∈ B.points N, Real.exp (-‖z N g‖ ^ 2) *
          ((M m * mesh N) ^ 2 * taylorConst 1 * C) := by
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun g hg => ?_)) (pow_nonneg hx d)
          rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hrem g hg) (Real.exp_pos _).le
      _ = (mesh N ^ d * ∑ g ∈ B.points N, Real.exp (-‖z N g‖ ^ 2)) *
          ((M m * mesh N) ^ 2 * taylorConst 1 * C) := by rw [← sum_mul, ← mul_assoc (mesh N ^ d)]
      _ ≤ R none * ((M m * mesh N) ^ 2 * taylorConst 1 * C) :=
          mul_le_mul_of_nonneg_right hone (by positivity)
      _ = _ := by
          simp only [Λ₂]
          rw [mul_pow]
          ring
  have hnorm : EvenApprox m (Λ₃ m) fun N => normFactor P N ^ D := by
    refine ⟨1, ?_, fun N hN => ?_⟩
    · rw [abs_one]
      exact le_add_of_nonneg_right (by positivity)
    · refine (abs_normFactor_pow_sub_one_le (hsmall N hN) D).trans
        (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have : 3 ^ D * 2 * (P : ℝ) ≤ 3 ^ D * 2 * A m := by gcongr
      simp only [Λ₃]
      linarith
  refine (hnorm.mul hfull).congr fun N hN => ?_
  have hq : coords (0 : V) = 0 := by
    funext c
    simp [coords]
  have h1 (g : Fin d → ℤ) := configValue_eq a S θ (hsmall N hN) hfin W hvec hweight (z N g) 0
  simp only [smul_zero, add_zero, hq] at h1
  simp only [z] at h1
  simp only [h1, ← mul_sum]
  ring

end HearingTetrahedra.FourContactZero
