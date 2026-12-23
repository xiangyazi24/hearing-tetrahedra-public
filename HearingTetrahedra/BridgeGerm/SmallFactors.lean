import HearingTetrahedra.BridgeGerm.ExponentLattice
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The scalar coefficients of the small exponent

The normalizing factor of the density of a short path, as a function of the mesh, has expansions on dyadic
ranges.  The coefficients of the exponent are sums of products of this factor with powers of the
mesh.
-/

noncomputable section

open Filter Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

/-- The normalizing factor. -/
def normFactor (P N : ℕ) : ℝ := (√(1 - P * mesh N ^ 2))⁻¹

/-- The normalizing factor has an expansion as soon as the path is short. -/
theorem exists_blockApprox_normFactor (J : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m P : ℕ),
    (∀ N, InBlock J m N → P * mesh N ^ 2 ≤ 1 / 2) →
      BlockApprox J m (C * (1 + P) ^ (J + 1)) (normFactor P) := by
  let f : ℝ → ℝ := fun t => (√(1 - t))⁻¹
  have hf : ContDiffOn ℝ (J + 1) f (Set.Icc 0 (1 / 2)) := by
    intro t ht
    have h1 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have h2 : √(1 - t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [ht.2])).ne'
    exact (((contDiffAt_const.sub contDiffAt_id).sqrt h1).inv h2).contDiffWithinAt
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (by norm_num : (0 : ℝ) ≤ 1 / 2) hf
  let c : ℕ → ℝ := fun k => (k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f (Set.Icc 0 (1 / 2)) 0
  refine ⟨∑ k ∈ Finset.range (J + 1), |c k| + |C|, by positivity, fun m P hP => ?_⟩
  have hP1 : (1 : ℝ) ≤ 1 + P := by linarith [P.cast_nonneg (α := ℝ)]
  have hP0 : (0 : ℝ) ≤ P := P.cast_nonneg
  have h1 : BlockApprox J m (∑ k ∈ Finset.range (J + 1), |c k| * (1 + P) ^ (J + 1)) fun N =>
      ∑ k ∈ Finset.range (J + 1), c k * P ^ k * mesh N ^ (2 * k) := by
    refine blockApprox_sum _ fun k hk => ((blockApprox_pow J m (2 * k)).const_mul _).mono ?_
    rw [mul_one, abs_mul, abs_of_nonneg (pow_nonneg hP0 k)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (pow_le_pow_left₀ hP0 (by linarith) k).trans
      (pow_le_pow_right₀ hP1 (Finset.mem_range.mp hk).le)
  refine (h1.of_close (Λ' := |C| * (1 + P) ^ (J + 1)) (by positivity) fun N hN => ?_).mono
    (le_of_eq (by rw [add_mul, Finset.sum_mul]))
  have hx := mesh_nonneg N
  have ht : (P : ℝ) * mesh N ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by positivity, hP N hN⟩
  have h2 := hC _ ht
  rw [taylor_within_apply, sub_zero, Real.norm_eq_abs] at h2
  have h3 : ∑ k ∈ Finset.range (J + 1), ((k.factorial : ℝ)⁻¹ * (P * mesh N ^ 2) ^ k) •
      iteratedDerivWithin k f (Set.Icc 0 (1 / 2)) 0 =
        ∑ k ∈ Finset.range (J + 1), c k * P ^ k * mesh N ^ (2 * k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c, smul_eq_mul]
    rw [mul_pow, ← pow_mul]
    ring
  rw [h3] at h2
  refine h2.trans ?_
  calc C * (P * mesh N ^ 2) ^ (J + 1) ≤ |C| * (P * mesh N ^ 2) ^ (J + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ = |C| * (P : ℝ) ^ (J + 1) * mesh N ^ (2 * (J + 1)) := by
        rw [mul_pow, ← pow_mul]
        ring
    _ ≤ |C| * (1 + P) ^ (J + 1) * mesh N ^ (J + 1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 (by linarith) _)
          (abs_nonneg _)) ?_ (by positivity) (by positivity)
        exact pow_le_pow_of_le_one hx (mesh_le_one N) (by omega)

/-- The square of the normalizing factor. -/
theorem normFactor_sq {P N : ℕ} (h : P * mesh N ^ 2 ≤ 1 / 2) :
    normFactor P N ^ 2 * (1 - P * mesh N ^ 2) = 1 := by
  have h1 : 0 < 1 - P * mesh N ^ 2 := by linarith
  rw [normFactor, inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']

variable {D : ℕ}

/-- The coefficients of the exponent divided by the mesh: `x` is the mesh, `s` the square of the
normalizing factor, and `q` a displacement. -/
def reducedCoefficient (P : ℕ) (q : Fin D → ℝ) (x s : ℝ) : MonIndex D × MonIndex D → ℝ
  | (none, none) => -(∑ c, q c ^ 2) * x + -(P * ∑ c, q c ^ 2) * (s * x ^ 3)
  | (none, some none) => 0 * x + -P * (s * x ^ 1)
  | (none, some (some c)) => -(2 * q c) * x ^ 0 + -(2 * P * q c) * (s * x ^ 2)
  | (some none, none) => 0 * x + -(P / 2) * (s * x ^ 1)
  | (some none, some _) => 0
  | (some (some c), none) => 0 * x + √(2 * P) * q c * (s * x ^ 1)
  | (some (some _), some none) => 0
  | (some (some c), some (some c')) => 0 * x + (if c = c' then √(2 * P) else 0) * (s * x ^ 0)

/-- The coefficients of the exponent. -/
def exponentCoefficient (P : ℕ) (q : Fin D → ℝ) (x s : ℝ) (A : MonIndex D × MonIndex D) : ℝ :=
  x ^ 1 * reducedCoefficient P q x s A

/-- **The exponent.**  The Gaussian of a displaced point times the exponential part of the density of the
short path. -/
theorem exponent_identity {P : ℕ} {x s : ℝ} (hs : s * (1 - P * x ^ 2) = 1) (q v ξ : Fin D → ℝ) :
    -(∑ c, (v c + x * q c) ^ 2) +
      ∑ c, (ξ c ^ 2 / 2 - (ξ c - √(2 * P) * (x * (v c + x * q c))) ^ 2 / (2 * (1 - P * x ^ 2))) =
        -(∑ c, v c ^ 2) + smallExponent (exponentCoefficient P q x s) ξ v := by
  have hr : √(2 * P : ℝ) ^ 2 = 2 * P := Real.sq_sqrt (by positivity)
  have hne : 1 - P * x ^ 2 ≠ 0 := right_ne_zero_of_mul (hs.symm ▸ one_ne_zero)
  have hs' (A : ℝ) : A / (2 * (1 - P * x ^ 2)) = A * s / 2 := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hne) two_ne_zero]
    linear_combination (-(2 * A)) * hs
  have h1 : smallExponent (exponentCoefficient P q x s) ξ v =
      ∑ c, (-(x ^ 2 * q c ^ 2) - s * P * x ^ 4 * q c ^ 2 - P * s * x ^ 2 * v c ^ 2 +
        (-(2 * x * q c) - 2 * P * s * x ^ 3 * q c) * v c - s * P * x ^ 2 / 2 * ξ c ^ 2 +
          s * x ^ 2 * √(2 * P) * q c * ξ c + s * x * √(2 * P) * ξ c * v c) := by
    simp only [smallExponent, Fintype.sum_prod_type, Fintype.sum_option, exponentCoefficient,
      reducedCoefficient, mon]
    have h2 (c : Fin D) : ∑ c', x ^ 1 * (0 + (if c = c' then √(2 * P) else 0) * (s * x ^ 0)) *
        ξ c * v c' = s * x * √(2 * P) * ξ c * v c := by
      rw [Finset.sum_eq_single c]
      · rw [if_pos rfl]
        ring
      · intro c' _ hc
        rw [if_neg hc.symm]
        ring
      · exact fun h => absurd (Finset.mem_univ c) h
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, mul_one]
    have h3 : ∑ c, x ^ 1 * (-(2 * q c) * x ^ 0 + -(2 * P * q c) * (s * x ^ 2)) * v c =
        ∑ c, (-(2 * x * q c) - 2 * P * s * x ^ 3 * q c) * v c :=
      Finset.sum_congr rfl fun c _ => by ring
    have h4 : ∑ c, x ^ 1 * (0 + √(2 * P) * q c * (s * x ^ 1)) * ξ c =
        ∑ c, s * x ^ 2 * √(2 * P) * q c * ξ c := Finset.sum_congr rfl fun c _ => by ring
    simp only [h2]
    rw [h3, h4]
    ring
  rw [h1, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hs']
  linear_combination (-(ξ c ^ 2 / 2)) * hs - (s * x ^ 2 / 2 * (v c + x * q c) ^ 2) * hr

/-- The coefficients have expansions with moderate constants. -/
theorem exists_smallCoefficients (J D : ℕ) {A Q : ℕ → ℝ} (hA : Moderate A) (hQ : Moderate Q) :
    ∃ Λ : ℕ → ℝ, Moderate Λ ∧ ∀ (m P : ℕ) (q : Fin D → ℝ), (P : ℝ) ≤ A m → ∑ c, q c ^ 2 ≤ Q m ^ 2 →
      0 ≤ Q m → (∀ N, InBlock J m N → P * mesh N ^ 2 ≤ 1 / 2) →
        ∃ X : SmallCoefficients J m (Λ m) D, ∀ N, (fun B => X.coeff B N) =
          exponentCoefficient P q (mesh N) (normFactor P N ^ 2) := by
  obtain ⟨C, hC, hφ⟩ := exists_blockApprox_normFactor J
  let j : ℝ := (J + 2) ^ 2
  let G : ℕ → ℝ := fun m => 1 + j * (j * (C * (1 + A m) ^ (J + 1) * (C * (1 + A m) ^ (J + 1))) * 1)
  let R : ℕ → ℝ := fun m => 4 * (1 + 2 * A m) * (1 + Q m) ^ 2 * G m
  have hb : Moderate fun m => C * (1 + A m) ^ (J + 1) :=
    (moderate_const C).mul (((moderate_const 1).add hA).pow _)
  have hG : Moderate G := (moderate_const 1).add ((moderate_const j).mul
    (((moderate_const j).mul (hb.mul hb)).mul (moderate_const 1)))
  have hR : Moderate R := ((((moderate_const 4).mul ((moderate_const 1).add
    ((moderate_const 2).mul hA)))).mul (((moderate_const 1).add hQ).pow 2)).mul hG
  refine ⟨fun m => j * (1 * R m), (moderate_const j).mul ((moderate_const 1).mul hR),
    fun m P q hP hq hQ0 hsmall => ?_⟩
  have hP0 : (0 : ℝ) ≤ P := P.cast_nonneg
  have hA0 : 0 ≤ A m := hP0.trans hP
  have hG1 : 1 ≤ G m := le_add_of_nonneg_right (by positivity)
  have hG0 : 0 ≤ G m := zero_le_one.trans hG1
  have hs : BlockApprox J m (j * (C * (1 + A m) ^ (J + 1) * (C * (1 + A m) ^ (J + 1))))
      fun N => normFactor P N ^ 2 := by
    have h1 := (hφ m P hsmall).mono (Λ' := C * (1 + A m) ^ (J + 1)) (by gcongr)
    exact (h1.mul h1).congr fun N _ => sq _
  have hterm (c c' : ℝ) (k k' : ℕ) (h : |c| + |c'| ≤ 4 * (1 + 2 * A m) * (1 + Q m) ^ 2) :
      BlockApprox J m (R m) fun N =>
        c * mesh N ^ k + c' * (normFactor P N ^ 2 * mesh N ^ k') := by
    refine (((blockApprox_pow J m k).const_mul c).add
      ((hs.mul (blockApprox_pow J m k')).const_mul c')).mono ?_
    have h2 : |c| * 1 ≤ |c| * G m := mul_le_mul_of_nonneg_left hG1 (abs_nonneg _)
    have h3 : |c'| * (j * (j * (C * (1 + A m) ^ (J + 1) * (C * (1 + A m) ^ (J + 1))) * 1)) ≤
        |c'| * G m := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
    refine (add_le_add h2 h3).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right h hG0
  have hqc (c : Fin D) : |q c| ≤ Q m := by
    refine abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun c => q c ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ c)).trans hq) hQ0
  have hroot : √(2 * P : ℝ) ≤ 1 + 2 * A m := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hroot0 := Real.sqrt_nonneg (2 * P : ℝ)
  have hsum0 : 0 ≤ ∑ c, q c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ1 : 1 ≤ (1 + Q m) ^ 2 := one_le_pow₀ (by linarith)
  have hQ2 : Q m ≤ (1 + Q m) ^ 2 := by nlinarith
  have hQ3 : Q m ^ 2 ≤ (1 + Q m) ^ 2 := by nlinarith
  have hAQ : 0 ≤ A m * (1 + Q m) ^ 2 := by positivity
  have hbound {u w : ℝ} (hu0 : 0 ≤ w) (hu : u ≤ 1 + 2 * A m) (hw : w ≤ (1 + Q m) ^ 2)
      : u * w ≤ (1 + 2 * A m) * (1 + Q m) ^ 2 :=
    (mul_le_mul_of_nonneg_right hu hu0).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have hR0 : 0 ≤ R m := by
    simp only [R]
    positivity
  have hred (B : MonIndex D × MonIndex D) : BlockApprox J m (R m) fun N =>
      reducedCoefficient P q (mesh N) (normFactor P N ^ 2) B := by
    have hzero : BlockApprox J m (R m) fun _ => 0 :=
      (blockApprox_const J m 0).mono (by rw [abs_zero]; exact hR0)
    match B with
    | (none, none) =>
      refine (hterm (-(∑ c, q c ^ 2)) (-(P * ∑ c, q c ^ 2)) 1 3 ?_).congr fun N _ => by
        simp only [reducedCoefficient, pow_one]
      rw [abs_neg, abs_neg, abs_of_nonneg hsum0, abs_of_nonneg (by positivity)]
      have h1 := hbound hsum0 (by linarith : 1 + (P : ℝ) ≤ 1 + 2 * A m) (hq.trans hQ3)
      nlinarith
    | (none, some none) =>
      refine (hterm 0 (-P) 1 1 ?_).congr fun N _ => by simp only [reducedCoefficient, pow_one]
      rw [abs_zero, abs_neg, abs_of_nonneg hP0]
      nlinarith
    | (none, some (some c)) =>
      refine (hterm (-(2 * q c)) (-(2 * P * q c)) 0 2 ?_).congr fun N _ => by
        simp only [reducedCoefficient]
      rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * P),
        abs_two]
      have h1 := hbound (abs_nonneg (q c)) (by linarith : 1 + (P : ℝ) ≤ 1 + 2 * A m)
        ((hqc c).trans hQ2)
      nlinarith [abs_nonneg (q c)]
    | (some none, none) =>
      refine (hterm 0 (-(P / 2)) 1 1 ?_).congr fun N _ => by
        simp only [reducedCoefficient, pow_one]
      rw [abs_zero, abs_neg, abs_of_nonneg (by positivity)]
      nlinarith
    | (some none, some _) => exact hzero.congr fun N _ => rfl
    | (some (some c), none) =>
      refine (hterm 0 (√(2 * P) * q c) 1 1 ?_).congr fun N _ => by
        simp only [reducedCoefficient, pow_one]
      rw [abs_zero, abs_mul, abs_of_nonneg hroot0]
      have h1 := hbound (abs_nonneg (q c)) hroot ((hqc c).trans hQ2)
      nlinarith
    | (some (some c), some none) => exact hzero.congr fun N _ => rfl
    | (some (some c), some (some c')) =>
      refine (hterm 0 (if c = c' then √(2 * P) else 0) 1 0 ?_).congr fun N _ => by
        simp only [reducedCoefficient, pow_one]
      have h1 := hbound zero_le_one hroot hQ1
      rw [abs_zero]
      split_ifs
      · rw [abs_of_nonneg hroot0]
        nlinarith
      · rw [abs_zero, add_zero]
        positivity
  refine ⟨⟨fun B N => exponentCoefficient P q (mesh N) (normFactor P N ^ 2) B,
    fun B => (blockApprox_pow J m 1).mul (hred B), fun B N hN => ?_⟩, fun N => rfl⟩
  have h1 := (hred B).abs_le hN
  have hx := mesh_nonneg N
  rw [exponentCoefficient, abs_mul, pow_one, abs_of_nonneg hx, mul_comm]
  refine mul_le_mul_of_nonneg_right (h1.trans ?_) hx
  change _ ≤ j * (1 * R m)
  rw [one_mul]
  refine mul_le_mul_of_nonneg_right ?_ hR0
  simp only [j]
  nlinarith [J.cast_nonneg (α := ℝ)]

end HearingTetrahedra.BridgeGerm
