import HearingTetrahedra.InsertionGerm.ParityExponent
import HearingTetrahedra.BridgeGerm.ConfigExpansion

/-!
# Parity of the sum of one configuration

The coefficients of the exponent of a configuration have the parity of the monomials they multiply.
So the sum of the values of a configuration over a region and its reflection has a definite parity.
-/

noncomputable section

open Filter Finset MeasureTheory Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

/-- The normalizing factor contains only even powers of the mesh. -/
theorem exists_parityApprox_normFactor (J : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m P : ℕ),
    (∀ N, InBlock J m N → P * mesh N ^ 2 ≤ 1 / 2) →
      ParityApprox 0 J m (C * (1 + P) ^ (J + 1)) (normFactor P) := by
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
  have h1 : ParityApprox 0 J m (∑ k ∈ Finset.range (J + 1), |c k| * (1 + P) ^ (J + 1)) fun N =>
      ∑ k ∈ Finset.range (J + 1), c k * P ^ k * mesh N ^ (2 * k) := by
    refine parityApprox_sum _ fun k hk =>
      (((parityApprox_pow J m (2 * k)).const_mul _).of_even (by simp)).mono ?_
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

/-- The coefficients of the exponent have the parity of the monomials in the displacement. -/
theorem exists_parityCoefficients (J D : ℕ) {A Q : ℕ → ℝ} (hA : Moderate A) (hQ : Moderate Q) :
    ∃ Λ : ℕ → ℝ, Moderate Λ ∧ ∀ (m P : ℕ) (q : Fin D → ℝ), (P : ℝ) ≤ A m → ∑ c, q c ^ 2 ≤ Q m ^ 2 →
      0 ≤ Q m → (∀ N, InBlock J m N → P * mesh N ^ 2 ≤ 1 / 2) → ∀ B : MonIndex D × MonIndex D,
        ParityApprox (monParity B.2) J m (Λ m) fun N =>
          exponentCoefficient P q (mesh N) (normFactor P N ^ 2) B := by
  obtain ⟨C, hC, hφ⟩ := exists_parityApprox_normFactor J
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
    fun m P q hP hq hQ0 hsmall B => ?_⟩
  have hP0 : (0 : ℝ) ≤ P := P.cast_nonneg
  have hA0 : 0 ≤ A m := hP0.trans hP
  have hG1 : 1 ≤ G m := le_add_of_nonneg_right (by positivity)
  have hG0 : 0 ≤ G m := zero_le_one.trans hG1
  have hs : ParityApprox 0 J m (j * (C * (1 + A m) ^ (J + 1) * (C * (1 + A m) ^ (J + 1))))
      fun N => normFactor P N ^ 2 := by
    have h1 := (hφ m P hsmall).mono (Λ' := C * (1 + A m) ^ (J + 1)) (by gcongr)
    exact (h1.mul h1).congr fun N _ => sq _
  have hterm (c c' : ℝ) (k k' : ℕ) (hk : Even (k + k')) (h : |c| + |c'| ≤
      4 * (1 + 2 * A m) * (1 + Q m) ^ 2) : ParityApprox k J m (R m) fun N =>
        c * mesh N ^ k + c' * (normFactor P N ^ 2 * mesh N ^ k') := by
    refine (((parityApprox_pow J m k).const_mul c).add
      (((hs.mul (parityApprox_pow J m k')).const_mul c').of_even
        (by rwa [zero_add, add_comm]))).mono ?_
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
  have hred (B : MonIndex D × MonIndex D) : ParityApprox (monParity B.2 + 1) J m (R m) fun N =>
      reducedCoefficient P q (mesh N) (normFactor P N ^ 2) B := by
    have hzero (δ : ℕ) : ParityApprox δ J m (R m) fun _ => 0 := parityApprox_zero δ J m hR0
    match B with
    | (none, none) =>
      refine (hterm (-(∑ c, q c ^ 2)) (-(P * ∑ c, q c ^ 2)) 1 3 (by decide) ?_).congr fun N _ => by
        simp only [reducedCoefficient, pow_one]
      rw [abs_neg, abs_neg, abs_of_nonneg hsum0, abs_of_nonneg (by positivity)]
      have h1 := hbound hsum0 (by linarith : 1 + (P : ℝ) ≤ 1 + 2 * A m) (hq.trans hQ3)
      nlinarith
    | (none, some none) =>
      refine (hterm 0 (-P) 1 1 (by decide) ?_).congr fun N _ => by
        simp only [reducedCoefficient, pow_one]
      rw [abs_zero, abs_neg, abs_of_nonneg hP0]
      nlinarith
    | (none, some (some c)) =>
      refine ((hterm (-(2 * q c)) (-(2 * P * q c)) 0 2 (by decide) ?_).of_even
        (by simp [monParity])).congr fun N _ => by
        simp only [reducedCoefficient]
      rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * P),
        abs_two]
      have h1 := hbound (abs_nonneg (q c)) (by linarith : 1 + (P : ℝ) ≤ 1 + 2 * A m)
        ((hqc c).trans hQ2)
      nlinarith [abs_nonneg (q c)]
    | (some none, none) =>
      refine (hterm 0 (-(P / 2)) 1 1 (by decide) ?_).congr fun N _ => by
        simp only [reducedCoefficient, pow_one]
      rw [abs_zero, abs_neg, abs_of_nonneg (by positivity)]
      nlinarith
    | (some none, some _) => exact (hzero _).congr fun N _ => rfl
    | (some (some c), none) =>
      refine (hterm 0 (√(2 * P) * q c) 1 1 (by decide) ?_).congr fun N _ => by
        simp only [reducedCoefficient, pow_one]
      rw [abs_zero, abs_mul, abs_of_nonneg hroot0]
      have h1 := hbound (abs_nonneg (q c)) hroot ((hqc c).trans hQ2)
      nlinarith
    | (some (some c), some none) => exact (hzero _).congr fun N _ => rfl
    | (some (some c), some (some c')) =>
      refine ((hterm 0 (if c = c' then √(2 * P) else 0) 0 0 (by decide) ?_).of_even
        (by simp [monParity])).congr fun N _ => by
          simp only [reducedCoefficient, zero_mul]
      have h1 := hbound zero_le_one hroot hQ1
      rw [abs_zero]
      split_ifs
      · rw [abs_of_nonneg hroot0]
        nlinarith
      · rw [abs_zero, add_zero]
        positivity
  exact (((parityApprox_pow J m 1).mul (hred B)).of_even (by
    rw [Nat.even_iff]
    omega)).mono (le_of_eq rfl)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- **Parity for one configuration.**  The sum of the values over a region and its reflection. -/
theorem exists_parityApprox_config {d : ℕ} (a : I → V) (θ : V) {b : Fin d → V}
    (hb : LinearIndependent ℝ b) (H : Finset (Fin d)) (J : ℕ) {A Q : ℕ → ℝ} (hA : Moderate A)
    (hQ : Moderate Q) : ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀, ∀ (K P : ℕ) (S : I → ℕ)
      (q : V) (δ : ℕ) (s : ℕ → Fin d → ℝ), (∀ N, s N ∈ Set.Icc (0 : Fin d → ℝ) 1) →
        (∀ N, ∀ i ∈ H, s N i = 0) → 0 < P → (P : ℝ) ≤ A m → ‖q‖ ≤ Q m →
          ParityApprox δ J m (Λ m) fun N => boxPair δ H (mesh N) (s N) m fun y =>
            configValue K a S θ P N (∑ i, y i • b i + mesh N • q) := by
  obtain ⟨C, hC, hW⟩ := exists_weightData a θ
  obtain ⟨Λ₁, hΛ₁, hX⟩ := exists_smallCoefficients J (finrank ℝ V) hA hQ
  obtain ⟨Λ₃, hΛ₃, hXp⟩ := exists_parityCoefficients J (finrank ℝ V) hA hQ
  obtain ⟨Λ₂, m₁, hΛ₂, hmain⟩ := exists_parityApprox_exponent (μ := bridgeProb V) hb H J
    (Λ := fun m => |Λ₁ m| + |Λ₃ m|) (by
      obtain ⟨C₁, k₁, h1, h1'⟩ := hΛ₁
      obtain ⟨C₂, k₂, h2, h2'⟩ := hΛ₃
      exact Moderate.add ⟨C₁, k₁, h1, fun m => by rw [abs_abs]; exact h1' m⟩
        ⟨C₂, k₂, h2, fun m => by rw [abs_abs]; exact h2' m⟩) hC
  obtain ⟨C₂, hC₂, hφ⟩ := exists_parityApprox_normFactor J
  obtain ⟨m₂, hm₂⟩ := hA.eventually_mesh_le J (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨fun m => (J + 2) ^ 2 * (((J + 2) ^ 2 * (C₂ * (1 + A m) ^ (J + 1))) ^ finrank ℝ V * Λ₂ m),
    max m₁ m₂, (moderate_const _).mul ((((moderate_const _).mul ((moderate_const _).mul
      (((moderate_const 1).add hA).pow _))).pow _).mul hΛ₂),
        fun m hm K P S q δ s hs hs0 hP hPA hq => ?_⟩
  have hP0 : (0 : ℝ) ≤ P := P.cast_nonneg
  have hA0 : 0 ≤ A m := hP0.trans hPA
  have hsmall (N : ℕ) (hN : InBlock J m N) : P * mesh N ^ 2 ≤ 1 / 2 := by
    have h1 := hm₂ m ((le_max_right _ _).trans hm) N hN
    rw [abs_of_nonneg hA0] at h1
    have hx := mesh_nonneg N
    calc P * mesh N ^ 2 ≤ A m * mesh N ^ 2 := mul_le_mul_of_nonneg_right hPA (sq_nonneg _)
      _ ≤ A m * mesh N := mul_le_mul_of_nonneg_left
          (pow_le_of_le_one hx (mesh_le_one N) two_ne_zero) hA0
      _ ≤ _ := h1
  obtain ⟨hfin, W, hvec, hweight⟩ := hW K P S hP
  have hq2 : ∑ c, coords q c ^ 2 ≤ Q m ^ 2 := by
    rw [sum_sq_coords]
    exact pow_le_pow_left₀ (norm_nonneg _) hq 2
  have hQ0 := (norm_nonneg _).trans hq
  obtain ⟨X, hX⟩ := hX m P (coords q) hPA hq2 hQ0 hsmall
  have hXp := hXp m P (coords q) hPA hq2 hQ0 hsmall
  have hle : Λ₁ m ≤ |Λ₁ m| + |Λ₃ m| :=
    (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  let X' : SmallCoefficients J m (|Λ₁ m| + |Λ₃ m|) (finrank ℝ V) :=
    ⟨X.coeff, fun P => (X.approx P).mono hle, fun P N hN => (X.small P N hN).trans
      (mul_le_mul_of_nonneg_right hle (mesh_nonneg N))⟩
  have hX' (N : ℕ) : (fun B => X'.coeff B N) =
      exponentCoefficient P (coords q) (mesh N) (normFactor P N ^ 2) := hX N
  have h1 := hmain m ((le_max_left _ _).trans hm) W X' (fun B => ((hXp B).mono
    ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))).congr fun N _ =>
      congrFun (hX' N) B) δ s hs hs0
  have h2 := parityApprox_prod (r := finrank ℝ V) (δ := fun _ => 0) (u := fun _ => normFactor P)
    fun _ => (hφ m P hsmall).mono (Λ' := C₂ * (1 + A m) ^ (J + 1))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC₂)
  refine ((h2.mul h1).of_even (by simp [← two_mul])).congr fun N hN => ?_
  have h3 : (fun y : Fin d → ℝ => configValue K a S θ P N (∑ i, y i • b i + mesh N • q)) =
      fun y => normFactor P N ^ finrank ℝ V * latticeSummand b W (fun B => X'.coeff B N) y := by
    funext y
    rw [configValue_eq a S θ (hsmall N hN) hfin W hvec hweight, hX', latticeSummand]
  rw [h3, boxPair_const_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end HearingTetrahedra.InsertionGerm
