import HearingTetrahedra.LowContactFormula.CompanionGerm
import HearingTetrahedra.LowContactFormula.OrderCompanion

/-!
# Coefficients from the limit of the block sums

The even or odd coefficients of the normalized moment are determined by the limit
of the companions of the orders of maximal radius on real drifts near zero.  Only
the value of the limit near zero enters.
-/

noncomputable section

open Filter Finset MeasureTheory Module Metric
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.LowContactFormula

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {r d : ℕ}

/-- **The normalized moment as a sum over orders.** -/
theorem exists_moment_sum_error (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (hR : ∀ σ, (B σ).radius ≤ R) (J : ℕ) : ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ m ≥ m₀, ∀ N,
      InBlock J m N → |normalizedMoment a R N -
        ∑ σ : Equiv.Perm (Fin n), mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ R m N g| ≤
          C * mesh N ^ (J + 1) := by
  classical
  borelize V
  obtain ⟨C, c, hC, hc, h2⟩ := exists_cyclic_error a ha0
  obtain ⟨D, hD, h3⟩ := exists_lintegral_prod_cell_le a
  obtain ⟨C₁, hC₁, h4⟩ := exists_tail_le J (n + 4) hc
  obtain ⟨m₁, h5⟩ := ((moderate_const 4).mul (moderate_id.pow 2)).eventually_mesh_le J one_pos
  refine ⟨C.toReal * C₁, max 1 m₁, by positivity, fun m hm N hN => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have h4K : 4 * m ^ 2 ≤ N := by
    have h6 := h5 m ((le_max_right _ _).trans hm) N hN
    rw [abs_of_nonneg (by positivity)] at h6
    have h7 := le_of_mul_mesh_le hN0 h6
    exact_mod_cast h7
  have hfin (t : Fin (n + 1) → ℕ) (ht : ∀ i, t i < N) : cyclicTerm N (m ^ 2) a t ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top)
      ((lintegral_mono fun ω => Finset.prod_le_prod' fun i _ => cyclicRecord_le _ _ _ _).trans
        (h3 N t ht))
  have h6 := h2 N (m ^ 2) (N * R ^ 2) (pow_pos hm1 2) h4K fun s hs => rate_le ha B hR hs
  have hE : C * N ^ (Fintype.card (Fin (n + 1)) + 3) *
      ENNReal.ofReal (Real.exp (N * R ^ 2 - c * (m ^ 2 : ℕ))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
      ENNReal.ofReal_ne_top
  have h7 := abs_toReal_sub_le (ENNReal.sum_ne_top.mpr fun t _ => hfin _ fun i => (t i).2) hE
    h6.1 h6.2
  rw [← cyclic_sum_eq ha R hN0 hfin, normalizedMoment, ← sub_div, ← mul_sub, abs_div, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hr1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN0)
  have hden : 1 ≤ (N : ℝ) * √N ^ n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN0) (one_le_pow₀ hr1)
  rw [abs_of_pos (zero_lt_one.trans_le hden)]
  refine (div_le_self (by positivity) hden).trans
    ((mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le).trans ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Fintype.card_fin]
  have h8 : Real.exp (-(N * R ^ 2)) * (C.toReal * (N : ℝ) ^ (n + 1 + 3) *
      Real.exp (N * R ^ 2 - c * (m ^ 2 : ℕ))) =
        C.toReal * (Real.exp (-(c * (m : ℝ) ^ 2)) * (N : ℝ) ^ (n + 4)) := by
    rw [show -(c * (m : ℝ) ^ 2) = -(N * R ^ 2) + (N * R ^ 2 - c * (m ^ 2 : ℕ)) by push_cast; ring,
      Real.exp_add]
    ring
  rw [h8, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h4 m N hN) ENNReal.toReal_nonneg

/-- An order of smaller radius is smaller than every power of the mesh. -/
theorem exists_small_order (ha : ∑ i, a i = 0) {σ : Equiv.Perm (Fin n)}
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ} (hR : B.radius < R)
    (J : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N →
      |mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ R m N g| ≤ C * mesh N ^ (J + 1) := by
  have hc : 0 < R ^ 2 - B.radius ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hR B.radius_nonneg two_ne_zero)
  obtain ⟨C, hC, h2⟩ := exists_gapTerm_le ha
  obtain ⟨C', hC', h4⟩ := exists_small_sum a J hC hc
  obtain ⟨m₀, h5⟩ := (moderate_id.pow 2).eventually_mesh_le J one_pos
  refine ⟨C', hC', ?_⟩
  filter_upwards [eventually_ge_atTop m₀] with m hm N hN
  have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
  refine h4 σ R m N _ hN (Finset.Subset.refl _) fun g hg => ?_
  refine (h2 σ B 0 R m N hN0 g hg).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [Real.exp_le_exp]
  have h6 := h5 m hm N hN
  rw [abs_of_nonneg (by positivity)] at h6
  have h7 := mul_le_mul_of_nonneg_left (le_of_mul_mesh_le hN0 h6) hc.le
  have h8 : 0 ≤ ∑ l, (g l : ℝ) * B.slack l :=
    sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (B.slack_nonneg l)
  have h9 := sq_nonneg ‖cutDisplacement B 0 N g‖
  linarith

/-- The Gaussian mean of a function near zero, at the scale `x`. -/
def localMean (δ : ℝ) (H : EuclideanSpace ℝ (Fin r) → ℝ) (x : ℝ) : ℝ :=
  (Real.pi ^ (r / 2 : ℝ))⁻¹ * ∫ g : EuclideanSpace ℝ (Fin r), Real.exp (-‖g‖ ^ 2) *
    (if ‖x • g‖ ≤ δ then H (x • g) else 0)

/-- **Localization of the companion.**  If the companions converge near zero, their Gaussian means
follow the local mean of the limit. -/
theorem exists_companion_local {ι : Type*} (T : Finset ι) {Q : ι → ℕ → EuclideanSpace ℝ (Fin r) → ℝ}
    (hQ0 : ∀ i m g, 0 ≤ Q i m g) {ρ M : ℕ → ℝ} (hρ : ∀ m, 0 < ρ m)
    (hρM : Moderate fun m => (ρ m)⁻¹) (hM : Moderate M)
    (hwide : ∀ i ∈ T, ∀ (m : ℕ) (x : ℝ), x ^ 2 ≤ ρ m →
      Integrable (fun g => Real.exp (-(1 / 2 * ‖g‖ ^ 2)) * Q i m (x • g)) ∧
        ∫ g, Real.exp (-(1 / 2 * ‖g‖ ^ 2)) * Q i m (x • g) ≤ M m)
    (hint : ∀ i ∈ T, ∀ (m : ℕ) (x : ℝ), x ^ 2 ≤ ρ m →
      Integrable fun g => Real.exp (-‖g‖ ^ 2) * Q i m (x • g))
    {H : EuclideanSpace ℝ (Fin r) → ℝ} (hH : Measurable H) {δ A E γ : ℝ} (hδ : 0 < δ)
    (hHb : ∀ g, ‖g‖ ≤ δ → |H g| ≤ E) (hA : 0 ≤ A) (hγ : 0 < γ)
    (hlim : ∀ᶠ m : ℕ in atTop, ∀ g, ‖g‖ ≤ δ →
      |∑ i ∈ T, Q i m g - H g| ≤ A * Real.exp (-(γ * (m : ℝ) ^ 2))) (J : ℕ) :
    ∃ Λ, Moderate Λ ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N →
      |localMean δ H (mesh N) - ∑ i ∈ T, (Real.pi ^ (r / 2 : ℝ))⁻¹ *
        ∫ g, Real.exp (-‖g‖ ^ 2) * Q i m (mesh N • g)| ≤ Λ m * mesh N ^ (J + 1) := by
  classical
  have hπ := Real.pi_pos
  set p : ℝ := (Real.pi ^ (r / 2 : ℝ))⁻¹
  have hp : 0 < p := by positivity
  obtain ⟨m₁, h1⟩ := hρM.eventually_mesh_le J one_pos
  obtain ⟨C₁, hC₁, h2⟩ := exists_tail_le J 0 hγ
  obtain ⟨C₂, hC₂, h3⟩ := exists_tail_le J 0 (by positivity : 0 < δ ^ 2 / 2)
  obtain ⟨m₂, h4⟩ := (moderate_id.pow 2).eventually_mesh_le J one_pos
  have hG : Integrable fun g : EuclideanSpace ℝ (Fin r) => Real.exp (-‖g‖ ^ 2) := by
    have h := (integral_gaussian_linear (r := r) one_pos 0).1
    simpa using h
  set I := ∫ g : EuclideanSpace ℝ (Fin r), Real.exp (-‖g‖ ^ 2) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun g => (Real.exp_pos _).le
  refine ⟨fun m => p * (A * C₁ * I + #T * (C₂ * |M m|)), (moderate_const _).mul
    ((moderate_const _).add ((moderate_const _).mul ((moderate_const _).mul
      ⟨hM.choose, hM.choose_spec.choose, hM.choose_spec.choose_spec.1, fun m =>
        (abs_abs _).le.trans (hM.choose_spec.choose_spec.2 m)⟩))), ?_⟩
  filter_upwards [eventually_ge_atTop m₁, eventually_ge_atTop m₂, hlim] with m hm1 hm2 hlim N hN
  have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
  set x := mesh N with hx
  have hx0 : 0 < x := mesh_pos hN0
  have hxρ : x ^ 2 ≤ ρ m := by
    have h := h1 m hm1 N hN
    rw [abs_of_pos (inv_pos.mpr (hρ m)), inv_mul_le_iff₀ (hρ m), mul_one] at h
    exact (pow_le_of_le_one hx0.le (mesh_le_one N) two_ne_zero).trans h
  have hmN : (m : ℝ) ^ 2 ≤ N := by
    have h := h4 m hm2 N hN
    rw [abs_of_nonneg (sq_nonneg _)] at h
    exact le_of_mul_mesh_le hN0 h
  let L : EuclideanSpace ℝ (Fin r) → ℝ := fun g =>
    Real.exp (-‖g‖ ^ 2) * (if ‖x • g‖ ≤ δ then H (x • g) else 0)
  let S : EuclideanSpace ℝ (Fin r) → ℝ := fun g =>
    ∑ i ∈ T, Real.exp (-‖g‖ ^ 2) * Q i m (x • g)
  have hLm : Measurable L := by
    refine (by fun_prop : Measurable fun g : EuclideanSpace ℝ (Fin r) => Real.exp (-‖g‖ ^ 2)).mul
      (Measurable.ite ?_ (hH.comp (measurable_const_smul x)) measurable_const)
    exact measurableSet_le (by fun_prop) measurable_const
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hHb 0 (by simpa using hδ.le))
  have hLi : Integrable L := by
    refine (hG.mul_const E).mono' hLm.aestronglyMeasurable (Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    split_ifs with h
    · exact hHb _ h
    · rwa [abs_zero]
  have hSi : Integrable S := integrable_finsetSum _ fun i hi => hint i hi m x hxρ
  let W : EuclideanSpace ℝ (Fin r) → ℝ := fun g =>
    A * Real.exp (-(γ * (m : ℝ) ^ 2)) * Real.exp (-‖g‖ ^ 2) +
      Real.exp (-(δ ^ 2 / 2 * (m : ℝ) ^ 2)) *
        ∑ i ∈ T, Real.exp (-(1 / 2 * ‖g‖ ^ 2)) * Q i m (x • g)
  have hWi : Integrable W := (hG.const_mul _).add
    ((integrable_finsetSum _ fun i hi => (hwide i hi m x hxρ).1).const_mul _)
  have hpoint (g : EuclideanSpace ℝ (Fin r)) : ‖L g - S g‖ ≤ W g := by
    have h5 : S g = Real.exp (-‖g‖ ^ 2) * ∑ i ∈ T, Q i m (x • g) := (mul_sum _ _ _).symm
    have h6 : 0 ≤ ∑ i ∈ T, Q i m (x • g) := sum_nonneg fun i _ => hQ0 i m _
    have h7 : ∑ i ∈ T, Real.exp (-(1 / 2 * ‖g‖ ^ 2)) * Q i m (x • g) =
        Real.exp (-(1 / 2 * ‖g‖ ^ 2)) * ∑ i ∈ T, Q i m (x • g) := (mul_sum _ _ _).symm
    simp only [L, W]
    rw [h5, h7, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he := Real.exp_pos (-‖g‖ ^ 2)
    split_ifs with h
    · have h8 := hlim _ h
      rw [abs_sub_comm] at h8
      refine (mul_le_mul_of_nonneg_left h8 he.le).trans ?_
      have : 0 ≤ Real.exp (-(δ ^ 2 / 2 * (m : ℝ) ^ 2)) * (Real.exp (-(1 / 2 * ‖g‖ ^ 2)) *
        ∑ i ∈ T, Q i m (x • g)) := by positivity
      linarith
    · rw [zero_sub, abs_neg, abs_of_nonneg h6]
      have h9 : Real.exp (-‖g‖ ^ 2) ≤ Real.exp (-(δ ^ 2 / 2 * (m : ℝ) ^ 2)) *
          Real.exp (-(1 / 2 * ‖g‖ ^ 2)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h10 := pow_le_pow_left₀ hδ.le (not_le.mp h).le 2
        rw [norm_smul, Real.norm_of_nonneg hx0.le, mul_pow, hx, mesh_sq,
          inv_mul_eq_div, le_div_iff₀ (by exact_mod_cast hN0)] at h10
        nlinarith [mul_le_mul_of_nonneg_left hmN (sq_nonneg δ)]
      have h11 := mul_le_mul_of_nonneg_right h9 h6
      have : 0 ≤ A * Real.exp (-(γ * (m : ℝ) ^ 2)) * Real.exp (-‖g‖ ^ 2) := by positivity
      rw [mul_assoc] at h11
      linarith
  have h12 : ∑ i ∈ T, p * ∫ g, Real.exp (-‖g‖ ^ 2) * Q i m (x • g) = p * ∫ g, S g := by
    rw [← mul_sum, integral_finsetSum _ fun i hi => hint i hi m x hxρ]
  have h13 : localMean δ H x = p * ∫ g, L g := rfl
  rw [h12, h13, ← mul_sub, ← integral_sub hLi hSi, abs_mul, abs_of_pos hp, mul_assoc p]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  refine ((norm_integral_le_of_norm_le hWi (Eventually.of_forall hpoint))).trans ?_
  have h14 := h2 m N hN
  have h15 := h3 m N hN
  rw [pow_zero, mul_one] at h14 h15
  have h16 : ∫ g, W g ≤ A * Real.exp (-(γ * (m : ℝ) ^ 2)) * I +
      Real.exp (-(δ ^ 2 / 2 * (m : ℝ) ^ 2)) * (#T * |M m|) := by
    rw [integral_add (hG.const_mul _)
      ((integrable_finsetSum _ fun i hi => (hwide i hi m x hxρ).1).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i hi => (hwide i hi m x hxρ).1]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    refine (sum_le_card_nsmul _ _ |M m| fun i hi =>
      (hwide i hi m x hxρ).2.trans (le_abs_self _)).trans (le_of_eq (nsmul_eq_mul _ _))
  refine h16.trans ?_
  have hxJ : 0 ≤ x ^ (J + 1) := pow_nonneg hx0.le _
  calc _ ≤ A * (C₁ * x ^ (J + 1)) * I + C₂ * x ^ (J + 1) * (#T * |M m|) := by gcongr
    _ = _ := by ring

end HearingTetrahedra.LowContactFormula
