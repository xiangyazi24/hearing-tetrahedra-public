import HearingTetrahedra.LowContactFormula.BlockGerm
import HearingTetrahedra.LowContactFormula.OrderError

/-!
# Coefficients from the companions of the orders of maximal radius

The coefficients of the normalized moment are determined by the limit of the companions of the
orders of maximal radius on real drifts near zero, up to terms of the opposite parity.
-/

noncomputable section

open Filter Finset MeasureTheory Module Metric
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.LowContactFormula

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {r d : ℕ}

/-- **Coefficients from the limit of companions.** -/
theorem coefficient_of_series
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (T : Finset (Equiv.Perm (Fin n))) (k : Equiv.Perm (Fin n) → Fin (n + 1))
    {G : Equiv.Perm (Fin n) → ℕ → Finset (Fin (n + 1) → ℕ)} (hG : ∀ σ, Truncated (G σ))
    {e : Fin r → V} (he : Orthonormal ℝ e) {κ : ℝ} {H : EuclideanSpace ℝ (Fin r) → ℝ}
    (hH : Measurable H) {δ A E₀ γ : ℝ} (hδ : 0 < δ) (hHb : ∀ g, ‖g‖ ≤ δ → |H g| ≤ E₀) (hA : 0 ≤ A)
    (hγ : 0 < γ) (hlim : ∀ᶠ m : ℕ in atTop, ∀ g, ‖g‖ ≤ δ →
      |∑ σ ∈ T, orderCompanion (B σ) (k σ) (G σ) m (lift e g) - H g| ≤
        A * Real.exp (-(γ * (m : ℝ) ^ 2))) {u c b : ℕ → ℝ} {E : ℕ → ℕ → ℝ} (hE : OffParity r E)
    (hu : ∀ J, ∃ Λ, Moderate Λ ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N →
      |u N - ∑ σ ∈ T, mesh N ^ r * (κ * (orderSeries (B σ) (k σ) e (G σ) m
        ((mesh N ^ 2 : ℝ) : ℂ)).re) - E m N| ≤ Λ m * mesh N ^ (J + 1))
    (hc : ∀ J, ExpandsThrough u c J)
    (hbb : ∀ J, ExpandsThrough (fun N => κ * localMean δ H (mesh N)) b J) (i : ℕ) :
    c (r + 2 * i) = (-1) ^ i * b (2 * i) := by
  classical
  -- a common bound for the displacements
  choose D' hD' hq' using fun σ => exists_configShift_le (B σ) (k σ)
  set D := ∑ σ, D' σ with hDdef
  have hD : 0 ≤ D := sum_nonneg fun σ _ => hD' σ
  have hq (σ) (m : ℕ) (c) (hc : c ∈ G σ m) :
      ‖configShift (B σ) (k σ) c‖ ≤ D * ((m : ℝ) ^ 2 + 1) :=
    (hq' σ m c (hG σ m c hc)).trans (mul_le_mul_of_nonneg_right
      (single_le_sum (f := D') (fun σ _ => hD' σ) (mem_univ σ)) (by positivity))
  choose C₁ hC₁ h1 using fun σ => exists_orderSeries_bound (B σ) (k σ) (hG σ) he (hq σ)
  choose C₂ hC₂ h2 using fun σ => exists_orderCompanion_wide (B σ) (k σ) (hG σ) he (hq σ)
  let ρ := discRadius n D
  have hρ : ∀ m, 0 < ρ m := discRadius_pos n D
  have hρM : Moderate fun m => (ρ m)⁻¹ := moderate_inv_discRadius n D
  have hX : Moderate fun m : ℕ => ((m : ℝ) ^ 2 + 2) ^ (n + 1) :=
    ((moderate_id.pow 2).add (moderate_const 2)).pow _
  let Φ : ℕ → ℂ → ℂ := fun m t => (κ : ℂ) * ∑ σ ∈ T, orderSeries (B σ) (k σ) e (G σ) m t
  refine coefficient_of_companion (r := r) (Φ := Φ) (ρ := ρ)
    (M := fun m => |κ| * ∑ σ ∈ T, ((m : ℝ) ^ 2 + 2) ^ (n + 1) * C₁ σ) hρ hρM
    ((moderate_const _).mul (moderate_sum _ fun σ _ => hX.mul (moderate_const _)))
    (fun m => mul_nonneg (abs_nonneg _) (sum_nonneg fun σ _ => mul_nonneg (by positivity) (hC₁ σ)))
    (Eventually.of_forall fun m => ⟨?_, fun t ht => ?_⟩) hE (fun J => ?_) (fun J => ?_) hc hbb i
  · exact (DifferentiableOn.fun_sum fun σ _ => (h1 σ m).1).const_mul _
  · simp only [Φ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun σ _ =>
      (h1 σ m).2 t ht)) (abs_nonneg _)
  · obtain ⟨Λ, hΛ, h3⟩ := hu J
    refine ⟨Λ, hΛ, h3.mono fun m h3 N hN => ?_⟩
    have h7 : mesh N ^ r * (Φ m ((mesh N ^ 2 : ℝ) : ℂ)).re = ∑ σ ∈ T,
        mesh N ^ r * (κ * (orderSeries (B σ) (k σ) e (G σ) m ((mesh N ^ 2 : ℝ) : ℂ)).re) := by
      simp only [Φ]
      rw [Complex.re_ofReal_mul, Complex.re_sum, mul_sum, mul_sum]
    rw [h7]
    exact h3 N hN
  · obtain ⟨Λ, hΛ, h3⟩ := exists_companion_local T
      (Q := fun σ m g => orderCompanion (B σ) (k σ) (G σ) m (lift e g))
      (M := fun m => ((m : ℝ) ^ 2 + 2) ^ (n + 1) * ∑ σ, C₂ σ)
      (fun σ m g => orderCompanion_nonneg _ _ _ _ _) hρ hρM (hX.mul (moderate_const _))
      (fun σ _ m x hx => by
        have h := h2 σ m x hx
        simp only [lift_smul]
        exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (single_le_sum (f := C₂)
          (fun σ _ => hC₂ σ) (mem_univ σ)) (by positivity))⟩)
      (fun σ _ m x hx => by
        simp only [lift_smul]
        exact (orderSeries_neg (B σ) (k σ) (hG σ) he (hq σ) hx).1)
      hH hδ hHb hA hγ hlim J
    obtain ⟨m₁, h4⟩ := hρM.eventually_mesh_le J one_pos
    refine ⟨fun m => |κ| * Λ m, (moderate_const _).mul hΛ, ?_⟩
    filter_upwards [h3, eventually_ge_atTop m₁] with m h3 hm N hN
    have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
    have hx : mesh N ^ 2 ≤ ρ m := by
      have h := h4 m hm N hN
      rw [abs_of_pos (inv_pos.mpr (hρ m)), inv_mul_le_iff₀ (hρ m), mul_one] at h
      exact (pow_le_of_le_one (mesh_nonneg N) (mesh_le_one N) two_ne_zero).trans h
    have h5 : (Φ m ((-(mesh N ^ 2) : ℝ) : ℂ)).re = κ * ∑ σ ∈ T, (Real.pi ^ (r / 2 : ℝ))⁻¹ *
        ∫ g : EuclideanSpace ℝ (Fin r), Real.exp (-‖g‖ ^ 2) *
          orderCompanion (B σ) (k σ) (G σ) m (lift e (mesh N • g)) := by
      simp only [Φ]
      rw [Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      refine sum_congr rfl fun σ _ => ?_
      simp only [lift_smul]
      exact (orderSeries_neg (B σ) (k σ) (hG σ) he (hq σ) hx).2
    rw [h5, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h3 N hN) (abs_nonneg _)

/-- **The normalized moment as a sum over the orders of maximal radius.** -/
theorem exists_maximal_error (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (T : Finset (Equiv.Perm (Fin n))) (hT : ∀ σ ∈ T, (B σ).radius = R)
    (hT' : ∀ σ ∉ T, (B σ).radius < R) (J : ℕ) :
    ∃ Λ, Moderate Λ ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N →
      |normalizedMoment a R N - ∑ σ ∈ T, mesh N ^ n * ∑ g ∈ gapSet σ N,
        gapTerm a σ (B σ).radius m N g| ≤ Λ m * mesh N ^ (J + 1) := by
  classical
  have hR (σ) : (B σ).radius ≤ R := by
    by_cases h : σ ∈ T
    · exact (hT σ h).le
    · exact (hT' σ h).le
  obtain ⟨C₃, m₃, hC₃, h3⟩ := exists_moment_sum_error ha ha0 B hR J
  choose! C₄ hC₄ h5 using fun σ (hσ : σ ∈ univ \ T) =>
    exists_small_order ha (B σ) (hT' σ (mem_sdiff.mp hσ).2) J
  refine ⟨fun m => C₃ + ∑ σ ∈ univ \ T, C₄ σ, moderate_const _, ?_⟩
  filter_upwards [eventually_ge_atTop m₃, (eventually_all_finset (univ \ T)).mpr h5]
    with m hm h5 N hN
  have h6 := h3 m hm N hN
  rw [← sum_sdiff (subset_univ T)] at h6
  have h8 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ hσ => h5 σ hσ N hN)
  have h9 : ∑ σ ∈ T, mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ (B σ).radius m N g =
      ∑ σ ∈ T, mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ R m N g :=
    sum_congr rfl fun σ hσ => by rw [hT σ hσ]
  rw [h9, add_mul, sum_mul]
  rw [abs_le] at h6 h8 ⊢
  constructor <;> linarith [h6.1, h6.2, h8.1, h8.2]

/-- **Coefficients from the limit of the block sums.** -/
theorem coefficient_of_blocks (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (T : Finset (Equiv.Perm (Fin n))) (hT : ∀ σ ∈ T, (B σ).radius = R)
    (hT' : ∀ σ ∉ T, (B σ).radius < R) (k : Equiv.Perm (Fin n) → Fin (n + 1))
    (hk : ∀ σ ∈ T, 0 < (B σ).weight (k σ))
    (hs : ∀ σ ∈ T, ∀ l, (B σ).weight l = 0 → 0 < (B σ).slack l) {e : Fin r → V}
    (he : Orthonormal ℝ e) {κ : ℝ} {C c₀ b₀ : Equiv.Perm (Fin n) → ℝ}
    (F : ∀ σ ∈ T, FreeFrame (B σ) (k σ) d e κ (C σ) (c₀ σ) (b₀ σ))
    {H : EuclideanSpace ℝ (Fin r) → ℝ} (hH : Measurable H) {δ A E γ : ℝ} (hδ : 0 < δ)
    (hHb : ∀ g, ‖g‖ ≤ δ → |H g| ≤ E) (hA : 0 ≤ A) (hγ : 0 < γ)
    (hlim : ∀ᶠ m : ℕ in atTop, ∀ g, ‖g‖ ≤ δ →
      |∑ σ ∈ T, orderCompanion (B σ) (k σ) (configs (B σ)) m (lift e g) - H g| ≤
        A * Real.exp (-(γ * (m : ℝ) ^ 2))) {c b : ℕ → ℝ}
    (hc : ∀ J, ExpandsThrough (normalizedMoment a R) c J)
    (hbb : ∀ J, ExpandsThrough (fun N => κ * localMean δ H (mesh N)) b J) (i : ℕ) :
    c (r + 2 * i) = (-1) ^ i * b (2 * i) := by
  classical
  refine coefficient_of_series B T k (fun σ => truncated_configs (B σ)) he (κ := κ) hH hδ hHb hA hγ
    hlim (offParity_zero r) (fun J => ?_) hc hbb i
  obtain ⟨Λ₀, hΛ₀, h3⟩ := exists_maximal_error ha ha0 B T hT hT' J
  choose! Λ₁ hΛ₁ h4 using fun σ (hσ : σ ∈ T) =>
    exists_order_error ha hb (B σ) (hk σ hσ) (hs σ hσ) (F σ hσ) J
  refine ⟨fun m => Λ₀ m + ∑ σ ∈ T, Λ₁ σ m, hΛ₀.add (moderate_sum _ hΛ₁), ?_⟩
  filter_upwards [h3, (eventually_all_finset T).mpr h4] with m h3 h4 N hN
  rw [sub_zero, add_mul, sum_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (h3 N hN) ?_)
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ hσ => h4 σ hσ N hN)

end HearingTetrahedra.LowContactFormula
