import HearingTetrahedra.LowContactFormula.ConfigLattice

/-!
# Finite boxes in the lattice of one configuration

The values of a configuration have a Gaussian bound.  Hence the sum over a finite
part of the lattice which contains all points of moderate size agrees with the sum
over the full lattice up to a Gaussian tail.
-/

noncomputable section

open MeasureTheory Module
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I] {r : ℕ}

theorem configValue_nonneg (K : ℕ) (a : I → V) (S : I → ℕ) (θ : V) (P N : ℕ) (z : V) :
    0 ≤ configValue K a S θ P N z := mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg

/-- The variance factor lies between one and two. -/
theorem normFactor_bounds {P N : ℕ} (hPN : P * mesh N ^ 2 ≤ 1 / 2) :
    1 ≤ normFactor P N ∧ normFactor P N ≤ 2 := by
  have h1 : 0 < 1 - P * mesh N ^ 2 := by linarith
  have h0 : 0 < normFactor P N := inv_pos.mpr (Real.sqrt_pos.mpr h1)
  have h2 := normFactor_sq hPN
  have h3 : 0 ≤ P * mesh N ^ 2 := by positivity
  constructor
  · by_contra h
    nlinarith [mul_pos h0 h0]
  · by_contra h
    nlinarith [mul_pos h0 h0]

/-- **Gaussian bound for the values of a configuration.** -/
theorem exists_configValue_le (a : I → V) (θ : V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K P N : ℕ) (S : I → ℕ)
    (z : V), 0 < P → P * mesh N ^ 2 ≤ 1 / 6 →
      configValue K a S θ P N z ≤ C * Real.exp (-(‖z‖ ^ 2 / 2)) := by
  obtain ⟨C, hC, h⟩ := exists_weightData a θ
  refine ⟨2 ^ finrank ℝ V * C, by positivity, fun K P N S z hP hPN => ?_⟩
  have hPN' : P * mesh N ^ 2 ≤ 1 / 2 := by linarith
  obtain ⟨hfin, W, hv, hw⟩ := h K P S hP
  obtain ⟨h1, h2⟩ := normFactor_bounds hPN'
  set φ := normFactor P N
  have hφ : 1 ≤ φ ^ 2 := one_le_pow₀ h1
  have hI := W.integrable
  have hIle := W.integral_le
  rw [hv, hw] at hI hIle
  rw [configValue_gaussian a S θ hPN' hfin]
  have key : ∫ ω, Real.exp (-(φ ^ 2 * ‖z - mesh N • halfTotal P ω‖ ^ 2)) *
      (shortRecord K a S θ ω).toReal ∂bridgeProb V ≤ Real.exp (-(‖z‖ ^ 2 / 2)) * C := by
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
      mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) (hI.const_mul _)
        (Filter.Eventually.of_forall fun ω => ?_)).trans
          (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hIle (Real.exp_pos _).le)
    beta_reduce
    rw [mul_comm (shortRecord K a S θ ω).toReal, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
    have h3 : ‖mesh N • halfTotal P ω‖ ^ 2 ≤ ∑ c, total P ω c ^ 2 / 6 := by
      have h5 : 0 ≤ ∑ c, total (V := V) P ω c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_halfTotal, ← Finset.sum_div]
      nlinarith [mul_le_mul_of_nonneg_right hPN h5]
    have h4 : ‖z‖ ^ 2 ≤ 2 * ‖z - mesh N • halfTotal P ω‖ ^ 2 + 2 * ‖mesh N • halfTotal P ω‖ ^ 2 :=
        by
      have h5 := norm_add_le (z - mesh N • halfTotal P ω) (mesh N • halfTotal P ω)
      rw [sub_add_cancel] at h5
      nlinarith [pow_le_pow_left₀ (norm_nonneg z) h5 2,
        sq_nonneg (‖z - mesh N • halfTotal P ω‖ - ‖mesh N • halfTotal P ω‖)]
    nlinarith [mul_le_mul_of_nonneg_right hφ (sq_nonneg ‖z - mesh N • halfTotal P ω‖)]
  have h0 : 0 ≤ ∫ ω, Real.exp (-(φ ^ 2 * ‖z - mesh N • halfTotal P ω‖ ^ 2)) *
      (shortRecord K a S θ ω).toReal ∂bridgeProb V :=
    integral_nonneg fun ω => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  calc _ ≤ 2 ^ finrank ℝ V * (Real.exp (-(‖z‖ ^ 2 / 2)) * C) :=
        mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans h1) h2 _) key h0 (by positivity)
    _ = _ := by ring

/-- The series of a configuration is bounded at the inverse lengths. -/
theorem exists_configSeries_le (a : I → V) (θ : V) (e : Fin r → V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K P N : ℕ) (S : I → ℕ) (q : V), 0 < P → P * mesh N ^ 2 ≤ 1 / 2 →
      0 ≤ (configSeries e K P a S θ q ((mesh N ^ 2 : ℝ) : ℂ)).re ∧
        (configSeries e K P a S θ q ((mesh N ^ 2 : ℝ) : ℂ)).re ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_weightData a θ
  refine ⟨2 ^ r * C, by positivity, fun K P N S q hP hPN => ?_⟩
  obtain ⟨h1, h2⟩ := normFactor_bounds hPN
  have h1' : 0 ≤ normFactor P N := zero_le_one.trans h1
  obtain ⟨-, W, hv, hw⟩ := h K P S hP
  have hI := W.integrable
  have hIle := W.integral_le
  rw [hw] at hI hIle
  have hle (ω : BridgeSpace V) : Real.exp (-(normFactor P N ^ 2 * mesh N ^ 2 *
      transverseSq e P q ω)) * recordWeight K a S θ ω ≤
        (shortRecord K a S θ ω).toReal * Real.exp (∑ c, W.vec ω c ^ 2 / 6) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
    have h3 : 0 ≤ normFactor P N ^ 2 * mesh N ^ 2 * transverseSq e P q ω := by
      unfold transverseSq
      positivity
    have h4 : 0 ≤ ∑ c, W.vec ω c ^ 2 / 6 := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have h0 : 0 ≤ ∫ ω, Real.exp (-(normFactor P N ^ 2 * mesh N ^ 2 * transverseSq e P q ω)) *
      recordWeight K a S θ ω ∂bridgeProb V :=
    integral_nonneg fun ω => mul_nonneg (Real.exp_pos _).le (recordWeight_nonneg K a S θ ω)
  rw [configSeries_re e K hPN, Complex.ofReal_re]
  refine ⟨mul_nonneg (pow_nonneg h1' _) h0, ?_⟩
  exact mul_le_mul (pow_le_pow_left₀ h1' h2 _) ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun ω => mul_nonneg (Real.exp_pos _).le
      (recordWeight_nonneg K a S θ ω)) hI (Filter.Eventually.of_forall hle)).trans hIle) h0
        (by positivity)

/-- **Finite boxes.**  The sum over a finite part of the lattice which contains all points of norm
less than `L` follows the series of the configuration. -/
theorem exists_box_error {J : Type*} [Countable J] {p : J → V} {e : Fin r → V} {d : ℕ}
    {κ C c b₀ : ℝ} (hL : LatticeLaw p e d κ C c b₀) (hd : finrank ℝ V = d + r) (a : I → V)
    (θ : V) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (K P N : ℕ) (S : I → ℕ) (q : V) (L : ℝ) (G : Finset J),
      0 < P → 0 < N → P * mesh N ^ 2 ≤ 1 / 6 → 2 * mesh N ^ 2 ≤ b₀ → 0 ≤ L →
        (∀ j ∉ G, L ≤ ‖mesh N • (p j + q)‖) →
          |mesh N ^ d * ∑ j ∈ G, configValue K a S θ P N (mesh N • (p j + q)) -
            κ * (configSeries e K P a S θ q ((mesh N ^ 2 : ℝ) : ℂ)).re| ≤
              C' * (Real.exp (-(c / 2 * N)) + Real.exp (-(L ^ 2 / 4))) := by
  classical
  obtain ⟨C₁, hC₁, h1⟩ := exists_configValue_le a θ
  obtain ⟨C₂, hC₂, h2⟩ := exists_configSeries_le a θ e
  have hκ := hL.density_pos
  have hC := hL.const_nonneg
  refine ⟨κ * C₂ * C + C₁ * (κ * 2 ^ d * (1 + C)), by positivity,
    fun K P N S q L G hP hN hPN hb hL0 hG => ?_⟩
  have hPN' : P * mesh N ^ 2 ≤ 1 / 2 := by linarith
  set x := mesh N with hx
  have hx0 : 0 < x := mesh_pos hN
  obtain ⟨hs, hlaw⟩ := tsum_configValue hL hd hP hN hPN' hb a S θ q
  obtain ⟨hA0, hA⟩ := h2 K P N S q hP hPN'
  set A := (configSeries e K P a S θ q ((x ^ 2 : ℝ) : ℂ)).re
  let f : J → ℝ := fun j => configValue K a S θ P N (x • (p j + q))
  have hb' : 0 < x ^ 2 / 4 := by positivity
  have hb'' : x ^ 2 / 4 ≤ b₀ := by nlinarith [sq_nonneg x]
  have hroot : (√(x ^ 2 / 4))⁻¹ = 2 * x⁻¹ := by
    rw [show x ^ 2 / 4 = (x / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    field_simp
  let g : J → ℝ := fun j => Real.exp (-(x ^ 2 / 4 * ‖p j + q‖ ^ 2))
  have hgs : Summable g := hL.summable _ hb' q
  have hgt : ∑' j, g j ≤ κ * (2 * x⁻¹) ^ d * (1 + C) := by
    have h3 := (abs_le.mp (hL.law _ hb' hb'' q)).2
    rw [hroot] at h3
    set E := Real.exp (-(x ^ 2 / 4 * ‖transverse e q‖ ^ 2)) with hE
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hF1 : Real.exp (-(c / (x ^ 2 / 4))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hL.rate_pos.le hb'.le))
    have hB : 0 ≤ κ * (2 * x⁻¹) ^ d := by positivity
    have h4 : κ * (2 * x⁻¹) ^ d * E ≤ κ * (2 * x⁻¹) ^ d := mul_le_of_le_one_right hB hE1
    have h5 : κ * (2 * x⁻¹) ^ d * E * (C * Real.exp (-(c / (x ^ 2 / 4)))) ≤
        κ * (2 * x⁻¹) ^ d * C := mul_le_mul h4 (mul_le_of_le_one_right hC hF1)
          (mul_nonneg hC (Real.exp_pos _).le) hB
    change ∑' j, g j - _ ≤ _ at h3
    linarith
  have hfg (j : J) : 0 ≤ f j - (if j ∈ G then f j else 0) ∧
      f j - (if j ∈ G then f j else 0) ≤ C₁ * Real.exp (-(L ^ 2 / 4)) * g j := by
    split_ifs with hj
    · rw [sub_self]
      exact ⟨le_rfl, by positivity⟩
    · rw [sub_zero]
      refine ⟨configValue_nonneg _ _ _ _ _ _ _, (h1 K P N S _ hP hPN).trans ?_⟩
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁
      have h3 := pow_le_pow_left₀ hL0 (hG j hj) 2
      have h4 : ‖x • (p j + q)‖ ^ 2 = x ^ 2 * ‖p j + q‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [h4] at h3 ⊢
      linarith
  have hG' : HasSum (fun j => if j ∈ G then f j else 0) (∑ j ∈ G, f j) := by
    have h3 : HasSum (fun j => if j ∈ G then f j else 0) (∑ j ∈ G, if j ∈ G then f j else 0) :=
      hasSum_sum_of_ne_finset_zero fun j hj => if_neg hj
    rwa [Finset.sum_congr rfl fun j hj => if_pos hj] at h3
  have hdiff := hs.hasSum.sub hG'
  have hle := hasSum_le (fun j => (hfg j).2) hdiff (hgs.hasSum.mul_left _)
  have hge := hdiff.nonneg fun j => (hfg j).1
  have hxd : 0 < x ^ d := pow_pos hx0 d
  have hcancel : x ^ d * x⁻¹ ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0.ne', one_pow]
  have h6 : |x ^ d * ∑ j ∈ G, f j - x ^ d * ∑' j, f j| ≤
      C₁ * (κ * 2 ^ d * (1 + C)) * Real.exp (-(L ^ 2 / 4)) := by
    rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos hxd, abs_of_nonneg hge]
    calc x ^ d * (∑' j, f j - ∑ j ∈ G, f j) ≤
          x ^ d * (C₁ * Real.exp (-(L ^ 2 / 4)) * (κ * (2 * x⁻¹) ^ d * (1 + C))) :=
          mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left hgt (by positivity)))
            hxd.le
      _ = x ^ d * x⁻¹ ^ d * (C₁ * (κ * 2 ^ d * (1 + C)) * Real.exp (-(L ^ 2 / 4))) := by
          rw [mul_pow]
          ring
      _ = _ := by rw [hcancel, one_mul]
  have hexp : c / (2 * x ^ 2) = c / 2 * N := by
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [hx, mesh_sq]
    field_simp
  have h7 : |x ^ d * ∑' j, f j - κ * A| ≤ κ * C₂ * C * Real.exp (-(c / 2 * N)) := by
    have h8 : x ^ d * ∑' j, f j - κ * A = x ^ d * (∑' j, f j - κ * x⁻¹ ^ d * A) := by
      linear_combination (κ * A) * hcancel
    rw [h8, abs_mul, abs_of_pos hxd]
    refine (mul_le_mul_of_nonneg_left hlaw hxd.le).trans ?_
    rw [hexp]
    calc x ^ d * (κ * x⁻¹ ^ d * A * (C * Real.exp (-(c / 2 * N)))) =
          x ^ d * x⁻¹ ^ d * (κ * A * (C * Real.exp (-(c / 2 * N)))) := by ring
      _ = κ * A * (C * Real.exp (-(c / 2 * N))) := by rw [hcancel, one_mul]
      _ ≤ κ * C₂ * (C * Real.exp (-(c / 2 * N))) := by gcongr
      _ = _ := by ring
  refine (abs_sub_le _ (x ^ d * ∑' j, f j) _).trans ((add_le_add h6 h7).trans ?_)
  have h9 : 0 ≤ κ * C₂ * C * Real.exp (-(L ^ 2 / 4)) := by positivity
  have h10 : 0 ≤ C₁ * (κ * 2 ^ d * (1 + C)) * Real.exp (-(c / 2 * N)) := by positivity
  nlinarith

end HearingTetrahedra.LowContactFormula
