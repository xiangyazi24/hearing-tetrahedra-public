import HearingTetrahedra.InsertionGerm.WeightedExpansion
import HearingTetrahedra.LowContactFormula.ConfigLattice
import HearingTetrahedra.LowContactFormula.HalfProduct

/-!
# Means of the deviation of a half-line sum

Averaged over the short path, the deviation of a half-line sum from half of the sum over the line,
times a transverse Gaussian, is a polynomial in even powers of the mesh, up to an error with a
constant that is polynomial in the length of the path.
-/

noncomputable section

open Finset MeasureTheory Module
open scoped RealInnerProductSpace Nat

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm InsertionGerm

/-- A finite sum of monomials, sorted by the exponent. -/
private theorem sum_monomials {ι : Type*} (s : Finset ι) (f : ι → ℕ) (g : ι → ℝ) (t : ℝ) (J : ℕ) :
    ∑ j ∈ range (J + 1), (∑ i ∈ s, if f i = j then g i else 0) * t ^ j =
      ∑ i ∈ s, if f i < J + 1 then g i * t ^ f i else 0 := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq]
  simp only [mem_range]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- The mean of the deviation over the short path. -/
def deviationMean (K P : ℕ) (a : I → V) (S : I → ℕ) (θ e₀ e₁ : V) (ℓ q₀ A t : ℝ) : ℝ :=
  ∫ ω, recordWeight K a S θ ω * halfDeviation ℓ P (q₀ - ⟪halfTotal P ω, e₀⟫)
    (A - ⟪halfTotal P ω, e₁⟫ / ℓ) t ∂bridgeProb V

/-- The growth of the two arguments of the deviation. -/
private theorem exists_growth {ℓ D : ℝ} (hℓ : 0 < ℓ) (hD : 0 ≤ D) (k : ℕ) : ∃ Γ : ℝ, 0 ≤ Γ ∧
    ∀ P q₀ A h h₀ h₁ Q : ℝ, 1 ≤ P → |q₀| ≤ D * P → |A| ≤ D * P → |h₀| ≤ |h| → |h₁| ≤ |h| →
      h ^ 2 ≤ P / 2 * Q → ∃ Z : ℝ, 1 + |q₀ - h₀| ≤ Z ∧ 1 + |A - h₁ / ℓ| ≤ Z ∧
        ∀ t : ℝ, 0 ≤ t → P * t ≤ 1 / 2 → Z ^ k * Real.exp (2 * ℓ * t * (1 + |A - h₁ / ℓ|)) ≤
          Γ * (1 + P) ^ k * Real.exp (Q / 6) := by
  let B := 1 + D + ℓ * (1 + D)
  have hℓi : 0 < ℓ⁻¹ := inv_pos.mpr hℓ
  refine ⟨(1 + ℓ⁻¹) ^ k * (k ! * Real.exp ((1 + 1) * B + 3 / 2 * (1 + 1) ^ 2)), by positivity,
    fun P q₀ A h h₀ h₁ Q hP hq₀ hA hh₀ hh₁ hQ => ?_⟩
  have hP0 : 0 ≤ P := by linarith
  set u := D * P + ℓ * ((1 + D) * P) with hu'
  have hu : 0 ≤ u := by positivity
  have huP : 1 + u ≤ B * P := by
    simp only [B, hu']
    linarith
  have hs : ℓ * (1 + |A - h₁ / ℓ|) ≤ u + |h| := by
    have h1 := abs_sub A (h₁ / ℓ)
    rw [abs_div, abs_of_pos hℓ] at h1
    have h2 : ℓ * (|h₁| / ℓ) = |h₁| := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hℓ.le
    have h4 := mul_le_mul_of_nonneg_left hA hℓ.le
    have h5 := mul_le_mul_of_nonneg_left hP hℓ.le
    have h6 : 0 ≤ D * P := by positivity
    rw [mul_add, h2] at h3
    simp only [hu']
    linarith
  have hw : 0 ≤ 1 + u + |h| := by positivity
  refine ⟨(1 + ℓ⁻¹) * (1 + u + |h|), ?_, ?_, fun t ht hPt => ?_⟩
  · have h1 := abs_sub q₀ h₀
    have h2 : 0 ≤ ℓ * ((1 + D) * P) := by positivity
    refine le_trans ?_ (le_mul_of_one_le_left hw (by linarith))
    simp only [hu']
    linarith
  · have h1 : 1 + |A - h₁ / ℓ| ≤ ℓ⁻¹ * (u + |h|) := by
      rw [inv_mul_eq_div, le_div_iff₀' hℓ]
      exact hs
    exact h1.trans (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  · have h1 := growth_mul_exp_le k hP hu huP zero_le_one (x := 2 * t) (by linarith) hQ
    have h2 : Real.exp (2 * ℓ * t * (1 + |A - h₁ / ℓ|)) ≤ Real.exp (2 * t * (u + |h|)) := by
      refine Real.exp_le_exp.mpr ?_
      have h3 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * t)
      linarith
    have h3 : P ^ k ≤ (1 + P) ^ k := pow_le_pow_left₀ hP0 (by linarith) _
    rw [mul_pow, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (pow_nonneg hw k))
      (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3
      ?_) (Real.exp_pos _).le) (by positivity)).trans (le_of_eq (by ring))
    positivity

/-- The expansion of the deviation with bounds by a Gaussian weight. -/
private theorem exists_deviation_pointwise {ℓ D : ℝ} (hℓ : 0 < ℓ) (hD : 0 ≤ D) (M : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ P q₀ A h h₀ h₁ Q : ℝ, 1 ≤ P → |q₀| ≤ D * P → |A| ≤ D * P →
      |h₀| ≤ |h| → |h₁| ≤ |h| → h ^ 2 ≤ P / 2 * Q →
        (∀ i, |deviationCoeff M ℓ P (q₀ - h₀) (A - h₁ / ℓ) i| ≤
          C * (1 + P) ^ k * Real.exp (Q / 6)) ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) 1, P * t ≤ 1 / 2 → 2 * ℓ * t ≤ 1 →
          |halfDeviation ℓ P (q₀ - h₀) (A - h₁ / ℓ) t - ∑ i ∈ range M ×ˢ range M,
            heatFactor i.1 * heatFactor i.2 * t ^ (2 * (i.1 + i.2) + 2) *
              deviationCoeff M ℓ P (q₀ - h₀) (A - h₁ / ℓ) i| ≤
                C * (1 + P) ^ k * t ^ M * Real.exp (Q / 6) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_deviation_expansion hℓ M
  obtain ⟨Γ, hΓ, hg⟩ := exists_growth hℓ hD (4 * M + 2)
  refine ⟨C₀ * Γ, 2 * M + 2 + (4 * M + 2), by positivity,
    fun P q₀ A h h₀ h₁ Q hP hq₀ hA hh₀ hh₁ hQ => ?_⟩
  obtain ⟨Z, z₁, z₂, hZ⟩ := hg P q₀ A h h₀ h₁ Q hP hq₀ hA hh₀ hh₁ hQ
  obtain ⟨k₁, k₂⟩ := h0 P _ _ Z hP z₁ z₂
  have hP0 : 0 ≤ P := by linarith
  have e1 (x : ℝ) : C₀ * ((1 + P) ^ (2 * M + 2) * (Γ * (1 + P) ^ (4 * M + 2) *
      Real.exp (Q / 6))) * x = C₀ * Γ * (1 + P) ^ (2 * M + 2 + (4 * M + 2)) * x *
        Real.exp (Q / 6) := by
    rw [pow_add (1 + P) (2 * M + 2) (4 * M + 2)]
    ring
  constructor
  · intro i
    have h1 := hZ 0 le_rfl (by norm_num)
    rw [mul_zero, zero_mul, Real.exp_zero, mul_one] at h1
    refine (k₁ i).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
      (by positivity)) hC₀).trans (le_of_eq ?_))
    have := e1 1
    rwa [mul_one, mul_one] at this
  · intro t ht hPt hℓt
    have ht0 := ht.1.le
    have hPt2 : P * t ^ 2 ≤ 1 / 2 := by
      have h1 : P * t ^ 2 ≤ P * t := by
        rw [pow_two, ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) ht.2
      linarith
    refine (k₂ t _ ht hPt2 hℓt le_rfl).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hZ t ht0 hPt)
      (by positivity : 0 ≤ (1 + P) ^ (2 * M + 2))) hC₀
    rw [← mul_assoc ((1 + P) ^ (2 * M + 2))] at h1
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [e1]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (Real.exp_pos _).le
    exact pow_le_pow_of_le_one ht0 ht.2 (by omega)

/-- The monomials beyond the degree are part of the error. -/
private theorem abs_sum_sub_monomials_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) (h v : ι → ℝ)
    {t X : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (J : ℕ) (hX : 0 ≤ X) (hv : ∀ i, |v i| ≤ X) :
    |∑ i ∈ s, h i * t ^ f i * v i -
      ∑ j ∈ range (J + 1), (∑ i ∈ s, if f i = j then h i * v i else 0) * t ^ j| ≤
        (∑ i ∈ s, |h i|) * (X * t ^ (J + 1)) := by
  rw [sum_monomials s f (fun i => h i * v i) t J, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  split_ifs with hi
  · rw [show h i * t ^ f i * v i - h i * v i * t ^ f i = 0 by ring, abs_zero]
    positivity
  · rw [sub_zero, mul_assoc, abs_mul, abs_mul (t ^ _), abs_of_nonneg (pow_nonneg ht0 _),
      mul_comm (t ^ _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hv i)
      (pow_le_pow_of_le_one ht0 ht1 (not_lt.mp hi)) (by positivity) hX) (abs_nonneg _)

/-- **The mean of the deviation has an even expansion.** -/
theorem exists_deviationMean_even (a : I → V) (θ : V) {e₀ e₁ : V} (he₀ : ‖e₀‖ = 1)
    (he₁ : ‖e₁‖ = 1) {ℓ D : ℝ} (hℓ : 0 < ℓ) (hD : 0 ≤ D) (J : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (K P : ℕ) (S : I → ℕ) (q₀ A : ℝ), 0 < P → |q₀| ≤ D * P →
      |A| ≤ D * P → ∃ p : ℕ → ℝ, (∀ j, j % 2 = 1 → p j = 0) ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) 1, P * t ≤ 1 / 2 → 2 * ℓ * t ≤ 1 →
          |deviationMean K P a S θ e₀ e₁ ℓ q₀ A t - ∑ j ∈ range (J + 1), p j * t ^ j| ≤
            C * (1 + (P : ℝ)) ^ k * t ^ (J + 1) := by
  classical
  obtain ⟨CW, hCW, hW⟩ := exists_weightData a θ
  obtain ⟨C₀, k, hC₀, h0⟩ := exists_deviation_pointwise hℓ hD (J + 1)
  set T := range (J + 1) ×ˢ range (J + 1) with hT
  let H := ∑ i ∈ T, |heatFactor i.1 * heatFactor i.2|
  have hH : 0 ≤ H := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C₀ * CW * (1 + H), k, by positivity, fun K P S q₀ A hP hq₀ hA => ?_⟩
  obtain ⟨-, W, hvec, hweight⟩ := hW K P S hP
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  borelize V
  have hin (e : V) : Measurable fun ω : BridgeSpace V => ⟪halfTotal P ω, e⟫ :=
    (continuous_id.inner continuous_const).measurable.comp (measurable_halfTotal P)
  let y : BridgeSpace V → ℝ := fun ω => q₀ - ⟪halfTotal P ω, e₀⟫
  let s : BridgeSpace V → ℝ := fun ω => A - ⟪halfTotal P ω, e₁⟫ / ℓ
  have hy : Measurable y := (hin e₀).const_sub _
  have hs : Measurable s := ((hin e₁).div_const _).const_sub _
  let κ : ℕ × ℕ → BridgeSpace V → ℝ := fun i ω => deviationCoeff (J + 1) ℓ P (y ω) (s ω) i
  have hinner (ω) {e : V} (he : ‖e‖ = 1) : |⟪halfTotal P ω, e⟫| ≤ |‖halfTotal P ω‖| := by
    rw [abs_of_nonneg (norm_nonneg _)]
    simpa [he] using abs_real_inner_le_norm (halfTotal P ω) e
  have hpt (ω) := h0 P q₀ A ‖halfTotal P ω‖ _ _ (∑ c, W.vec ω c ^ 2) hP1 hq₀ hA (hinner ω he₀)
    (hinner ω he₁) (by rw [hvec, norm_sq_halfTotal])
  have hE (ω) : Real.exp ((∑ c, W.vec ω c ^ 2) / 6) = Real.exp (∑ c, W.vec ω c ^ 2 / 6) := by
    rw [sum_div]
  set A₀ := C₀ * (1 + (P : ℝ)) ^ k with hA₀'
  have hA₀ : 0 ≤ A₀ := by positivity
  have hκ (i) (ω) : |κ i ω| ≤ A₀ * Real.exp (∑ c, W.vec ω c ^ 2 / 6) := by
    rw [← hE]
    exact (hpt ω).1 i
  have hκm (i) : Measurable (κ i) :=
    ((measurable_nearCoeff (J + 1) P _).comp hy).mul ((measurable_farCoeff (J + 1) ℓ P _).comp hs)
  let v : ℕ × ℕ → ℝ := fun i => ∫ ω, W.weight ω * κ i ω ∂bridgeProb V
  have hv (i) : |v i| ≤ A₀ * CW := (W.integrable_mul (hκm i) hA₀ (hκ i)).2
  refine ⟨fun j => ∑ i ∈ T, if 2 * (i.1 + i.2) + 2 = j then heatFactor i.1 * heatFactor i.2 * v i
    else 0, fun j hj => sum_eq_zero fun i _ => if_neg (by omega), fun t ht hPt hℓt => ?_⟩
  have ht0 := ht.1.le
  have hfm : Measurable fun ω => halfDeviation ℓ P (y ω) (s ω) t := by
    refine ((measurable_nearGauss P t).comp hy).mul (Measurable.sub_const ?_ _)
    refine (measurable_farGauss_shift hℓ ht.1 ?_).comp hs
    have h1 : P * t ^ 2 ≤ P * t := by
      rw [pow_two, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) ht.2
    linarith
  have hmain := abs_mean_sub_le W T (f := fun ω => halfDeviation ℓ P (y ω) (s ω) t) (κ := κ)
    (fun i => heatFactor i.1 * heatFactor i.2 * t ^ (2 * (i.1 + i.2) + 2)) hfm (fun i _ => hκm i)
    (A := A₀ * t ^ (J + 1)) (A' := A₀) (by positivity) hA₀ (fun i _ => hκ i) fun ω => by
      rw [← hE]
      exact (hpt ω).2 t ht hPt hℓt
  have hrest := abs_sum_sub_monomials_le T (fun i => 2 * (i.1 + i.2) + 2)
    (fun i => heatFactor i.1 * heatFactor i.2) v ht0 ht.2 J (mul_nonneg hA₀ hCW) hv
  have hdef : deviationMean K P a S θ e₀ e₁ ℓ q₀ A t =
      ∫ ω, W.weight ω * halfDeviation ℓ P (y ω) (s ω) t ∂bridgeProb V := by
    rw [deviationMean]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [hweight, recordWeight]
  rw [hdef]
  refine (abs_sub_le _ _ _).trans ((add_le_add hmain hrest).trans (le_of_eq ?_))
  simp only [H]
  ring

end HearingTetrahedra.LowContactFormula
