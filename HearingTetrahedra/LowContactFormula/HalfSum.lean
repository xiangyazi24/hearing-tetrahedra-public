import HearingTetrahedra.LowContactFormula.HalfMean

/-!
# Half-line sums of the series of a configuration

Along a half-line of displacements, the sum of the series with two transverse directions is half of
the integral over the line, which is the series with one transverse direction, plus the mean of the
deviation, up to a Gaussian tail.
-/

noncomputable section

open Finset MeasureTheory Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm InsertionGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- The mean of one Gaussian summand over the short path. -/
def singleMean (K P : ℕ) (a : I → V) (S : I → ℕ) (θ e₀ : V) (q₀ t : ℝ) : ℝ :=
  ∫ ω, recordWeight K a S θ ω * nearGauss P (q₀ - ⟪halfTotal P ω, e₀⟫) t ∂bridgeProb V

/-- The mean of a product of two Gaussian summands over the short path. -/
def doubleMean (K P : ℕ) (a : I → V) (S : I → ℕ) (θ e₀ e₁ : V) (q₀ q₁ t : ℝ) : ℝ :=
  ∫ ω, recordWeight K a S θ ω * (nearGauss P (q₀ - ⟪halfTotal P ω, e₀⟫) t *
    nearGauss P (q₁ - ⟪halfTotal P ω, e₁⟫) t) ∂bridgeProb V

/-- The scaled mesh is the mesh times the normalizing factor. -/
private theorem scaledMesh_eq (P N : ℕ) : scaledMesh P (mesh N) = mesh N * normFactor P N := rfl

/-- The series with one transverse direction. -/
theorem mesh_mul_configSeries_one (K : ℕ) {P N : ℕ} (hPN : P * mesh N ^ 2 ≤ 1 / 2) (a : I → V)
    (S : I → ℕ) (θ q e₀ : V) :
    mesh N * (configSeries ![e₀] K P a S θ q ((mesh N ^ 2 : ℝ) : ℂ)).re =
      singleMean K P a S θ e₀ ⟪q, e₀⟫ (mesh N) := by
  rw [configSeries_re _ K hPN, Complex.ofReal_re, singleMean, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  beta_reduce
  have h1 : transverseSq ![e₀] P q ω = (⟪q, e₀⟫ - ⟪halfTotal P ω, e₀⟫) ^ 2 := by
    rw [transverseSq, norm_sq_transverse, Fin.sum_univ_one]
    change ⟪e₀, q - halfTotal P ω⟫ ^ 2 = _
    rw [real_inner_comm, inner_sub_left]
  rw [h1, nearGauss, scaledMesh_eq, pow_one, mul_pow (mesh N * normFactor P N), mul_pow (mesh N)]
  ring_nf

/-- The series with two transverse directions. -/
theorem mesh_mul_configSeries_two (K : ℕ) {P N : ℕ} (hPN : P * mesh N ^ 2 ≤ 1 / 2) (a : I → V)
    (S : I → ℕ) (θ q e₀ e₁ : V) :
    mesh N ^ 2 * (configSeries ![e₁, e₀] K P a S θ q ((mesh N ^ 2 : ℝ) : ℂ)).re =
      doubleMean K P a S θ e₀ e₁ ⟪q, e₀⟫ ⟪q, e₁⟫ (mesh N) := by
  rw [configSeries_re _ K hPN, Complex.ofReal_re, doubleMean, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  beta_reduce
  have h1 : transverseSq ![e₁, e₀] P q ω = (⟪q, e₁⟫ - ⟪halfTotal P ω, e₁⟫) ^ 2 +
      (⟪q, e₀⟫ - ⟪halfTotal P ω, e₀⟫) ^ 2 := by
    rw [transverseSq, norm_sq_transverse, Fin.sum_univ_two]
    change ⟪e₁, q - halfTotal P ω⟫ ^ 2 + ⟪e₀, q - halfTotal P ω⟫ ^ 2 = _
    rw [real_inner_comm, real_inner_comm _ e₀, inner_sub_left, inner_sub_left]
  rw [h1, nearGauss, nearGauss, scaledMesh_eq]
  generalize ⟪q, e₁⟫ - ⟪halfTotal P ω, e₁⟫ = y₁
  generalize ⟪q, e₀⟫ - ⟪halfTotal P ω, e₀⟫ = y₀
  rw [show -(normFactor P N ^ 2 * mesh N ^ 2 * (y₁ ^ 2 + y₀ ^ 2)) =
    -(mesh N * normFactor P N * y₀) ^ 2 + -(mesh N * normFactor P N * y₁) ^ 2 by ring, Real.exp_add]
  ring

/-- **Summation over a half-line of displacements.** -/
theorem exists_halfSum_error (a : I → V) (θ : V) {e₀ e₁ : V} (he₁ : ‖e₁‖ = 1) {ℓ : ℝ}
    (hℓ : 0 < ℓ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K P : ℕ) (S : I → ℕ) (q₀ A t L : ℝ) (j₀ T : ℕ), 0 < P →
      t ∈ Set.Ioc (0 : ℝ) 1 → P * t ^ 2 ≤ 1 / 4 → 1 ≤ A + j₀ → 0 ≤ L → L ≤ t * T →
        |∑ j ∈ range (j₀ + T), doubleMean K P a S θ e₀ e₁ q₀ (ℓ * (A + j)) t -
          (√Real.pi / (2 * ℓ) * singleMean K P a S θ e₀ q₀ t +
            deviationMean K P a S θ e₀ e₁ ℓ q₀ A t)| ≤
              C / t * Real.exp (-(ℓ ^ 2 / 4 * L ^ 2)) := by
  obtain ⟨CW, hCW, hW⟩ := exists_weightData a θ
  have hsq := inverseSquares_nonneg
  refine ⟨2 * (8 * inverseSquares / ℓ ^ 2) * CW, by positivity,
    fun K P S q₀ A t L j₀ T hP ht hPt hA hL hT => ?_⟩
  obtain ⟨-, W, hvec, hweight⟩ := hW K P S hP
  have hw (ω) : recordWeight K a S θ ω = W.weight ω := by rw [hweight, recordWeight]
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hPt' : P * t ^ 2 ≤ 1 / 2 := by linarith
  have ht0 := ht.1
  borelize V
  have hin (e : V) : Measurable fun ω : BridgeSpace V => ⟪halfTotal P ω, e⟫ :=
    (continuous_id.inner continuous_const).measurable.comp (measurable_halfTotal P)
  let y : BridgeSpace V → ℝ := fun ω => q₀ - ⟪halfTotal P ω, e₀⟫
  let x : BridgeSpace V → ℝ := fun ω => ⟪halfTotal P ω, e₁⟫
  have hy : Measurable y := (hin e₀).const_sub _
  have hx : Measurable x := hin e₁
  let E : BridgeSpace V → ℝ := fun ω => Real.exp (∑ c, W.vec ω c ^ 2 / 6)
  have hE1 (ω) : 1 ≤ E ω := Real.one_le_exp (Finset.sum_nonneg fun c _ => by positivity)
  have hxE (ω) : Real.exp (x ω ^ 2 * t ^ 2) ≤ E ω := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : |x ω| ≤ ‖halfTotal P ω‖ := by
      simpa [x, he₁] using abs_real_inner_le_norm (halfTotal P ω) e₁
    have h2 : x ω ^ 2 ≤ P / 2 * ∑ c, W.vec ω c ^ 2 := by
      rw [hvec, ← norm_sq_halfTotal, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : 0 ≤ ∑ c, W.vec ω c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
    have h5 := mul_le_mul_of_nonneg_right hPt h3
    rw [← sum_div]
    nlinarith
  have hnear (z : ℝ) : 0 ≤ nearGauss P z t ∧ nearGauss P z t ≤ 2 := by
    obtain ⟨g0, g1⟩ := scaledMesh_le ht0.le hPt'
    have g2 : Real.exp (-(scaledMesh P t * z) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    refine ⟨mul_nonneg g0 (Real.exp_pos _).le, ?_⟩
    have g3 := mul_le_mul g1 g2 (Real.exp_pos _).le (by positivity)
    rw [nearGauss]
    linarith [ht.2]
  have hym : Measurable fun ω => nearGauss P (y ω) t := (measurable_nearGauss P t).comp hy
  have hxm (j : ℕ) : Measurable fun ω => nearGauss P (ℓ * (A + j) - x ω) t :=
    (measurable_nearGauss P t).comp (hx.const_sub _)
  have hI1 : Integrable (fun ω => W.weight ω * nearGauss P (y ω) t) (bridgeProb V) := by
    refine (W.integrable_mul hym zero_le_two fun ω => ?_).1
    rw [abs_of_nonneg (hnear _).1]
    have := hE1 ω
    simp only [E] at this
    linarith [(hnear (y ω)).2]
  have hI2 (j : ℕ) : Integrable (fun ω => W.weight ω * (nearGauss P (y ω) t *
      nearGauss P (ℓ * (A + j) - x ω) t)) (bridgeProb V) := by
    have hyx : Measurable fun ω => nearGauss P (y ω) t * nearGauss P (ℓ * (A + j) - x ω) t :=
      hym.mul (hxm j)
    refine (W.integrable_mul hyx (A := 2 * 2) (by norm_num) fun ω => ?_).1
    rw [abs_of_nonneg (mul_nonneg (hnear _).1 (hnear _).1)]
    refine (mul_le_mul (hnear _).2 (hnear _).2 (hnear _).1 zero_le_two).trans ?_
    have := hE1 ω
    simp only [E] at this
    linarith
  have hsum := integrable_finsetSum (range (j₀ + T)) fun j _ => hI2 j
  let φ : BridgeSpace V → ℝ := fun ω => ∑ j ∈ range (j₀ + T), nearGauss P (ℓ * (A + j) - x ω) t -
    farGauss ℓ P (A - x ω / ℓ) t
  have hfm : Measurable fun ω => farGauss ℓ P (A - x ω / ℓ) t :=
    (measurable_farGauss_shift hℓ ht0 hPt').comp ((hx.div_const ℓ).const_sub A)
  have hφm : Measurable φ := (Finset.measurable_fun_sum _ fun j _ => hxm j).sub hfm
  set b := 8 * inverseSquares / (ℓ ^ 2 * t) * Real.exp (-(ℓ ^ 2 / 4 * L ^ 2)) with hb
  have hb0 : 0 ≤ b := by positivity
  have hφ (ω) : |φ ω| ≤ b * E ω := by
    refine (farGauss_truncate hP0 ht0 hPt' hℓ hA hL hT).trans ?_
    rw [hb, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hxE ω) (Real.exp_pos _).le)
      (by positivity)
  have hyφ : Measurable fun ω => nearGauss P (y ω) t * φ ω := hym.mul hφm
  obtain ⟨h1, h2⟩ := W.integrable_mul hyφ (A := 2 * b) (by positivity) fun ω => by
    rw [abs_mul, abs_of_nonneg (hnear _).1, mul_assoc]
    exact mul_le_mul (hnear _).2 (hφ ω) (abs_nonneg _) zero_le_two
  have hdev : ∀ ω, W.weight ω * halfDeviation ℓ P (y ω) (A - x ω / ℓ) t =
      ∑ j ∈ range (j₀ + T), W.weight ω * (nearGauss P (y ω) t *
        nearGauss P (ℓ * (A + j) - x ω) t) - W.weight ω * (nearGauss P (y ω) t * φ ω) -
          √Real.pi / (2 * ℓ) * (W.weight ω * nearGauss P (y ω) t) := fun ω => by
    simp only [halfDeviation, φ]
    rw [← mul_sum, ← mul_sum]
    ring
  have hdiff : Integrable (fun ω => ∑ j ∈ range (j₀ + T), W.weight ω * (nearGauss P (y ω) t *
      nearGauss P (ℓ * (A + j) - x ω) t) - W.weight ω * (nearGauss P (y ω) t * φ ω))
      (bridgeProb V) := hsum.sub h1
  have hD : deviationMean K P a S θ e₀ e₁ ℓ q₀ A t =
      ∑ j ∈ range (j₀ + T), doubleMean K P a S θ e₀ e₁ q₀ (ℓ * (A + j)) t -
        ∫ ω, W.weight ω * (nearGauss P (y ω) t * φ ω) ∂bridgeProb V -
          √Real.pi / (2 * ℓ) * singleMean K P a S θ e₀ q₀ t := by
    simp only [deviationMean, doubleMean, singleMean, hw]
    rw [← integral_finsetSum _ fun j _ => hI2 j, ← integral_const_mul,
      ← integral_sub hsum h1, ← integral_sub hdiff (hI1.const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall hdev)
  rw [hD, add_sub_cancel, sub_sub_cancel]
  refine h2.trans (le_of_eq ?_)
  rw [hb]
  field_simp

end HearingTetrahedra.LowContactFormula
