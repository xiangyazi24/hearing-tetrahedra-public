import HearingTetrahedra.BridgeGerm.ModelMoment
import HearingTetrahedra.BridgeGerm.SmallFactors

/-!
# Lattice sums for one configuration of short distances

For fixed places of a short path the amplitude is the expectation of the records of the short path against
an explicit density.  Its lattice sums against the Gaussian of the displacement have expansions in the
mesh on every dyadic range, uniformly in the places and in a bounded displacement.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- The density of the total increment of the short path of length `P` inside the bridge of length `N`, at
the displacement `δ`. -/
def pathDensity (P N : ℕ) (δ : V) (ω : BridgeSpace V) : ℝ :=
  ∏ c, tiltDensity (P / N) (√(2 * P : ℝ) * ⟪stdOrthonormalBasis ℝ V c, δ⟫)
    (noise (timeBasis V) (totalVector P c) ω)

/-- The amplitude of the short path at a displacement. -/
def shortAmplitude (K : ℕ) (a : I → V) (S : I → ℕ) (θ : V) (P N : ℕ) (δ : V) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (pathDensity P N δ ω) * shortRecord K a S θ ω ∂bridgeProb V

/-- The Gaussian of the scaled displacement times the amplitude. -/
def configValue (K : ℕ) (a : I → V) (S : I → ℕ) (θ : V) (P N : ℕ) (z : V) : ℝ :=
  Real.exp (-‖z‖ ^ 2) * (shortAmplitude K a S θ P N (mesh N • z)).toReal

/-- The records of the short path, as a weight with exponential moments. -/
theorem exists_weightData (a : I → V) (θ : V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K P : ℕ) (S : I → ℕ), 0 < P →
    (∀ᵐ ω ∂bridgeProb V, shortRecord K a S θ ω < ⊤) ∧
      ∃ W : WeightData (bridgeProb V) (finrank ℝ V) C, W.vec = total P ∧
        W.weight = fun ω => (shortRecord K a S θ ω).toReal := by
  obtain ⟨C, hC, h⟩ := exists_shortRecord_moment a θ
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun K P S hP => ?_⟩
  let e : BridgeSpace V → ℝ := fun ω => Real.exp (∑ c, total (V := V) P ω c ^ 2 / 6)
  have he : Measurable e := by fun_prop
  have hm := measurable_shortRecord K a S θ
  have h1 := h K P S hP
  have hfin : ∀ᵐ ω ∂bridgeProb V, shortRecord K a S θ ω * ENNReal.ofReal (e ω) < ⊤ :=
    ae_lt_top (hm.mul he.ennreal_ofReal) (h1.trans_lt hC.lt_top).ne
  have hfin' : ∀ᵐ ω ∂bridgeProb V, shortRecord K a S θ ω < ⊤ := by
    filter_upwards [hfin] with ω hω
    by_contra h2
    rw [not_lt_top_iff.mp h2, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at hω
    exact lt_irrefl _ hω
  have hreal (ω : BridgeSpace V) : (shortRecord K a S θ ω * ENNReal.ofReal (e ω)).toReal =
      (shortRecord K a S θ ω).toReal * e ω := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hint := integral_toReal (hm.mul he.ennreal_ofReal).aemeasurable hfin
  have hI := integrable_toReal_of_lintegral_ne_top (hm.mul he.ennreal_ofReal).aemeasurable
    (h1.trans_lt hC.lt_top).ne
  simp only [Pi.mul_apply, hreal] at hint hI
  refine ⟨hfin', ⟨total P, fun ω => (shortRecord K a S θ ω).toReal,
    measurable_pi_lambda _ fun c => measurable_total P c, hm.ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, hI, ?_⟩, rfl, rfl⟩
  rw [hint]
  exact ENNReal.toReal_mono hC h1

/-- The value of a configuration in terms of the small exponent. -/
theorem configValue_eq {K P N : ℕ} (a : I → V) (S : I → ℕ) (θ : V)
    (hPN : P * mesh N ^ 2 ≤ 1 / 2) (hfin : ∀ᵐ ω ∂bridgeProb V, shortRecord K a S θ ω < ⊤) {C : ℝ}
    (W : WeightData (bridgeProb V) (finrank ℝ V) C) (hvec : W.vec = total P)
    (hweight : W.weight = fun ω => (shortRecord K a S θ ω).toReal) (z q : V) :
    configValue K a S θ P N (z + mesh N • q) = normFactor P N ^ finrank ℝ V *
      (Real.exp (-‖z‖ ^ 2) * exponentTerm W
        (exponentCoefficient P (coords q) (mesh N) (normFactor P N ^ 2)) (coords z)) := by
  let x := mesh N
  let δ : V := x • (z + x • q)
  have hm := measurable_shortRecord K a S θ
  have hd : Measurable (pathDensity (V := V) P N δ) := by
    unfold pathDensity
    exact Finset.measurable_fun_prod _ fun c _ =>
      (measurable_tiltDensity _ _).comp (measurable_noise _ _)
  have hd0 (ω) : 0 ≤ pathDensity (V := V) P N δ ω :=
    Finset.prod_nonneg fun c _ => tiltDensity_nonneg _ _ _
  have h1 : (shortAmplitude K a S θ P N δ).toReal = ∫ ω, pathDensity P N δ ω *
      (shortRecord K a S θ ω).toReal ∂bridgeProb V := by
    have hp : Measurable fun ω => ENNReal.ofReal (pathDensity P N δ ω) * shortRecord K a S θ ω :=
      hd.ennreal_ofReal.mul hm
    rw [shortAmplitude, ← integral_toReal hp.aemeasurable]
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      beta_reduce
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hd0 ω)]
    · filter_upwards [hfin] with ω hω
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω
  have hl : (P / N : ℝ) = P * x ^ 2 := by rw [mesh_sq, div_eq_mul_inv]
  have hs := normFactor_sq hPN
  have hcoord (c) : ⟪stdOrthonormalBasis ℝ V c, δ⟫ = x * (coords z c + x * coords q c) := by
    simp only [δ, coords, real_inner_smul_right, inner_add_right]
  have hnorm : ‖z + x • q‖ ^ 2 = ∑ c, (coords z c + x * coords q c) ^ 2 := by
    rw [← sum_sq_coords]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [coords, real_inner_smul_right, inner_add_right]
  have hpoint (ω : BridgeSpace V) : Real.exp (-‖z + x • q‖ ^ 2) * pathDensity P N δ ω =
      normFactor P N ^ finrank ℝ V * Real.exp (-‖z‖ ^ 2) * Real.exp (smallExponent
        (exponentCoefficient P (coords q) x (normFactor P N ^ 2)) (total P ω) (coords z)) := by
    have h2 := exponent_identity hs (coords q) (coords z) (total P ω)
    rw [mul_assoc, ← Real.exp_add, ← sum_sq_coords z, ← h2, pathDensity]
    simp only [tiltDensity, hl, hcoord]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, mul_left_comm, ← Real.exp_add, hnorm]
    rfl
  rw [configValue, h1, exponentTerm, hvec, hweight, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [← mul_assoc, hpoint]
  ring

/-- **Expansion for one configuration.**  The constants depend only on bounds for the length of the short
path and for the displacement. -/
theorem exists_blockApprox_config {d : ℕ} (a : I → V) (θ : V) {b : Fin d → V}
    (hb : LinearIndependent ℝ b) (H : Finset (Fin d)) (J : ℕ) {A Q : ℕ → ℝ} (hA : Moderate A)
    (hQ : Moderate Q) : ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀, ∀ (K P : ℕ) (S : I → ℕ)
      (q : V) (B : BoxData H J m), 0 < P → (P : ℝ) ≤ A m → ‖q‖ ≤ Q m →
        BlockApprox J m (Λ m) fun N => mesh N ^ d * ∑ g ∈ B.points N,
          configValue K a S θ P N (∑ i, B.point N g i • b i + mesh N • q) := by
  obtain ⟨C, hC, hW⟩ := exists_weightData a θ
  obtain ⟨Λ₁, hΛ₁, hX⟩ := exists_smallCoefficients J (finrank ℝ V) hA hQ
  obtain ⟨Λ₂, m₁, hΛ₂, hmain⟩ := exists_blockApprox_exponent (μ := bridgeProb V) hb H J hΛ₁ hC
  obtain ⟨C₂, hC₂, hφ⟩ := exists_blockApprox_normFactor J
  obtain ⟨m₂, hm₂⟩ := hA.eventually_mesh_le J (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨fun m => (J + 2) ^ 2 * (((J + 2) ^ 2 * (C₂ * (1 + A m) ^ (J + 1))) ^ finrank ℝ V * Λ₂ m),
    max m₁ m₂, (moderate_const _).mul ((((moderate_const _).mul ((moderate_const _).mul
      (((moderate_const 1).add hA).pow _))).pow _).mul hΛ₂), fun m hm K P S q B hP hPA hq => ?_⟩
  have hP0 : (0 : ℝ) ≤ P := P.cast_nonneg
  have hA0 : 0 ≤ A m := hP0.trans hPA
  have hsmall (N : ℕ) (hN : InBlock J m N) : P * mesh N ^ 2 ≤ 1 / 2 := by
    have h1 := hm₂ m ((le_max_right _ _).trans hm) N hN
    rw [abs_of_nonneg hA0] at h1
    have hx := mesh_nonneg N
    calc P * mesh N ^ 2 ≤ A m * mesh N ^ 2 := by gcongr
      _ ≤ A m * mesh N := mul_le_mul_of_nonneg_left
          (pow_le_of_le_one hx (mesh_le_one N) two_ne_zero) hA0
      _ ≤ _ := h1
  obtain ⟨hfin, W, hvec, hweight⟩ := hW K P S hP
  obtain ⟨X, hX⟩ := hX m P (coords q) hPA
    (by rw [sum_sq_coords]; exact pow_le_pow_left₀ (norm_nonneg _) hq 2)
    ((norm_nonneg _).trans hq) hsmall
  have h1 := hmain m ((le_max_left _ _).trans hm) W X B
  have h2 := blockApprox_prod (r := finrank ℝ V) (u := fun _ => normFactor P)
    fun _ => (hφ m P hsmall).mono (Λ' := C₂ * (1 + A m) ^ (J + 1)) (by gcongr)
  refine (h2.mul h1).congr fun N hN => ?_
  simp only [configValue_eq a S θ (hsmall N hN) hfin W hvec hweight, hX]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
  ring

end HearingTetrahedra.BridgeGerm
