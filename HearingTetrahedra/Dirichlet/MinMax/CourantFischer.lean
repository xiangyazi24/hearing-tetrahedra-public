import HearingTetrahedra.Dirichlet.EigenvalueGrowth
import HearingTetrahedra.Dirichlet.MinMax.Conjugation
import HearingTetrahedra.Dirichlet.MinMax.Variational

/-!
# The lower Courant–Fischer bound

For `k` independent real tests, a nonzero complex combination is orthogonal to the first `k - 1`
eigenvectors. Its energy and mass are the sums of the energies and masses of its real and imaginary
parts, so one of these two real combinations has Rayleigh quotient at least the `k`-th eigenvalue.
-/

noncomputable section
namespace HearingTetrahedra.Dirichlet

open TetraGram MeasureTheory Set TopologicalSpace Filter Module
open scoped Distributions ContDiff Topology InnerProductSpace BigOperators ComplexConjugate
open OpenProblems.QEDM009

/-- When the inner product is real, `x` and `I • y` are orthogonal in the real sense. -/
private theorem norm_add_I_smul_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : H} (h : (inner ℂ x y).im = 0) :
    ‖x + Complex.I • y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hre : (inner ℂ x (Complex.I • y)).re = 0 := by
    rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, h]
    ring
  have hn := norm_add_sq (𝕜 := ℂ) x (Complex.I • y)
  rw [RCLike.re_eq_complex_re, hre, norm_smul, Complex.norm_I, one_mul] at hn
  linarith

/-- Complexified real tests are fixed by conjugation. -/
theorem conjTest_complexTest {U : Opens Point} (f : 𝓓(U, ℝ)) :
    conjTest (complexTest f) = complexTest f := by
  apply TestFunction.ext
  intro x
  exact Complex.conj_ofReal (f x)

/-- Vectors fixed by an antiunitary involution have a real inner product. -/
private theorem inner_im_of_fixed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : H → H) (hJ : ∀ x y, inner ℂ (J x) (J y) = starRingEnd ℂ (inner ℂ x y)) {x y : H}
    (hx : J x = x) (hy : J y = y) : (inner ℂ x y).im = 0 := by
  have h := hJ x y
  rw [hx, hy] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- The physical inner product of two real tests is real. -/
private theorem value_inner_im {U : Opens Point} (f g : 𝓓(U, ℝ)) :
    (inner ℂ (testValue U (complexTest f)) (testValue U (complexTest g))).im = 0 :=
  inner_im_of_fixed (physicalConj U) physicalConj_inner
    ((physicalConj_testValue _).trans (congrArg (testValue U) (conjTest_complexTest f)))
    ((physicalConj_testValue _).trans (congrArg (testValue U) (conjTest_complexTest g)))

/-- The energy inner product of two real tests is real. -/
private theorem energy_inner_im {U : Opens Point} (f g : 𝓓(U, ℝ)) :
    (inner ℂ (testEnergy U (complexTest f)) (testEnergy U (complexTest g))).im = 0 :=
  inner_im_of_fixed (energyConj U) energyConj_inner
    ((energyConj_testEnergy _).trans (congrArg (testEnergy U) (conjTest_complexTest f)))
    ((energyConj_testEnergy _).trans (congrArg (testEnergy U) (conjTest_complexTest g)))

/-- A complex combination splits into its real and imaginary combinations. -/
private theorem sum_smul_re_im {H : Type*} [AddCommGroup H] [Module ℂ H] {k : ℕ}
    (c : Fin k → ℂ) (x : Fin k → H) :
    ∑ i, c i • x i = ∑ i, ((c i).re : ℂ) • x i + Complex.I • ∑ i, ((c i).im : ℂ) • x i := by
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, ← add_smul, mul_comm Complex.I, Complex.re_add_im]

section Abstract

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Orthogonality to the first eigenvectors bounds the squared norm of the Riesz vector. -/
private theorem adjoint_norm_sq_le (J : E →L[ℂ] H) (b : HilbertBasis ℕ ℂ H) {val : ℕ → ℝ}
    (hpos : ∀ n, 0 < val n) (hmono : Monotone val)
    (heig : ∀ n, J (J.adjoint (b n)) = ((val n : ℂ)⁻¹) • b n) {m : ℕ} {x : H}
    (hOrth : ∀ l < m, inner ℂ (b l) x = 0) :
    ‖J.adjoint x‖ ^ 2 ≤ (val m)⁻¹ * ‖x‖ ^ 2 := by
  let t : ℕ → ℝ := fun n => (inner ℂ x (b n) * inner ℂ (b n) x).re
  have ht : ∀ n, 0 ≤ t n := by
    intro n
    have h : (inner ℂ x (b n) * inner ℂ (b n) x).re =
        ‖inner ℂ x (b n) * inner ℂ (b n) x‖ := inner_mul_symm_re_eq_norm (𝕜 := ℂ) x (b n)
    change 0 ≤ (inner ℂ x (b n) * inner ℂ (b n) x).re
    rw [h]
    exact norm_nonneg _
  have h1 : HasSum t (‖x‖ ^ 2) := by
    have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x x)
    have hx : Complex.reCLM (inner ℂ x x) = ‖x‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    rw [hx] at h
    exact h
  have h2 : HasSum (fun n => (val n)⁻¹ * t n) (‖J.adjoint x‖ ^ 2) := by
    have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x (J (J.adjoint x)))
    have hx : Complex.reCLM (inner ℂ x (J (J.adjoint x))) = ‖J.adjoint x‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (J.adjoint x)).symm
    rw [hx] at h
    have hterm : (fun n => (val n)⁻¹ * t n) =
        (fun n => Complex.reCLM (inner ℂ x (b n) * inner ℂ (b n) (J (J.adjoint x)))) := by
      funext n
      have hs : inner ℂ (b n) (J (J.adjoint x)) = (((val n)⁻¹ : ℝ) : ℂ) * inner ℂ (b n) x := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
          heig, inner_smul_left, map_inv₀,
          Complex.conj_ofReal, Complex.ofReal_inv]
      change (val n)⁻¹ * (inner ℂ x (b n) * inner ℂ (b n) x).re =
        (inner ℂ x (b n) * inner ℂ (b n) (J (J.adjoint x))).re
      rw [hs, mul_left_comm, Complex.re_ofReal_mul]
    rw [hterm]
    exact h
  refine hasSum_le ?_ h2 (h1.mul_left (val m)⁻¹)
  intro n
  by_cases hn : n < m
  · have hz : t n = 0 := by
      change (inner ℂ x (b n) * inner ℂ (b n) x).re = 0
      rw [hOrth n hn, mul_zero, Complex.zero_re]
    rw [hz, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (hpos m) (hmono (Nat.le_of_not_gt hn))) (ht n)

/-- The spectral lower bound on the orthogonal complement of the first eigenvectors. -/
private theorem val_mul_norm_sq_le (J : E →L[ℂ] H) (b : HilbertBasis ℕ ℂ H) {val : ℕ → ℝ}
    (hpos : ∀ n, 0 < val n) (hmono : Monotone val)
    (heig : ∀ n, J (J.adjoint (b n)) = ((val n : ℂ)⁻¹) • b n) {m : ℕ} (w : E)
    (hOrth : ∀ l < m, inner ℂ (b l) (J w) = 0) :
    val m * ‖J w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have hA := adjoint_norm_sq_le J b hpos hmono heig hOrth
  have hCS : ‖J w‖ ^ 2 ≤ ‖J.adjoint (J w)‖ * ‖w‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (J.adjoint (J w)) w
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K, norm_pow,
      RCLike.norm_ofReal, abs_norm] at h
    exact h
  have hL := hpos m
  by_cases hx : ‖J w‖ = 0
  · rw [hx]
    nlinarith [sq_nonneg ‖w‖]
  have hx2 : 0 < ‖J w‖ ^ 2 := pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)) 2
  have hle : ‖J w‖ ^ 2 ≤ (val m)⁻¹ * ‖w‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hx2
    calc
      ‖J w‖ ^ 2 * ‖J w‖ ^ 2 ≤
          (‖J.adjoint (J w)‖ * ‖w‖) * (‖J.adjoint (J w)‖ * ‖w‖) :=
        mul_self_le_mul_self hx2.le hCS
      _ = ‖J.adjoint (J w)‖ ^ 2 * ‖w‖ ^ 2 := by ring
      _ ≤ ((val m)⁻¹ * ‖J w‖ ^ 2) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
      _ = ‖J w‖ ^ 2 * ((val m)⁻¹ * ‖w‖ ^ 2) := by ring
  calc
    val m * ‖J w‖ ^ 2 ≤ val m * ((val m)⁻¹ * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hle hL.le
    _ = ‖w‖ ^ 2 := mul_inv_cancel_left₀ hL.ne' _

omit [CompleteSpace H] [CompleteSpace E] in
/-- For `k` vectors whose real combinations have real inner products, two real combinations, not
both trivial, jointly satisfy the lower bound that holds orthogonally to `k - 1` vectors. -/
private theorem exists_real_pair (J : E →L[ℂ] H) {k : ℕ} (hk : 0 < k) (e : ℕ → H) {L : ℝ}
    (hL : ∀ w : E, (∀ l < k - 1, inner ℂ (e l) (J w) = 0) → L * ‖J w‖ ^ 2 ≤ ‖w‖ ^ 2)
    (x : Fin k → H) (y : Fin k → E) (hxy : ∀ i, J (y i) = x i)
    (hx : ∀ a b : Fin k → ℝ,
      (inner ℂ (∑ i, (a i : ℂ) • x i) (∑ i, (b i : ℂ) • x i)).im = 0)
    (hy : ∀ a b : Fin k → ℝ,
      (inner ℂ (∑ i, (a i : ℂ) • y i) (∑ i, (b i : ℂ) • y i)).im = 0)
    (mass en : (Fin k → ℝ) → ℝ)
    (hmass : ∀ c : Fin k → ℝ, ‖∑ i, (c i : ℂ) • x i‖ ^ 2 = mass c)
    (hen : ∀ c : Fin k → ℝ, ‖∑ i, (c i : ℂ) • y i‖ ^ 2 = en c) :
    ∃ a b : Fin k → ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ L * (mass a + mass b) ≤ en a + en b := by
  let A : (Fin k → ℂ) →ₗ[ℂ] (Fin (k - 1) → ℂ) := LinearMap.pi fun l =>
    (innerSL ℂ (e l)).toLinearMap.comp (Fintype.linearCombination ℂ x)
  have hker : LinearMap.ker A ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [finrank_fin_fun, finrank_fin_fun]
    omega)
  obtain ⟨c, hcA, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hJ : J (∑ i, c i • y i) = ∑ i, c i • x i := by
    simp only [map_sum, map_smul, hxy]
  have hmain := hL (∑ i, c i • y i) (by
    intro l hl
    have h := congrFun (LinearMap.mem_ker.mp hcA) ⟨l, hl⟩
    rw [hJ]
    exact h)
  rw [hJ, sum_smul_re_im c x, sum_smul_re_im c y] at hmain
  refine ⟨fun i => (c i).re, fun i => (c i).im, ?_, ?_⟩
  · by_contra! h
    apply hc0
    funext i
    exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
  · rw [← hmass, ← hmass, ← hen, ← hen, ← norm_add_I_smul_sq (hx _ _),
      ← norm_add_I_smul_sq (hy _ _)]
    exact hmain

end Abstract

/-- An energy vector whose physical image is orthogonal to the first eigenvectors has energy at
least the next eigenvalue times its mass. -/
theorem value_mul_norm_sq_le {U : Opens Point} (B : DirichletEigenbasis U) {m : ℕ}
    (w : Energy U) (hOrth : ∀ l < m, inner ℂ (B.basis l) (inclusion U w) = 0) :
    B.value m * ‖inclusion U w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
  val_mul_norm_sq_le (inclusion U) B.basis B.value_pos B.value_monotone
    (fun n => resolvent_apply_eigenbasis B n) w hOrth

/-- Every real combination of an independent family has energy at most `maxRayleigh` times mass. -/
private theorem energy_le_maxRayleigh_mul {U : Opens Point} {k : ℕ} (hk : 0 < k)
    (φ : Fin k → E3 → ℝ) (hφ : ∀ i, IsTestFn (U : Set Point) (φ i))
    (hli : LinearIndependent ℝ φ) (c : Fin k → ℝ) :
    energy (∑ i, c i • φ i) ≤ maxRayleigh φ * massSq (∑ i, c i • φ i) := by
  by_cases hc : c = 0
  · have hE : energy (∑ i, c i • φ i) = 0 := by
      rw [energy_testSynthesis φ hφ, testEnergy_testSynthesis, hc]
      simp
    have hM : massSq (∑ i, c i • φ i) = 0 := by
      rw [massSq_testSynthesis φ hφ, testValue_testSynthesis, hc]
      simp
    rw [hE, hM, mul_zero]
  · obtain ⟨_, _, _, hbound⟩ := exists_maxRayleigh hk φ hφ hli
    have h : rayleigh (∑ i, c i • φ i) ≤ maxRayleigh φ := le_csSup hbound ⟨c, hc, rfl⟩
    exact (div_le_iff₀ (massSq_pos_of_linearIndependent φ hφ hli hc)).mp h

/-- Real combinations of real tests have real physical inner products. -/
private theorem real_value_im {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (a b : Fin k → ℝ) :
    (inner ℂ (∑ i, (a i : ℂ) • testValue U (complexTest (realTest U (φ i) (hφ i))))
      (∑ i, (b i : ℂ) • testValue U (complexTest (realTest U (φ i) (hφ i))))).im = 0 :=
  (congrArg Complex.im (congrArg₂ (fun x y : Physical U => inner ℂ x y)
    (testValue_testSynthesis φ hφ a) (testValue_testSynthesis φ hφ b))).symm.trans
    (value_inner_im (testSynthesis φ hφ a) (testSynthesis φ hφ b))

/-- Real combinations of real tests have real energy inner products. -/
private theorem real_energy_im {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (a b : Fin k → ℝ) :
    (inner ℂ (∑ i, (a i : ℂ) • testEnergy U (complexTest (realTest U (φ i) (hφ i))))
      (∑ i, (b i : ℂ) • testEnergy U (complexTest (realTest U (φ i) (hφ i))))).im = 0 :=
  (congrArg Complex.im (congrArg₂ (fun x y : Energy U => inner ℂ x y)
    (testEnergy_testSynthesis φ hφ a) (testEnergy_testSynthesis φ hφ b))).symm.trans
    (energy_inner_im (testSynthesis φ hφ a) (testSynthesis φ hφ b))

/-- The physical norm of a real combination of real tests is its mass. -/
private theorem norm_sq_real_value {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (c : Fin k → ℝ) :
    ‖∑ i, (c i : ℂ) • testValue U (complexTest (realTest U (φ i) (hφ i)))‖ ^ 2 =
      massSq (∑ i, c i • φ i) :=
  (congrArg (fun z : Physical U => ‖z‖ ^ 2) (testValue_testSynthesis φ hφ c)).symm.trans
    (massSq_testSynthesis φ hφ c).symm

/-- The energy norm of a real combination of real tests is its Dirichlet energy. -/
private theorem norm_sq_real_energy {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (c : Fin k → ℝ) :
    ‖∑ i, (c i : ℂ) • testEnergy U (complexTest (realTest U (φ i) (hφ i)))‖ ^ 2 =
      energy (∑ i, c i • φ i) :=
  (congrArg (fun z : Energy U => ‖z‖ ^ 2) (testEnergy_testSynthesis φ hφ c)).symm.trans
    (energy_testSynthesis φ hφ c).symm

/-- Every independent real test family has Rayleigh maximum at least the corresponding
eigenvalue. -/
theorem le_maxRayleigh {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (B : DirichletEigenbasis U) {k : ℕ} (hk : 0 < k) (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (hli : LinearIndependent ℝ φ) :
    B.value (k - 1) ≤ maxRayleigh φ := by
  have hL : ∀ w : Energy U, (∀ l < k - 1, inner ℂ (B.basis l) (inclusion U w) = 0) →
      B.value (k - 1) * ‖inclusion U w‖ ^ 2 ≤ ‖w‖ ^ 2 := fun w hw => value_mul_norm_sq_le B w hw
  have hxy : ∀ i, inclusion U (testEnergy U (complexTest (realTest U (φ i) (hφ i)))) =
      testValue U (complexTest (realTest U (φ i) (hφ i))) := fun i =>
    inclusion_on_test hU (complexTest (realTest U (φ i) (hφ i)))
  have hx := real_value_im φ hφ
  have hy := real_energy_im φ hφ
  have hM := norm_sq_real_value φ hφ
  have hE := norm_sq_real_energy φ hφ
  obtain ⟨a, b, hab, hmain⟩ := exists_real_pair (H := Physical U) (E := Energy U)
    (inclusion U) hk (fun l => B.basis l) hL _ _ hxy hx hy
    (fun c => massSq (∑ i, c i • φ i)) (fun c => energy (∑ i, c i • φ i)) hM hE
  have hMn : ∀ c : Fin k → ℝ, 0 ≤ massSq (∑ i, c i • φ i) := fun c =>
    integral_nonneg fun _ => sq_nonneg _
  have hpos : 0 < massSq (∑ i, a i • φ i) + massSq (∑ i, b i • φ i) := by
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (massSq_pos_of_linearIndependent φ hφ hli ha) (hMn b)
    · exact add_pos_of_nonneg_of_pos (hMn a) (massSq_pos_of_linearIndependent φ hφ hli hb)
  have hEa := energy_le_maxRayleigh_mul hk φ hφ hli a
  have hEb := energy_le_maxRayleigh_mul hk φ hφ hli b
  refine le_of_mul_le_mul_right ?_ hpos
  linarith

end HearingTetrahedra.Dirichlet
