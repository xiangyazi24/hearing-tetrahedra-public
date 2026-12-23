import HearingTetrahedra.Dirichlet.MinMax.RealTests
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Attainment for the real Rayleigh maximum

Finite real test families have continuous Rayleigh quotients on every compact coefficient sphere.
Scaling nonzero coefficient vectors to the unit sphere shows that `maxRayleigh` is an attained
finite maximum whenever the family is linearly independent.
-/

noncomputable section
namespace HearingTetrahedra.Dirichlet

open TetraGram MeasureTheory Set TopologicalSpace Filter Module End
open scoped Distributions ContDiff Topology InnerProductSpace BigOperators ENNReal
open OpenProblems.QEDM009

/-- The zero function satisfies the real test predicate. -/
private theorem testFn_zero (U : Set E3) : IsTestFn U 0 := by
  refine ⟨fun _ => contDiff_zero_fun, .zero, ?_⟩
  simp only [tsupport_zero, empty_subset]
/-- Real tests are closed under addition. -/
private theorem testFn_add {U : Set E3} {u v : E3 → ℝ}
    (hu : IsTestFn U u) (hv : IsTestFn U v) : IsTestFn U (u + v) := by
  refine ⟨fun k => (hu.1 k).add (hv.1 k), hu.2.1.add hv.2.1, ?_⟩
  exact (tsupport_add u v).trans (union_subset hu.2.2 hv.2.2)

/-- Real tests are closed under real scalar multiplication. -/
private theorem testFn_smul {U : Set E3} (c : ℝ) {u : E3 → ℝ}
    (hu : IsTestFn U u) : IsTestFn U (c • u) := by
  refine ⟨fun k => (hu.1 k).const_smul c, hu.2.1.smul_left, ?_⟩
  exact (tsupport_smul_subset_right (fun _ : E3 => c) u).trans hu.2.2

/-- A real linear combination of real tests is a real test. -/
theorem isTestFn_sum {U : Set E3} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn U (φ i)) (c : Fin k → ℝ) : IsTestFn U (∑ i, c i • φ i) := by
  classical
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simpa using testFn_zero U
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact testFn_add (testFn_smul (c a) (hφ a)) ih

/-- Addition of bundled tests evaluates pointwise. -/
private theorem test_add_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Opens Point} (f g : 𝓓(U, V)) (x : Point) :
    (f + g) x = f x + g x := rfl

/-- Scalar multiplication of a bundled test evaluates pointwise. -/
private theorem test_smul_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Opens Point} (c : ℝ) (f : 𝓓(U, V)) (x : Point) : (c • f) x = c • f x := rfl

/-- A finite sum of bundled complex tests evaluates pointwise. -/
private theorem test_sum_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Opens Point} {k : ℕ} (f : Fin k → 𝓓(U, V)) (x : Point) :
    (∑ i, f i) x = ∑ i, f i x := by
  classical
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, test_add_apply, ih]

/-- Dirichlet energy scales by the square of a real scalar. -/
theorem energy_smul (c : ℝ) (u : E3 → ℝ) : energy (c • u) = c ^ 2 * energy u := by
  unfold energy
  have hpoint : ∀ x, ‖fderiv ℝ (c • u) x‖ ^ 2 = c ^ 2 * ‖fderiv ℝ u x‖ ^ 2 := by
    intro x
    rw [fderiv_const_smul_field]
    change ‖c • fderiv ℝ u x‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp_rw [hpoint, integral_const_mul]

/-- Squared mass scales by the square of a real scalar. -/
theorem massSq_smul (c : ℝ) (u : E3 → ℝ) : massSq (c • u) = c ^ 2 * massSq u := by
  unfold massSq
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]

/-- The real Rayleigh quotient is invariant under nonzero real scaling. -/
theorem rayleigh_smul {c : ℝ} (hc : c ≠ 0) (u : E3 → ℝ) : rayleigh (c • u) = rayleigh u := by
  simp only [rayleigh, energy_smul, massSq_smul]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- The coefficient synthesis of a real test family. -/
def testSynthesis {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) : (Fin k → ℝ) →ₗ[ℝ] 𝓓(U, ℝ) where
  toFun c := realTest U (∑ i, c i • φ i) (isTestFn_sum φ hφ c)
  map_add' c d := by
    apply TestFunction.ext
    intro x
    simp only [Pi.add_apply, test_add_apply, realTest_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    apply TestFunction.ext
    intro x
    simp only [Pi.smul_apply, test_smul_apply, realTest_apply, smul_eq_mul, Finset.sum_apply,
      Finset.mul_sum, mul_assoc, RingHom.id_apply]

/-- Coefficient synthesis evaluates to the real linear combination. -/
@[simp] theorem testSynthesis_apply {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (c : Fin k → ℝ) (x : Point) :
    testSynthesis φ hφ c x = ∑ i, c i • φ i x := by
  change (realTest U (∑ i, c i • φ i) (isTestFn_sum φ hφ c)) x = _
  rw [realTest_apply, Finset.sum_apply]
  rfl

/-- Coefficient synthesis is injective for a linearly independent family. -/
theorem testSynthesis_injective {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (hli : LinearIndependent ℝ φ) :
    Function.Injective (testSynthesis φ hφ) := by
  intro c d h
  apply hli.fintypeLinearCombination_injective
  funext x
  exact TestFunction.ext_iff.mp h x

/-- Complexification maps coefficient synthesis to the same finite complex combination. -/
theorem complexTest_testSynthesis {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (c : Fin k → ℝ) :
    complexTest (testSynthesis φ hφ c) =
      ∑ i, (c i : ℂ) • complexTest (realTest U (φ i) (hφ i)) := by
  apply TestFunction.ext
  intro x
  simp only [complexTest_apply, test_sum_apply, testSynthesis_apply,
    Complex.ofReal_sum, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact Complex.ofReal_mul (c i) (φ i x)

/-- The physical image of coefficient synthesis is the corresponding finite sum. -/
theorem testValue_testSynthesis {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (c : Fin k → ℝ) :
    testValue U (complexTest (testSynthesis φ hφ c)) =
      ∑ i, (c i : ℂ) • testValue U (complexTest (realTest U (φ i) (hφ i))) := by
  simp only [complexTest_testSynthesis, map_sum, map_smul]

/-- The energy image of coefficient synthesis is the corresponding finite sum. -/
theorem testEnergy_testSynthesis {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (c : Fin k → ℝ) :
    testEnergy U (complexTest (testSynthesis φ hφ c)) =
      ∑ i, (c i : ℂ) • testEnergy U (complexTest (realTest U (φ i) (hφ i))) := by
  simp only [complexTest_testSynthesis, map_sum, map_smul]

/-- A linearly independent real test combination has nonzero squared mass. -/
theorem massSq_pos_of_linearIndependent {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (hli : LinearIndependent ℝ φ)
    {c : Fin k → ℝ} (hc : c ≠ 0) : 0 < massSq (∑ i, c i • φ i) := by
  have hc0 : testSynthesis φ hφ c ≠ 0 := by
    intro hz
    exact hc (testSynthesis_injective φ hφ hli (by simpa using hz))
  have hm : testValue U (complexTest (testSynthesis φ hφ c)) ≠ 0 := by
    intro hz
    have h0 : testLp U (complexTest (testSynthesis φ hφ c)) = 0 := congrArg Subtype.val hz
    have ha : (testLp U (complexTest (testSynthesis φ hφ c)) : Point → ℂ) =ᵐ[MeasureTheory.volume]
        (complexTest (testSynthesis φ hφ c) : Point → ℂ) :=
      MemLp.coeFn_toLp ((complexTest (testSynthesis φ hφ c)).continuous.memLp_of_hasCompactSupport
        (complexTest (testSynthesis φ hφ c)).hasCompactSupport)
    rw [h0] at ha
    have hzero : (complexTest (testSynthesis φ hφ c) : Point → ℂ) =ᵐ[MeasureTheory.volume] 0 :=
      ha.symm.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := MeasureTheory.volume))
    have heq := (Continuous.ae_eq_iff_eq MeasureTheory.volume
      (complexTest (testSynthesis φ hφ c)).continuous continuous_zero).mp hzero
    apply hc0
    apply TestFunction.ext
    intro x
    have hx := congrFun heq x
    change ((testSynthesis φ hφ c) x : ℂ) = 0 at hx
    exact_mod_cast hx
  rw [massSq_realTest (∑ i, c i • φ i) (isTestFn_sum φ hφ c)]
  exact sq_pos_of_pos (norm_pos_iff.mpr hm)

/-- The energy of coefficient synthesis is the squared norm of its energy image. -/
theorem energy_testSynthesis {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (c : Fin k → ℝ) :
    energy (∑ i, c i • φ i) = ‖testEnergy U (complexTest (testSynthesis φ hφ c))‖ ^ 2 :=
  energy_realTest (∑ i, c i • φ i) (isTestFn_sum φ hφ c)

/-- The mass of coefficient synthesis is the squared norm of its physical image. -/
theorem massSq_testSynthesis {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (c : Fin k → ℝ) :
    massSq (∑ i, c i • φ i) = ‖testValue U (complexTest (testSynthesis φ hφ c))‖ ^ 2 :=
  massSq_realTest (∑ i, c i • φ i) (isTestFn_sum φ hφ c)

/-- The Rayleigh quotient is continuous on every coefficient sphere of an independent family. -/
theorem continuousOn_rayleigh_testSynthesis {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (hli : LinearIndependent ℝ φ) (r : ℝ) :
    ContinuousOn (fun c : Fin k → ℝ => rayleigh (∑ i, c i • φ i)) (Metric.sphere 0 r) := by
  by_cases hr : r = 0
  · subst r
    rw [Metric.sphere_zero]
    exact continuousOn_singleton _ _
  have hE : Continuous (fun c : Fin k → ℝ => energy (∑ i, c i • φ i)) := by
    rw [show (fun c : Fin k → ℝ => energy (∑ i, c i • φ i)) =
      (fun c => ‖testEnergy U (complexTest (testSynthesis φ hφ c))‖ ^ 2) from
      funext (energy_testSynthesis φ hφ)]
    simp_rw [testEnergy_testSynthesis]
    fun_prop
  have hM : Continuous (fun c : Fin k → ℝ => massSq (∑ i, c i • φ i)) := by
    rw [show (fun c : Fin k → ℝ => massSq (∑ i, c i • φ i)) =
      (fun c => ‖testValue U (complexTest (testSynthesis φ hφ c))‖ ^ 2) from
      funext (massSq_testSynthesis φ hφ)]
    simp_rw [testValue_testSynthesis]
    fun_prop
  unfold rayleigh
  apply hE.continuousOn.div hM.continuousOn
  intro c hc
  have hc0 : c ≠ 0 := by
    intro hz
    subst c
    simp at hc
    exact hr hc.symm
  exact (massSq_pos_of_linearIndependent φ hφ hli hc0).ne'

/-- `maxRayleigh` of a linearly independent family is attained at a nonzero coefficient vector. -/
theorem exists_maxRayleigh {U : Opens Point} {k : ℕ} (hk : 0 < k) (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (hli : LinearIndependent ℝ φ) :
    ∃ c : Fin k → ℝ, c ≠ 0 ∧ (maxRayleigh φ = rayleigh (∑ i, c i • φ i) ∧
      BddAbove {r : ℝ | ∃ d : Fin k → ℝ, d ≠ 0 ∧ r = rayleigh (∑ i, d i • φ i)}) := by
  have hkpos : 0 < k := hk
  let e : Fin k → ℝ := Pi.single ⟨0, hkpos⟩ 1
  have he : e ≠ 0 := by
    intro hz
    have h := congrFun hz ⟨0, hkpos⟩
    simp [e] at h
  have hsphere : (Metric.sphere (0 : Fin k → ℝ) 1).Nonempty := by
    refine ⟨e, ?_⟩
    simp [e, Pi.norm_single]
  obtain ⟨c, hc, hmax⟩ := (isCompact_sphere (0 : Fin k → ℝ) 1).exists_isMaxOn hsphere
    (continuousOn_rayleigh_testSynthesis φ hφ hli 1)
  have hc0 : c ≠ 0 := by
    intro hz
    subst c
    simp at hc
  have hbound : rayleigh (∑ i, c i • φ i) ∈ upperBounds
      {r : ℝ | ∃ d : Fin k → ℝ, d ≠ 0 ∧ r = rayleigh (∑ i, d i • φ i)} := by
    rintro r ⟨d, hd, rfl⟩
    let a : Fin k → ℝ := ‖d‖⁻¹ • d
    have ha : a ∈ Metric.sphere (0 : Fin k → ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      simp only [a, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_pos_iff.mpr hd).ne']
    have hnorm : (∑ i, a i • φ i) = ‖d‖⁻¹ • ∑ i, d i • φ i := by
      simp only [a, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    calc
      rayleigh (∑ i, d i • φ i) = rayleigh (‖d‖⁻¹ • ∑ i, d i • φ i) :=
        (rayleigh_smul (inv_ne_zero (norm_ne_zero_iff.mpr hd)) _).symm
      _ = rayleigh (∑ i, a i • φ i) := by rw [hnorm]
      _ ≤ rayleigh (∑ i, c i • φ i) := hmax ha
  have hne : {r : ℝ | ∃ d : Fin k → ℝ, d ≠ 0 ∧ r = rayleigh (∑ i, d i • φ i)}.Nonempty := by
    refine ⟨rayleigh (∑ i, e i • φ i), e, he, rfl⟩
  refine ⟨c, hc0, le_antisymm ?_ ?_, ⟨_, hbound⟩⟩
  · exact csSup_le hne hbound
  · exact le_csSup ⟨_, hbound⟩ ⟨c, hc0, rfl⟩

end HearingTetrahedra.Dirichlet

