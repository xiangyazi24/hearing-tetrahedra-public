import HearingTetrahedra.Dirichlet.MinMax.RealTests
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Conjugation on physical and energy spaces

Complex conjugation is an isometry on ambient L² and on vector-valued L². It preserves the
closed test ranges used for physical L² and the Friedrichs energy space. Consequently it preserves
real-eigenvalue Friedrichs graph identities and permits real and imaginary decompositions.
-/

noncomputable section
namespace HearingTetrahedra.Dirichlet

open TetraGram MeasureTheory Set TopologicalSpace Filter Module End
open scoped Distributions ContDiff Topology InnerProductSpace BigOperators ENNReal ComplexConjugate

/-- Conjugate a smooth complex test. -/
def conjTest {U : Opens Point} (f : 𝓓(U, ℂ)) : 𝓓(U, ℂ) :=
  TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap f

/-- Conjugation of a smooth test evaluates pointwise. -/
@[simp] theorem conjTest_apply {U : Opens Point} (f : 𝓓(U, ℂ)) (x : Point) :
    conjTest f x = starRingEnd ℂ (f x) := rfl

/-- Conjugation on ambient complex L². -/
def ambientConj : Ambient ℂ →L[ℝ] Ambient ℂ :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 (MeasureTheory.volume : Measure Point)

/-- The coordinatewise conjugation of a complex Euclidean vector. -/
private def jetConjL : Jet →ₗ[ℝ] Jet where
  toFun z := WithLp.toLp 2 (fun i => starRingEnd ℂ (z i))
  map_add' x y := by
    ext i
    simp
  map_smul' c x := by
    ext i
    simp

/-- Coordinatewise conjugation as a continuous real-linear map. -/
private def jetConj : Jet →L[ℝ] Jet :=
  { jetConjL with cont := jetConjL.continuous_of_finiteDimensional }

/-- Coordinatewise conjugation on vector-valued ambient L². -/
private def ambientJetConj : Ambient Jet →L[ℝ] Ambient Jet :=
  jetConj.compLpL 2 (MeasureTheory.volume : Measure Point)

/-- Conjugation of an ambient L² representative is pointwise conjugation almost everywhere. -/
theorem ambientConj_apply (f : Ambient ℂ) :
    ambientConj f =ᵐ[MeasureTheory.volume] fun x => starRingEnd ℂ (f x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL f

/-- Coordinatewise conjugation of an ambient vector-valued representative. -/
private theorem ambientJetConj_apply (f : Ambient Jet) :
    ambientJetConj f =ᵐ[MeasureTheory.volume] fun x => jetConj (f x) :=
  jetConj.coeFn_compLpL f

/-- Conjugation is involutive on ambient L². -/
theorem ambientConj_involutive (f : Ambient ℂ) : ambientConj (ambientConj f) = f := by
  apply Lp.ext
  filter_upwards [ambientConj_apply (ambientConj f), ambientConj_apply f] with x hx hy
  rw [hx, hy]
  simp only [starRingEnd_apply, star_star]

/-- An embedded smooth test is represented by the test itself. -/
private theorem testLp_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] {U : Opens Point} (g : 𝓓(U, V)) :
    (testLp U g : Point → V) =ᵐ[MeasureTheory.volume] (g : Point → V) :=
  MemLp.coeFn_toLp (g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport)

/-- Ambient conjugation of an embedded test is the embedded conjugate test. -/
private theorem ambientConj_testLp {U : Opens Point} (g : 𝓓(U, ℂ)) :
    ambientConj (testLp U g) = testLp U (conjTest g) := by
  apply Lp.ext
  filter_upwards [ambientConj_apply (testLp U g), testLp_ae g, testLp_ae (conjTest g)]
    with x hx hy hz
  rw [hx, hy, hz, conjTest_apply]

/-- The physical closure regarded as a real submodule. -/
private abbrev realPhysicalSubmodule (U : Opens Point) : Submodule ℝ (Ambient ℂ) where
  carrier := (testLp (V := ℂ) U).range.topologicalClosure
  zero_mem' := (testLp (V := ℂ) U).range.topologicalClosure.zero_mem
  add_mem' := (testLp (V := ℂ) U).range.topologicalClosure.add_mem
  smul_mem' c _x hx := (testLp (V := ℂ) U).range.topologicalClosure.smul_of_tower_mem (r := c) hx

/-- Conjugation preserves the closed physical test range. -/
def physicalConj (U : Opens Point) : Physical U →L[ℝ] Physical U := by
  change ↥(realPhysicalSubmodule U) →L[ℝ] ↥(realPhysicalSubmodule U)
  exact (ambientConj.domRestrict (realPhysicalSubmodule U)).codRestrict _ (fun f => by
    refine closure_minimal (s := Set.range (testLp (V := ℂ) U)) ?_
      (isClosed_closure.preimage ambientConj.continuous) f.property
    rintro _ ⟨g, rfl⟩
    have h := ambientConj_testLp g
    change ambientConj (testLp U g) ∈ (testLp (V := ℂ) U).range.topologicalClosure
    rw [h]
    exact (testLp (V := ℂ) U).range.le_topologicalClosure
      (LinearMap.mem_range_self (testLp (V := ℂ) U) (conjTest g)))

/-- Physical conjugation evaluates to ambient conjugation. -/
@[simp] theorem physicalConj_apply {U : Opens Point} (f : Physical U) :
    (physicalConj U f : Ambient ℂ) = ambientConj f := by
  unfold physicalConj
  rfl

/-- Physical conjugation is involutive. -/
theorem physicalConj_involutive {U : Opens Point} (f : Physical U) :
    physicalConj U (physicalConj U f) = f := by
  apply Subtype.ext
  rw [physicalConj_apply, physicalConj_apply, ambientConj_involutive]

/-- Conjugation preserves the gradient of a smooth test. -/
private theorem smoothGradient_conjTest {U : Opens Point} (f : 𝓓(U, ℂ)) (x : Point) :
    smoothGradient U (conjTest f) x = jetConj (smoothGradient U f x) := by
  rw [smoothGradient_apply, smoothGradient_apply]
  have hf : DifferentiableAt ℝ f x := (f.contDiff.differentiable (by simp)).differentiableAt
  have hd : fderiv ℝ (conjTest f) x = Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x) :=
    (Complex.conjCLE.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [hd]
  ext i
  rfl

/-- Ambient conjugation of an embedded gradient is the gradient of the conjugate test. -/
private theorem ambientJetConj_gradientLp {U : Opens Point} (g : 𝓓(U, ℂ)) :
    ambientJetConj (gradientLp U g) = gradientLp U (conjTest g) := by
  change ambientJetConj (testLp U (smoothGradient U g)) =
    testLp U (smoothGradient U (conjTest g))
  apply Lp.ext
  filter_upwards [ambientJetConj_apply (testLp U (smoothGradient U g)),
    testLp_ae (smoothGradient U g), testLp_ae (smoothGradient U (conjTest g))] with x hx hy hz
  rw [hx, hy, hz, smoothGradient_conjTest]

/-- The gradient-energy closure regarded as a real submodule. -/
private abbrev realEnergySubmodule (U : Opens Point) : Submodule ℝ (Ambient Jet) where
  carrier := (gradientLp U).range.topologicalClosure
  zero_mem' := (gradientLp U).range.topologicalClosure.zero_mem
  add_mem' := (gradientLp U).range.topologicalClosure.add_mem
  smul_mem' c _x hx := (gradientLp U).range.topologicalClosure.smul_of_tower_mem (r := c) hx

/-- Conjugation preserves the closed gradient-energy test range. -/
def energyConj (U : Opens Point) : Energy U →L[ℝ] Energy U := by
  change ↥(realEnergySubmodule U) →L[ℝ] ↥(realEnergySubmodule U)
  exact (ambientJetConj.domRestrict (realEnergySubmodule U)).codRestrict _ (fun f => by
    refine closure_minimal (s := Set.range (gradientLp U)) ?_
      (isClosed_closure.preimage ambientJetConj.continuous) f.property
    rintro _ ⟨g, rfl⟩
    have h := ambientJetConj_gradientLp g
    change ambientJetConj (gradientLp U g) ∈ (gradientLp U).range.topologicalClosure
    rw [h]
    exact (gradientLp U).range.le_topologicalClosure
      (LinearMap.mem_range_self (gradientLp U) (conjTest g)))

/-- Energy conjugation evaluates to coordinatewise ambient conjugation. -/
private theorem energyConj_apply {U : Opens Point} (f : Energy U) :
    (energyConj U f : Ambient Jet) = ambientJetConj f := by
  unfold energyConj
  rfl

/-- Coordinatewise conjugation is involutive on the ambient space. -/
private theorem ambientJetConj_involutive (g : Ambient Jet) :
    ambientJetConj (ambientJetConj g) = g := by
  apply Lp.ext
  filter_upwards [ambientJetConj_apply (ambientJetConj g), ambientJetConj_apply g] with x hx hy
  rw [hx, hy]
  ext i
  change starRingEnd ℂ (starRingEnd ℂ (g x i)) = g x i
  simp

/-- Energy conjugation is involutive. -/
theorem energyConj_involutive {U : Opens Point} (f : Energy U) :
    energyConj U (energyConj U f) = f := by
  apply Subtype.ext
  rw [energyConj_apply, energyConj_apply, ambientJetConj_involutive]

/-- Conjugation reverses the ambient inner product by conjugating it. -/
private theorem ambientConj_inner (x y : Ambient ℂ) :
    inner ℂ (ambientConj x) (ambientConj y) = starRingEnd ℂ (inner ℂ x y) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [ambientConj_apply x, ambientConj_apply y] with z hx hy
  rw [hx, hy]
  simp only [RCLike.inner_apply, map_mul]

/-- Conjugation reverses the ambient vector-valued inner product by conjugating it. -/
private theorem ambientJetConj_inner (x y : Ambient Jet) :
    inner ℂ (ambientJetConj x) (ambientJetConj y) = starRingEnd ℂ (inner ℂ x y) := by
  have hj : ∀ (w : Jet) (i : Fin 3), jetConj w i = starRingEnd ℂ (w i) := fun _ _ => rfl
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [ambientJetConj_apply x, ambientJetConj_apply y] with z hx hy
  rw [hx, hy]
  simp only [PiLp.inner_apply, hj, map_sum, RCLike.inner_apply, map_mul]

/-- Conjugation reverses the complex physical inner product by conjugating it. -/
theorem physicalConj_inner {U : Opens Point} (x y : Physical U) :
    inner ℂ (physicalConj U x) (physicalConj U y) = starRingEnd ℂ (inner ℂ x y) :=
  ambientConj_inner (x : Ambient ℂ) (y : Ambient ℂ)

/-- Conjugation reverses the energy inner product by conjugating it. -/
theorem energyConj_inner {U : Opens Point} (x y : Energy U) :
    inner ℂ (energyConj U x) (energyConj U y) = starRingEnd ℂ (inner ℂ x y) :=
  ambientJetConj_inner (x : Ambient Jet) (y : Ambient Jet)

/-- Physical conjugation maps an embedded test to the embedded conjugate test. -/
theorem physicalConj_testValue {U : Opens Point} (f : 𝓓(U, ℂ)) :
    physicalConj U (testValue U f) = testValue U (conjTest f) :=
  Subtype.ext (ambientConj_testLp f)

/-- Energy conjugation maps an embedded gradient to the gradient of the conjugated test. -/
theorem energyConj_testEnergy {U : Opens Point} (f : 𝓓(U, ℂ)) :
    energyConj U (testEnergy U f) = testEnergy U (conjTest f) :=
  Subtype.ext (ambientJetConj_gradientLp f)

/-- Conjugation commutes with the Friedrichs inclusion on bounded domains. -/
theorem inclusion_conj {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (v : Energy U) : inclusion U (energyConj U v) = physicalConj U (inclusion U v) := by
  refine DenseRange.induction_on (dense_toClosedRange (gradientLp U))
    (p := fun v : Energy U => inclusion U (energyConj U v) = physicalConj U (inclusion U v))
    v (isClosed_eq ((inclusion U).continuous.comp (energyConj U).continuous)
      (physicalConj U |>.continuous.comp (inclusion U).continuous)) ?_
  intro f
  change inclusion U (energyConj U (testEnergy U f)) =
    physicalConj U (inclusion U (testEnergy U f))
  rw [inclusion_on_test hU f, energyConj_testEnergy f, inclusion_on_test hU (conjTest f)]
  exact (physicalConj_testValue f).symm

/-- Conjugation preserves the Friedrichs graph relation with a real eigenvalue. -/
theorem graph_conj {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    {u f : Physical U} (h : graph U u f) :
    graph U (physicalConj U u) (physicalConj U f) := by
  obtain ⟨v, hv, hform⟩ := h
  refine ⟨energyConj U v, ?_, ?_⟩
  · rw [inclusion_conj hU, hv]
  · intro z
    have hz := congrArg (starRingEnd ℂ) (hform (energyConj U z))
    change (starRingEnd ℂ) (inner ℂ v (energyConj U z)) =
      (starRingEnd ℂ) (inner ℂ f (inclusion U (energyConj U z))) at hz
    rw [← energyConj_inner] at hz
    rw [← physicalConj_inner] at hz
    simpa only [form, inclusion_conj hU, energyConj_involutive, physicalConj_involutive,
      starRingEnd_apply, star_star] using hz

/-- Conjugation commutes with the variational resolvent on bounded domains. -/
theorem resolvent_conj {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (f : Physical U) : resolvent U (physicalConj U f) = physicalConj U (resolvent U f) := by
  apply (graph_iff_resolvent _ _).mp
  exact graph_conj hU ((graph_iff_resolvent _ _).mpr rfl)

end HearingTetrahedra.Dirichlet
