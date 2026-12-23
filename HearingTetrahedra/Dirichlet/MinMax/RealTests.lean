import HearingTetrahedra.Dirichlet.Eigenbasis
import HearingTetrahedra.ProblemStatement
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Real and complex compactly supported tests

Real tests in the Courant–Fischer definition are bundled as smooth compactly supported
functions and complexified by postcomposition. Real and imaginary parts of complex tests are
real tests. The Dirichlet mass and gradient energy agree exactly with the physical and energy
norms used by the Friedrichs construction.
-/

noncomputable section
namespace HearingTetrahedra.Dirichlet

open TetraGram MeasureTheory Set TopologicalSpace Filter Module End
open scoped Distributions ContDiff Topology InnerProductSpace BigOperators ENNReal
open OpenProblems.QEDM009

/-- Bundle a real function satisfying the Courant–Fischer test predicate. -/
def realTest (U : Opens Point) (u : E3 → ℝ) (hu : IsTestFn (U : Set Point) u) : 𝓓(U, ℝ) where
  toFun := u
  contDiff' := contDiff_infty.mpr hu.1
  hasCompactSupport' := hu.2.1
  tsupport_subset' := hu.2.2

/-- The bundled real test evaluates to the original function. -/
@[simp] theorem realTest_apply {U : Opens Point} (u : E3 → ℝ) (hu : IsTestFn (U : Set Point) u)
    (x : Point) : realTest U u hu x = u x := rfl

/-- Complexify a real smooth test by postcomposition. -/
def complexTest {U : Opens Point} (f : 𝓓(U, ℝ)) : 𝓓(U, ℂ) :=
  TestFunction.postcompCLM Complex.ofRealCLM f

/-- The real part of a complex smooth test. -/
def reTest {U : Opens Point} (f : 𝓓(U, ℂ)) : 𝓓(U, ℝ) :=
  TestFunction.postcompCLM Complex.reCLM f

/-- Complexification evaluates to the real test coerced to the complex numbers. -/
@[simp] theorem complexTest_apply {U : Opens Point} (f : 𝓓(U, ℝ)) (x : Point) :
    complexTest f x = (f x : ℂ) := rfl

/-- The real projection evaluates to the real part. -/
@[simp] theorem reTest_apply {U : Opens Point} (f : 𝓓(U, ℂ)) (x : Point) :
    reTest f x = (f x).re := rfl

/-- The physical L² pairing of two embedded complex tests is the integral pairing. -/
private theorem testLp_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]
    {U : Opens Point} (f g : 𝓓(U, V)) :
    inner ℂ (testLp U f) (testLp U g) = ∫ x, inner ℂ (f x) (g x) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hf : (testLp U f : Point → V) =ᵐ[MeasureTheory.volume] (f : Point → V) :=
    MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)
  have hg : (testLp U g : Point → V) =ᵐ[MeasureTheory.volume] (g : Point → V) :=
    MemLp.coeFn_toLp (g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport)
  filter_upwards [hf, hg] with x hx hy
  rw [hx, hy]

/-- The physical pairing of complexified real tests is the integral of their real product. -/
private theorem complexTest_inner {U : Opens Point} (f g : 𝓓(U, ℝ)) :
    inner ℂ (testValue U (complexTest f)) (testValue U (complexTest g)) =
      ∫ x, ((f x * g x : ℝ) : ℂ) := by
  change inner ℂ (testLp U (complexTest f)) (testLp U (complexTest g)) = _
  rw [testLp_inner]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [complexTest_apply, RCLike.inner_apply']
  change (starRingEnd ℂ) (f x : ℂ) * (g x : ℂ) = ((f x * g x : ℝ) : ℂ)
  rw [starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]

/-- The Courant–Fischer mass is exactly the squared physical norm of the complexified test. -/
theorem massSq_realTest {U : Opens Point} (u : E3 → ℝ) (hu : IsTestFn (U : Set Point) u) :
    massSq u = ‖testValue U (complexTest (realTest U u hu))‖ ^ 2 := by
  have hinner := complexTest_inner (realTest U u hu) (realTest U u hu)
  rw [inner_self_eq_norm_sq_to_K] at hinner
  rw [integral_complex_ofReal] at hinner
  have hreal : (∫ x, u x ^ 2) = ‖testValue U (complexTest (realTest U u hu))‖ ^ 2 := by
    apply Complex.ofReal_inj.mp
    convert hinner.symm using 1
    · simp only [realTest_apply, pow_two]
    · norm_cast
  simpa only [massSq, pow_two] using hreal

/-- Collect the real coordinate values of a real differential. -/
private def realSamples (d : Point →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => d (frame i))

/-- The coordinate vector of a real differential has the same squared norm. -/
private theorem realSamples_norm_sq (d : Point →L[ℝ] ℝ) :
    ‖realSamples d‖ ^ 2 = ‖d‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [realSamples, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  exact (frame.norm_dual d).symm

/-- Complexification preserves the squared norm of the packaged real gradient. -/
private theorem complex_samples_norm_sq (d : Point →L[ℝ] ℝ) :
    ‖samples (Complex.ofRealCLM.comp d)‖ ^ 2 = ‖d‖ ^ 2 := by
  rw [← realSamples_norm_sq d, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(d (frame i) : ℂ)‖ ^ 2 = ‖d (frame i)‖ ^ 2
  rw [Complex.norm_real]

/-- The derivative of a complexified real test is the complexified real derivative. -/
private theorem fderiv_complexTest {U : Opens Point} (f : 𝓓(U, ℝ)) (x : Point) :
    fderiv ℝ (complexTest f) x = Complex.ofRealCLM.comp (fderiv ℝ f x) := by
  have hf : DifferentiableAt ℝ f x := (f.contDiff.differentiable (by simp)).differentiableAt
  exact (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

/-- The packaged gradient of a complexified real test has squared norm equal to the real
Dirichlet energy density. -/
private theorem smoothGradient_complexTest_norm_sq {U : Opens Point} (f : 𝓓(U, ℝ)) (x : Point) :
    ‖smoothGradient U (complexTest f) x‖ ^ 2 = ‖fderiv ℝ f x‖ ^ 2 := by
  rw [smoothGradient_apply, fderiv_complexTest]
  exact complex_samples_norm_sq (fderiv ℝ f x)

/-- The Courant–Fischer Dirichlet energy is exactly the squared energy norm of the complexified
real test. -/
theorem energy_realTest {U : Opens Point} (u : E3 → ℝ) (hu : IsTestFn (U : Set Point) u) :
    energy u = ‖testEnergy U (complexTest (realTest U u hu))‖ ^ 2 := by
  have hinner : inner ℂ (testEnergy U (complexTest (realTest U u hu)))
      (testEnergy U (complexTest (realTest U u hu))) =
      ∫ x, inner ℂ (smoothGradient U (complexTest (realTest U u hu)) x)
        (smoothGradient U (complexTest (realTest U u hu)) x) := by
    change inner ℂ (testLp U (smoothGradient U (complexTest (realTest U u hu))))
      (testLp U (smoothGradient U (complexTest (realTest U u hu)))) = _
    rw [testLp_inner]
  rw [inner_self_eq_norm_sq_to_K] at hinner
  have hpoint : ∀ x, inner ℂ (smoothGradient U (complexTest (realTest U u hu)) x)
      (smoothGradient U (complexTest (realTest U u hu)) x) =
      ((‖fderiv ℝ u x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    have hd : fderiv ℝ (realTest U u hu) x = fderiv ℝ u x := rfl
    rw [← hd]
    have h := congrArg (fun r : ℝ => (r : ℂ)) (smoothGradient_complexTest_norm_sq
      (f := realTest U u hu) x)
    rw [Complex.ofReal_pow, Complex.ofReal_pow] at h
    exact h
  simp_rw [hpoint] at hinner
  rw [integral_complex_ofReal] at hinner
  apply Complex.ofReal_inj.mp
  unfold energy
  rw [Complex.ofReal_pow]
  exact hinner.symm

end HearingTetrahedra.Dirichlet
