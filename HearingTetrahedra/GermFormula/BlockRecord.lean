import HearingTetrahedra.BridgeLaw.Process
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A two-sided, shared-path Wiener record

The two half paths are independent. Every label in the same block sees
the *same* two paths. We take the supremum of nonnegative exponentials
over rational times rather than a conditional supremum in the reals.
With a continuous modification this agrees with the full closed-interval
supremum. The definition makes sense before any integrability proof.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open MeasureTheory Set BridgeLaw
open scoped InnerProductSpace ENNReal BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Past and future are sampled in two independent copies of the Gaussian space. -/
abbrev TwoPaths (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := BridgeSpace E × BridgeSpace E

/-- The joint law. Independence here is only between the two time halves. -/
def twoPathLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Measure (TwoPaths E) :=
  (bridgeProb E).prod (bridgeProb E)

/-- The common drifted spatial sample at rational time. -/
def value (vmin vplus : E) (s : ℚ) (ω : TwoPaths E) : E :=
  if s < 0 then motion (-(s:ℝ)) ω.1 + (s:ℝ) • vmin
  else motion (s:ℝ) ω.2 + (s:ℝ) • vplus

/-- An exponential maximum on a specified subset of rational times. -/
def emax (lam : ℝ) (a vmin vplus : E) (times : Set ℚ) (ω : TwoPaths E) : ℝ≥0∞ :=
  ⨆ s : times, ENNReal.ofReal (Real.exp (lam * ⟪a,value vmin vplus s ω⟫_ℝ))

/-- Expanding an interval can only increase an exponential maximum. -/
theorem emax_mono (lam : ℝ) (a vmin vplus : E) {I J : Set ℚ} (h : I ⊆ J)
    (ω : TwoPaths E) : emax lam a vmin vplus I ω ≤ emax lam a vmin vplus J ω := by
  apply iSup_le
  intro s
  exact le_iSup_of_le (⟨s.1,h s.2⟩ : J) le_rfl

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_value (vmin vplus : E) (s : ℚ) :
    Measurable (value vmin vplus s) := by
  unfold value
  split <;> fun_prop

theorem measurable_emax (lam : ℝ) (a vmin vplus : E) (I : Set ℚ) :
    Measurable (emax lam a vmin vplus I) := by
  unfold emax
  apply Measurable.iSup
  intro s
  have h := measurable_value vmin vplus s
  fun_prop

/-- Full record amplitude. This is an extended nonnegative integral, so that a too-large drift
or a missing strict-deficit hypothesis does not silently assign zero to a divergent amplitude.
-/
def blockMoment {ι : Type*} [DecidableEq ι] (S : Finset ι) (pivot : ι)
    (a : ι → E) (lam : ℝ) (vmin vplus : E) : ℝ≥0∞ :=
  ∫⁻ ω, (emax lam (a pivot) vmin vplus (Icc 0 1) ω -
      emax lam (a pivot) vmin vplus (Iic 0) ω) *
      (∏ i ∈ S.erase pivot, emax lam (a i) vmin vplus univ ω) ∂twoPathLaw E

omit [MeasurableSpace E] [BorelSpace E] in
/-- In a singleton block no other path maximum occurs. -/
theorem singleton_blockMoment {ι : Type*} [DecidableEq ι] (i : ι) (a : ι → E)
    (lam : ℝ) (vmin vplus : E) :
    blockMoment {i} i a lam vmin vplus =
    ∫⁻ ω, emax lam (a i) vmin vplus (Icc 0 1) ω -
      emax lam (a i) vmin vplus (Iic 0) ω ∂twoPathLaw E := by
  simp [blockMoment]

omit [MeasurableSpace E] [BorelSpace E] in
/-- In a two-label block, the second full-line factor is inside the
same integral, not a multiplication of two expectations. -/
theorem pair_blockMoment {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (a : ι → E) (lam : ℝ) (vmin vplus : E) :
    blockMoment {i,j} i a lam vmin vplus =
    ∫⁻ ω, (emax lam (a i) vmin vplus (Icc 0 1) ω -
      emax lam (a i) vmin vplus (Iic 0) ω) *
        emax lam (a j) vmin vplus univ ω ∂twoPathLaw E := by
  simp [blockMoment,hij]

end HearingTetrahedra.GermFormula.BlockAmplitude

