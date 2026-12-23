import HearingTetrahedra.Wave.ForbiddenTrace.JointCutoff
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The normalized box and its Fourier coefficients

Pull a rectangular chart back to one Euclidean unit cube before selecting
the dual lattice. The coefficient is then a sample of Mathlib's Euclidean
Fourier transform, with a negative sign and no volume or 2π prefactor.
The positive character occurs in reconstruction. An arbitrary other
lattice with no change of chart does not have this property.
-/

noncomputable section
open MeasureTheory Set
open scoped SchwartzMap FourierTransform BigOperators
namespace HearingTetrahedra.Wave.ForbiddenTrace

variable {ι : Type*} [Fintype ι]

/-- The half-open normalized cube; other choices of its null boundary give
the same coefficients. Buffered tests vanish on a neighborhood of that boundary. -/
def unitCell (o : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ i, x i ∈ Ioc (o i) (o i+1)}

private theorem unitCell_measurable (o : ι → ℝ) : MeasurableSet (unitCell o) := by
  change MeasurableSet {x : ι → ℝ | ∀ i, x i ∈ Ioc (o i) (o i+1)}
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc

/-- A choice-free description of the periodic representative as a function.
At every point of the fundamental cell it agrees with the original test. -/
def unitCellRepresentative (o : ι → ℝ) (a : 𝓢(EuclideanSpace ℝ ι,ℂ)) :
    UnitAddTorus ι → ℂ :=
  fun t => a (WithLp.toLp 2 ((UnitAddTorus.measurableEquivPiIoc o t).val))

theorem unitCellRepresentative_on_chart (o : ι → ℝ) (a : 𝓢(EuclideanSpace ℝ ι,ℂ))
    {x : ι → ℝ} (hx : x ∈ unitCell o) :
    unitCellRepresentative o a (fun i => (x i : UnitAddCircle)) = a (WithLp.toLp 2 x) := by
  let y : {x : ι → ℝ // ∀ i, x i ∈ Ioc (o i) (o i+1)} := ⟨x,hx⟩
  change a (WithLp.toLp 2 (((UnitAddTorus.measurableEquivPiIoc o)
    ((UnitAddTorus.measurableEquivPiIoc o).symm y)).val)) = _
  rw [MeasurableEquiv.apply_symm_apply]

/-- Embedding of integer frequencies in the Euclidean Fourier domain. -/
def integerFrequency (n : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => (n i : ℝ))

private theorem negative_character_on_chart (n : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) =
      Complex.exp (((-2 * Real.pi * inner ℝ (WithLp.toLp 2 x) (integerFrequency n) : ℝ) : ℂ) *
        Complex.I) := by
  change (∏ i, fourier ((-n) i) (x i : UnitAddCircle)) = _
  simp_rw [fourier_coe_apply, Pi.neg_apply, Int.cast_neg, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply]
  simp only [integerFrequency, PiLp.toLp_apply, Real.inner_apply,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sum,
    Complex.ofReal_intCast, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Haar coefficient in the normalized chart, identified with the
Euclidean Fourier transform. -/
theorem unitCellCoefficient_eq_fourier (o : ι → ℝ) (a : 𝓢(EuclideanSpace ℝ ι,ℂ))
    (outside : ∀ x : ι → ℝ, x ∉ unitCell o → a (WithLp.toLp 2 x) = 0)
    (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (unitCellRepresentative o a) n = (𝓕 a) (integerFrequency n) := by
  let G := fun x : EuclideanSpace ℝ ι =>
    Complex.exp (((-2*Real.pi*inner ℝ x (integerFrequency n) : ℝ) : ℂ)*Complex.I) • a x
  calc
    _ = ∫ x in unitCell o, UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) •
          unitCellRepresentative o a (fun i => (x i : UnitAddCircle)) :=
      UnitAddTorus.mFourierCoeff_eq_integral _ _ o
    _ = ∫ x in unitCell o, G (WithLp.toLp 2 x) := by
      apply setIntegral_congr_fun (unitCell_measurable o)
      intro x hx
      dsimp only
      rw [negative_character_on_chart, unitCellRepresentative_on_chart o a hx]
    _ = ∫ x : ι → ℝ, G (WithLp.toLp 2 x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [G, outside x hx]
    _ = ∫ x, G x :=
      (PiLp.volume_preserving_toLp ι).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding G
    _ = _ := by
      change (∫ x, G x) = 𝓕 (a : EuclideanSpace ℝ ι → ℂ) (integerFrequency n)
      rw [Real.fourier_eq']
      
end HearingTetrahedra.Wave.ForbiddenTrace

