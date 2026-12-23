import HearingTetrahedra.BridgeLaw.Isonormal
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# One Cameron-Martin tilt of the Gaussian sample

The scalar transform below applies to any finite linear probe of the
whole path simultaneously. Thus rational observation times do not have
to be rounded, and no change of measure at a random stopping time is
involved.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory ProbabilityTheory Real Set BridgeLaw
open scoped InnerProductSpace ENNReal NNReal
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def tiltWeight (b : HilbertBasis ι ℝ H) (a : H) (w : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (noise b a w - ‖a‖^2/2))

theorem measurable_tiltWeight (b : HilbertBasis ι ℝ H) (a : H) :
    Measurable (tiltWeight b a) := by
  exact ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp ((Lp.stronglyMeasurable (noise b a)).measurable.sub_const _))

def tiltedNoiseLaw (b : HilbertBasis ι ℝ H) (a : H) : Measure (ι → ℝ) :=
  (coordLaw ι).withDensity (tiltWeight b a)

private theorem noise_mgf_zero (b : HilbertBasis ι ℝ H) (a : H) (t : ℝ) :
    mgf (noise b a) (coordLaw ι) t = exp (‖a‖^2*t^2/2) := by
  simpa using mgf_gaussianReal (map_noise b a) t

private theorem noise_exp (b : HilbertBasis ι ℝ H) (a : H) :
    (∫ w, exp (noise b a w) ∂coordLaw ι) = exp (‖a‖^2/2) := by
  simpa [mgf] using noise_mgf_zero b a 1

instance tiltedNoise_probability (b : HilbertBasis ι ℝ H) (a : H) :
    IsProbabilityMeasure (tiltedNoiseLaw b a) := by
  have hi : Integrable (fun w => exp (noise b a w)) (coordLaw ι) := by
    by_contra hn
    have hz := integral_undef hn
    rw [noise_exp] at hz
    exact (exp_ne_zero _) hz
  constructor
  rw [tiltedNoiseLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hW (w) : tiltWeight b a w = ENNReal.ofReal (exp (-(‖a‖^2/2))) *
      ENNReal.ofReal (exp (noise b a w)) := by
    rw [tiltWeight,sub_eq_add_neg,add_comm,Real.exp_add,ENNReal.ofReal_mul (exp_nonneg _)]
  simp_rw [hW]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => exp_nonneg _),
    noise_exp,← ENNReal.ofReal_mul (exp_nonneg _),← exp_add,neg_add_cancel,Real.exp_zero,
    ENNReal.ofReal_one]

private theorem noise_tilt_sum (b : HilbertBasis ι ℝ H) (a v : H) (t : ℝ) :
    ∀ᵐ w ∂coordLaw ι, noise b (a + t • v) w = noise b a w + t * noise b v w := by
  rw [map_add,map_smul]
  filter_upwards [Lp.coeFn_add (noise b a) (t • noise b v),Lp.coeFn_smul t (noise b v)]
    with w h k
  rw [h,Pi.add_apply,k,Pi.smul_apply,smul_eq_mul]

/-- The one-dimensional Laplace transform under the physical exponential
tilt. The variance remains unchanged and the mean is exactly the inner
product with the tilt representer. -/
theorem tilted_noise_mgf (b : HilbertBasis ι ℝ H) (a v : H) (t : ℝ) :
    mgf (noise b v) (tiltedNoiseLaw b a) t =
      exp (⟪a,v⟫_ℝ*t + ‖v‖^2*t^2/2) := by
  unfold mgf tiltedNoiseLaw
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_tiltWeight _ _)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ w, exp (-(‖a‖^2/2))*exp (noise b (a+t • v) w) ∂coordLaw ι := by
      apply integral_congr_ae
      filter_upwards [noise_tilt_sum b a v t] with w h
      rw [tiltWeight,ENNReal.toReal_ofReal (exp_nonneg _),smul_eq_mul,h,← exp_add,← exp_add]
      congr 1
      ring
    _ = _ := by
      rw [integral_const_mul,noise_exp,← exp_add,norm_add_sq_real,real_inner_smul_right,
        norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      congr 1
      ring

/-- Tilted pushforward of each real test variable. -/
theorem map_tilted_noise (b : HilbertBasis ι ℝ H) (a v : H) :
    (tiltedNoiseLaw b a).map (noise b v) = gaussianReal ⟪a,v⟫_ℝ (‖v‖₊^2) := by
  let G := gaussianReal ⟪a,v⟫_ℝ (‖v‖₊^2)
  have eqmgf : mgf id G = mgf (noise b v) (tiltedNoiseLaw b a) := by
    funext t
    dsimp [G]
    rw [mgf_id_gaussianReal,tilted_noise_mgf]
    simp
  have he := eqOn_complexMGF_of_mgf eqmgf
  have he' : complexMGF id G = complexMGF (noise b v) (tiltedNoiseLaw b a) := by
    funext z
    exact he (by simp [G,integrableExpSet_id_gaussianReal])
  have hh := Measure.ext_of_complexMGF_eq (μ:=G) (μ':=tiltedNoiseLaw b a) aemeasurable_id
    (Lp.stronglyMeasurable (noise b v)).measurable.aemeasurable he'
  simpa [G] using hh.symm

end HearingTetrahedra.GermFormula.BlockAmplitude
