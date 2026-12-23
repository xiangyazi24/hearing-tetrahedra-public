import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Diagonal complex Gaussians in finite-dimensional Euclidean space

The coefficients of the different squared coordinates may have either imaginary sign in the
boundary formula. No separated-amplitude hypothesis is required. The oscillatory boundary is
taken only after applying the Gaussian to a Schwartz test. 
-/

noncomputable section

open Complex Filter MeasureTheory
open scoped FourierTransform Topology BigOperators SchwartzMap RealInnerProductSpace
open WithLp

namespace HearingTetrahedra.StationaryPhase.Diagonal

variable {ι : Type*} [Fintype ι]

/-- The diagonal Gaussian on the Euclidean space of coordinates. -/
def diagKernel (b : ι → ℂ) (x : EuclideanSpace ℝ ι) : ℂ :=
  Complex.exp (-∑ i, b i * (x i : ℂ)^2)

/-- Dual coefficients for the Fourier transform with the two-pi convention. -/
def dual (b : ι → ℂ) (i : ι) : ℂ := (Real.pi : ℂ)^2 / b i

/-- The determinant factor, with one principal square root per coordinate.
In particular the mixed-sign boundary is not a square root of the product. -/
def factor (b : ι → ℂ) : ℂ := ∏ i, ((Real.pi : ℂ) / b i) ^ (1/2 : ℂ)

/-- Pairing, without a Fourier transform of an untested undamped constant. -/
def diagPair (b : ι → ℂ) (a : EuclideanSpace ℝ ι → ℂ) : ℂ :=
  ∫ x : EuclideanSpace ℝ ι, diagKernel b x * a x

/-- A diagonal Gaussian with positive damping is integrable. -/
private theorem integrable_diagKernel {b : ι → ℂ} (hb : ∀ i, 0 < (b i).re) :
    Integrable (diagKernel b) := by
  rw [← (PiLp.volume_preserving_toLp ι).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simpa [diagKernel, Function.comp_def] using
    GaussianFourier.integrable_cexp_neg_sum_mul_add hb (fun _ => (0 : ℂ))

/-- The Fourier transform of a damped diagonal Gaussian is diagonal. -/
private theorem fourier_diagKernel {b : ι → ℂ} (hb : ∀ i, 0 < (b i).re)
    (w : EuclideanSpace ℝ ι) :
    𝓕 (diagKernel b) w = factor b * diagKernel (dual b) w := by
  simp only [Real.fourier_eq', diagKernel, smul_eq_mul, ← Complex.exp_add]
  rw [← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  let c : ι → ℂ := fun i => -(2*(Real.pi : ℂ)*I)*(w i : ℂ)
  have hp (x : ι → ℝ) :
      ((↑(-2 * Real.pi * ⟪toLp 2 x, w⟫) : ℂ) * I) + (-∑ i, b i * (x i : ℂ)^2) =
      -(∑ i, b i * (x i : ℂ)^2) + ∑ i, c i * (x i : ℂ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, c]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∫ x : ι → ℝ, Complex.exp (((↑(-2 * Real.pi * ⟪toLp 2 x, w⟫) : ℂ) * I) +
    (-∑ i, b i * (x i : ℂ)^2))) = _
  simp_rw [hp]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add hb c]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  unfold factor
  congr 2
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hn : b i ≠ 0 := by intro h; simpa [h] using hb i
  unfold c dual
  field_simp [hn]
  ring_nf
  simp [Complex.I_sq]

/-- Fourier transpose of a positively damped diagonal Gaussian. -/
private theorem transpose_positive {b : ι → ℂ} (hb : ∀ i, 0 < (b i).re)
    (g : SchwartzMap (EuclideanSpace ℝ ι) ℂ) :
    diagPair b (𝓕 g : SchwartzMap (EuclideanSpace ℝ ι) ℂ) =
      factor b * diagPair (dual b) g := by
  have hflip :
      (∫ x, (𝓕 (diagKernel b)) x * g x) =
        ∫ x, diagKernel b x * (𝓕 g : SchwartzMap (EuclideanSpace ℝ ι) ℂ) x := by
    simpa [SchwartzMap.fourier_coe, smul_eq_mul] using!
      (VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ (EuclideanSpace ℝ ι)) Real.continuous_fourierChar continuous_inner (integrable_diagKernel hb)
        (g.integrable (μ := volume)))
  simp_rw [fourier_diagKernel hb] at hflip
  simpa only [diagPair, mul_assoc, integral_const_mul] using hflip.symm

/-- Nonnegative damping bounds the Gaussian kernel by one. -/
private theorem norm_kernel_le {b : ι → ℂ} (hb : ∀ i, 0 ≤ (b i).re)
    (x : EuclideanSpace ℝ ι) : ‖diagKernel b x‖ ≤ 1 := by
  rw [diagKernel, Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, neg_nonpos,
    Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [← Complex.ofReal_pow]
  change 0 ≤ (b i * (((x i)^2 : ℝ) : ℂ)).re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (hb i) (sq_nonneg _)

/-- Dominated convergence of Gaussian pairings at an oscillatory boundary. -/
private theorem limit_pair {T : Type*} {l : Filter T} [l.IsCountablyGenerated]
    {b : T → ι → ℂ} {b₀ : ι → ℂ} (h : ∀ i, Tendsto (fun t => b t i) l (𝓝 (b₀ i)))
    (hr : ∀ᶠ t in l, ∀ i, 0 ≤ (b t i).re)
    (g : SchwartzMap (EuclideanSpace ℝ ι) ℂ) :
    Tendsto (fun t => diagPair (b t) g) l (𝓝 (diagPair b₀ g)) := by
  unfold diagPair
  apply tendsto_integral_filter_of_dominated_convergence (fun x : EuclideanSpace ℝ ι => ‖g x‖)
  · exact .of_forall fun t =>
      ((show Continuous (diagKernel (b t)) by unfold diagKernel; fun_prop).mul
        g.continuous).aestronglyMeasurable
  · filter_upwards [hr] with t ht
    exact .of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_kernel_le ht x)
  · exact g.integrable.norm
  · exact .of_forall fun x => by
      have he : Tendsto (fun t => ∑ i, b t i * (x i : ℂ)^2) l
          (𝓝 (∑ i, b₀ i * (x i : ℂ)^2)) :=
        tendsto_finsetSum _ (fun i _ => (h i).mul_const _)
      unfold diagKernel
      exact ((Complex.continuous_exp.tendsto _).comp he.neg).mul_const _

/-- The exact mixed-sign diagonal Fresnel identity in finite dimension. -/
theorem chirp_transpose {b : ι → ℂ} (hre : ∀ i, (b i).re = 0)
    (him : ∀ i, (b i).im ≠ 0) (g : SchwartzMap (EuclideanSpace ℝ ι) ℂ) :
    diagPair b (𝓕 g : SchwartzMap (EuclideanSpace ℝ ι) ℂ) =
      factor b * diagPair (dual b) g := by
  let z (ε : ℝ) (i : ι) : ℂ := (ε : ℂ) + b i
  have hb (i : ι) : b i ≠ 0 := by
    intro h
    exact him i (by simp [h])
  have hz (i : ι) : Tendsto (fun ε => z ε i) (𝓝[>] (0 : ℝ)) (𝓝 (b i)) := by
    simpa [z] using ((Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).add_const (b i)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, 0 < (z ε i).re := by
    filter_upwards [self_mem_nhdsWithin] with ε hε i
    simpa [z, hre] using (show 0 < ε from hε)
  have hd (i : ι) : Tendsto (fun ε => dual (z ε) i) (𝓝[>] (0 : ℝ)) (𝓝 (dual b i)) :=
    tendsto_const_nhds.div (hz i) (hb i)
  have hdpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ (dual (z ε) i).re := by
    filter_upwards [hpos] with ε hε i
    unfold dual
    rw [div_eq_mul_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_nonneg (sq_nonneg _) (div_nonneg (hε i).le (Complex.normSq_nonneg _))
  have hf : Tendsto (fun ε => factor (z ε)) (𝓝[>] (0 : ℝ)) (𝓝 (factor b)) := by
    unfold factor
    apply tendsto_finsetProd
    intro i _
    have hs : ((Real.pi : ℂ) / b i) ∈ Complex.slitPlane := by
      apply Or.inr
      rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.inv_im]
      exact mul_ne_zero Real.pi_ne_zero (div_ne_zero (neg_ne_zero.mpr (him i))
        (Complex.normSq_pos.mpr (hb i)).ne')
    exact (_root_.continuousAt_cpow_const (b := (1/2 : ℂ)) hs).tendsto.comp
      (tendsto_const_nhds.div (hz i) (hb i))
  have hl := limit_pair hz (hpos.mono fun _ h i => (h i).le) (𝓕 g)
  have hr := hf.mul (limit_pair hd hdpos g)
  exact tendsto_nhds_unique hl
    (hr.congr' (hpos.mono fun ε h => (transpose_positive h g).symm))

end HearingTetrahedra.StationaryPhase.Diagonal
