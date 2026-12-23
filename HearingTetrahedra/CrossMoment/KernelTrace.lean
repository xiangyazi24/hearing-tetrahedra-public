import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Sectionwise Parseval for a real square-integrable kernel

Eigenfunction identities are stated for the scalar integral, almost
everywhere separately for each mode. No symmetry, pointwise kernel diagonal,
or trace-class/summability assumption is required for this result. -/

noncomputable section
namespace HearingTetrahedra.CrossMoment
open MeasureTheory Filter
variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem integral_product_inner (u v : Lp ℝ 2 μ) :
    inner ℝ u v = ∫ y, u y * v y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by simp [RCLike.inner_apply,mul_comm])

/-- Parseval on one L² section using its scalar function representative. -/
theorem section_parseval (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    {k : α → ℝ} (h : MemLp k 2 μ) :
    HasSum (fun i => (∫ y, k y * b i y ∂μ)^2) (∫ y, k y ^ 2 ∂μ) := by
  let u : Lp ℝ 2 μ := h.toLp k
  have hu : ⇑u =ᵐ[μ] k := h.coeFn_toLp
  have h₁ (i : ι) : inner ℝ u (b i) = ∫ y, k y * b i y ∂μ := by
    rw [integral_product_inner]
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    rw [hy]
  have h₂ (i : ι) : inner ℝ (b i) u = ∫ y, k y * b i y ∂μ :=
    (real_inner_comm u (b i)).trans (h₁ i)
  have h₀ : inner ℝ u u = ∫ y, k y ^ 2 ∂μ := by
    rw [integral_product_inner]
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    rw [hy,pow_two]
  simpa only [h₀,h₁,h₂,← pow_two] using b.hasSum_inner_mul_inner u u

/-- A countable positive series can be integrated termwise when its sum equals an integrable function almost everywhere. -/
theorem integral_nonnegative_series [Countable ι] {f : ι → α → ℝ} {s : α → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hpos : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x) (hs : Integrable s μ)
    (hseries : ∀ᵐ x ∂μ, HasSum (fun i => f i x) (s x)) :
    HasSum (fun i => ∫ x, f i x ∂μ) (∫ x, s x ∂μ) := by
  apply hasSum_integral_of_dominated_convergence f hf
  · intro i
    filter_upwards [hpos i] with x hx
    rw [Real.norm_of_nonneg hx]
  · exact hseries.mono fun _ h => h.summable
  · exact hs.congr (hseries.mono fun _ h => h.tsum_eq.symm)
  · exact hseries

/-- Square-integrable product kernels have square-integrable sections for
almost every first coordinate, without selecting representatives globally. -/
theorem kernel_section_memLp [SFinite μ] {K : α × α → ℝ}
    (hK : MemLp K 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, MemLp (fun y => K (x,y)) 2 μ := by
  have hI := (memLp_two_iff_integrable_sq hK.aestronglyMeasurable).mp hK
  filter_upwards [hK.aestronglyMeasurable.prodMk_left,hI.prod_right_ae] with x hx hi
  exact (memLp_two_iff_integrable_sq hx).mpr hi

/-- The squared Hilbert–Schmidt integral of a real scalar kernel is the
sum of squared eigenvalues when its action is diagonal in the given
countable Hilbert basis. The conclusion includes summability. -/
theorem kernel_square_hasSum [SFinite μ] [Countable ι]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (K : α × α → ℝ)
    (hK : MemLp K 2 (μ.prod μ)) (a : ι → ℝ)
    (hact : ∀ i, ∀ᵐ x ∂μ, (∫ y, K (x,y) * b i y ∂μ) = a i * b i x) :
    HasSum (fun i => (a i)^2) (∫ z, K z ^ 2 ∂(μ.prod μ)) := by
  let S (x : α) := ∫ y, K (x,y)^2 ∂μ
  let F (i : ι) (x : α) := (a i * b i x)^2
  have hI := (memLp_two_iff_integrable_sq hK.aestronglyMeasurable).mp hK
  have hs : Integrable S μ := hI.integral_prod_left
  have he : ∀ᵐ x ∂μ, HasSum (fun i => F i x) (S x) := by
    filter_upwards [kernel_section_memLp hK,ae_all_iff.mpr hact] with x hx ha
    simpa only [F,S,ha] using section_parseval b hx
  have hf (i : ι) : AEStronglyMeasurable (F i) μ := by
    have hi : AEStronglyMeasurable (fun x => b i x) μ := (Lp.memLp (b i)).aestronglyMeasurable
    dsimp only [F]
    fun_prop
  have hpos (i : ι) : ∀ᵐ x ∂μ, 0 ≤ F i x := ae_of_all _ (fun x => sq_nonneg _)
  have hton := integral_nonnegative_series hf hpos hs he
  have hunit (i : ι) : (∫ x, b i x ^ 2 ∂μ) = 1 := by
    calc
      _ = inner ℝ (b i) (b i) := by rw [integral_product_inner]; simp only [pow_two]
      _ = 1 := by rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow]
  have hF : (fun i => ∫ x, F i x ∂μ) = (fun i => (a i)^2) := by
    funext i
    simp only [F,mul_pow,integral_const_mul,hunit,mul_one]
  have hS : (∫ x, S x ∂μ) = ∫ z, K z ^ 2 ∂(μ.prod μ) := (integral_prod _ hI).symm
  rwa [hF,hS] at hton

end HearingTetrahedra.CrossMoment
