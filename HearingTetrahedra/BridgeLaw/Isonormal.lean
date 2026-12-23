import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# A Gaussian linear isometry

Independent standard Gaussian coordinates indexed by a Hilbert basis define a
linear isometry from the Hilbert space to square-integrable random variables.
Every value is a centered Gaussian variable, and the values form a Gaussian
process whose covariance is the inner product.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeLaw

variable {ι : Type*}

/-- The law of independent standard Gaussian coordinates. -/
def coordLaw (ι : Type*) : Measure (ι → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

/-- The coordinate law is a probability law. -/
instance : IsProbabilityMeasure (coordLaw ι) := by
  unfold coordLaw
  infer_instance

/-- Each coordinate has the standard Gaussian law. -/
theorem measurePreserving_coord (i : ι) :
    MeasurePreserving (fun ω : ι → ℝ => ω i) (coordLaw ι) (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi (fun _ : ι => gaussianReal 0 1) i

/-- Each coordinate is square integrable. -/
theorem memLp_coord (i : ι) : MemLp (fun ω : ι → ℝ => ω i) 2 (coordLaw ι) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving (measurePreserving_coord i)

/-- A coordinate as a square-integrable random variable. -/
def coordLp (i : ι) : Lp ℝ 2 (coordLaw ι) := (memLp_coord i).toLp _

/-- The characteristic function of a finite linear combination of coordinates. -/
theorem integral_exp_coord (s : Finset ι) (c : ι → ℝ) :
    ∫ ω, Complex.exp ((∑ i ∈ s, c i * ω i : ℝ) * Complex.I) ∂coordLaw ι =
      Complex.exp (-(∑ i ∈ s, c i ^ 2 : ℝ) / 2) := by
  have h := integral_restrict_infinitePi (μ := fun _ : ι => gaussianReal 0 1) (s := s)
    (f := fun y : s → ℝ => Complex.exp ((∑ i : s, c i * y i : ℝ) * Complex.I))
    (Continuous.aestronglyMeasurable (by fun_prop))
  have hs (ω : ι → ℝ) : ∑ i ∈ s, c i * ω i = ∑ i : s, c i * s.restrict ω i := by
    rw [← Finset.sum_coe_sort]
    rfl
  simp_rw [hs]
  refine (h.trans ?_)
  simp_rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod
    (f := fun (i : s) (y : ℝ) => Complex.exp ((c i * y : ℝ) * Complex.I))]
  have hi (i : s) : ∫ y, Complex.exp ((c i * y : ℝ) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-(c i ^ 2 : ℝ) / 2) := by
    have hc := charFun_gaussianReal (μ := 0) (v := 1) (c i)
    rw [charFun_apply_real] at hc
    push_cast
    rw [hc]
    congr 1
    push_cast
    ring
  simp_rw [hi]
  rw [← Complex.exp_sum, Finset.sum_coe_sort s (fun i => -((c i ^ 2 : ℝ) : ℂ) / 2)]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- The inner product of the real line is multiplication. -/
theorem inner_real (x y : ℝ) : ⟪x, y⟫ = x * y := by simp [mul_comm]

/-- The coordinates are orthonormal. -/
theorem orthonormal_coordLp : Orthonormal ℝ (coordLp (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have he : ⟪coordLp i, coordLp j⟫ = ∫ ω : ι → ℝ, ω i * ω j ∂coordLaw ι := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_coord i).coeFn_toLp, (memLp_coord j).coeFn_toLp] with ω h1 h2
    rw [coordLp, coordLp, h1, h2, inner_real]
  rw [he]
  split_ifs with h
  · subst h
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at hv
    have hm := (measurePreserving_coord (ι := ι) i).map_eq
    have hsq : ∫ y : ℝ, y * y ∂(coordLaw ι).map (fun ω => ω i) =
        ∫ ω : ι → ℝ, ω i * ω i ∂coordLaw ι :=
      integral_map (measurable_pi_apply i).aemeasurable
        (continuous_id.mul continuous_id).aestronglyMeasurable
    rw [← hsq, hm]
    simpa [pow_two] using hv
  · have hind : IndepFun (fun ω : ι → ℝ => ω i) (fun ω => ω j) (coordLaw ι) :=
      (iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x)
        (fun _ => measurable_id)).indepFun h
    have h0 : ∫ ω : ι → ℝ, ω i ∂coordLaw ι = 0 := by
      rw [← integral_map (φ := fun ω : ι → ℝ => ω i) (f := fun y => y)
        (measurable_pi_apply i).aemeasurable (by fun_prop), (measurePreserving_coord i).map_eq]
      simp
    rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable, h0, zero_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The linear isometry sending each vector to its Gaussian random variable. -/
def noise (b : HilbertBasis ι ℝ H) : H →ₗᵢ[ℝ] Lp ℝ 2 (coordLaw ι) :=
  (orthonormal_coordLp (ι := ι)).orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry

/-- The isometry sends each basis vector to its coordinate. -/
theorem noise_basis (b : HilbertBasis ι ℝ H) (i : ι) : noise b (b i) = coordLp i := by
  classical
  have h := (orthonormal_coordLp (ι := ι)).orthogonalFamily.linearIsometry_apply_single
    (i := i) (1 : ℝ)
  rw [noise, LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry, b.repr_self, h,
    LinearIsometry.toSpanSingleton_apply, one_smul]

/-- The mean absolute value of a square-integrable variable is at most its norm. -/
theorem integral_norm_le_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : Lp ℝ 2 P) : ∫ ω, ‖f ω‖ ∂P ≤ ‖f‖ := by
  rw [Lp.norm_def, integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f),
    ← eLpNorm_one_eq_lintegral_enorm]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable f))

/-- The unit complex exponential is a contraction of the real line. -/
theorem norm_exp_sub_exp_le (x y : ℝ) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ ‖x - y‖ := by
  have h : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * (x - y : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The exponential of a random variable is integrable on the unit circle. -/
theorem integrable_exp_mul_I {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    Integrable (fun ω => Complex.exp (f ω * Complex.I)) P := by
  refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact Complex.continuous_exp.comp_aestronglyMeasurable
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf).mul_const _)
  · rw [Complex.norm_exp_ofReal_mul_I]

/-- The characteristic function at one is continuous for the square-integrable norm. -/
theorem continuous_integral_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] :
    Continuous fun f : Lp ℝ 2 P => ∫ ω, Complex.exp (f ω * Complex.I) ∂P := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← integral_sub (integrable_exp_mul_I (Lp.aestronglyMeasurable f))
      (integrable_exp_mul_I (Lp.aestronglyMeasurable g))]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae ?_ ?_ ?_).trans
    (integral_norm_le_norm (f - g)))
  · exact ((integrable_exp_mul_I (Lp.aestronglyMeasurable f)).sub
      (integrable_exp_mul_I (Lp.aestronglyMeasurable g))).norm
  · exact ((Lp.memLp (f - g)).integrable (by norm_num)).norm
  · filter_upwards [Lp.coeFn_sub f g] with ω h
    rw [h, Pi.sub_apply]
    exact norm_exp_sub_exp_le _ _

/-- The characteristic functional of the Gaussian isometry. -/
theorem integral_exp_noise (b : HilbertBasis ι ℝ H) (h : H) :
    ∫ ω, Complex.exp (noise b h ω * Complex.I) ∂coordLaw ι =
      Complex.exp (-(‖h‖ ^ 2 : ℝ) / 2) := by
  have hcl : IsClosed {h : H | ∫ ω, Complex.exp (noise b h ω * Complex.I) ∂coordLaw ι =
      Complex.exp (-(‖h‖ ^ 2 : ℝ) / 2)} :=
    isClosed_eq (continuous_integral_exp.comp (noise b).continuous) (by fun_prop)
  have hsp : (Submodule.span ℝ (Set.range b) : Set H) ⊆
      {h : H | ∫ ω, Complex.exp (noise b h ω * Complex.I) ∂coordLaw ι =
        Complex.exp (-(‖h‖ ^ 2 : ℝ) / 2)} := by
    intro x hx
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx
    have hn : ‖c.sum fun i a => a • b i‖ ^ 2 = ∑ i ∈ c.support, c i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Finsupp.sum, b.orthonormal.inner_sum]
      simp [pow_two]
    have hf : noise b (c.sum fun i a => a • b i) = ∑ i ∈ c.support, c i • coordLp i := by
      rw [Finsupp.sum, map_sum]
      simp_rw [map_smul, noise_basis]
    have hae : (noise b (c.sum fun i a => a • b i) : (ι → ℝ) → ℝ) =ᵐ[coordLaw ι]
        fun ω => ∑ i ∈ c.support, c i * ω i := by
      rw [hf]
      have h1 := Lp.coeFn_finsetSum c.support fun i => c i • coordLp (ι := ι) i
      have h2 : ∀ᵐ ω ∂coordLaw ι, ∀ i ∈ c.support,
          (c i • coordLp i : Lp ℝ 2 (coordLaw ι)) ω = c i * ω i := by
        rw [Finset.eventually_all]
        intro i _
        filter_upwards [Lp.coeFn_smul (c i) (coordLp (ι := ι) i),
          (memLp_coord i).coeFn_toLp] with ω h3 h4
        rw [h3, Pi.smul_apply, coordLp, h4, smul_eq_mul]
      filter_upwards [h1, h2] with ω h3 h4
      rw [h3, Finset.sum_apply]
      exact Finset.sum_congr rfl h4
    rw [Set.mem_ofPred_eq, hn, ← integral_exp_coord]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [hω]
  have hd : closure (Submodule.span ℝ (Set.range b) : Set H) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe]
  have hx : h ∈ closure (Submodule.span ℝ (Set.range b) : Set H) := by
    rw [hd]
    exact Set.mem_univ h
  exact closure_minimal hsp hcl hx

/-- Every value of the Gaussian isometry has the centered Gaussian law whose
variance is the squared norm. -/
theorem map_noise (b : HilbertBasis ι ℝ H) (h : H) :
    (coordLaw ι).map (noise b h) = gaussianReal 0 (‖h‖₊ ^ 2) := by
  have hm : AEMeasurable (noise b h) (coordLaw ι) := (Lp.aestronglyMeasurable _).aemeasurable
  have : IsProbabilityMeasure ((coordLaw ι).map (noise b h)) := Measure.isProbabilityMeasure_map hm
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, integral_map hm (by fun_prop), charFun_gaussianReal]
  have ht := integral_exp_noise b (t • h)
  have hae : ∀ᵐ ω ∂coordLaw ι, noise b (t • h) ω = t * noise b h ω := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul t (noise b h)] with ω hω
    rw [hω, Pi.smul_apply, smul_eq_mul]
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at ht
  calc ∫ ω, Complex.exp (t * noise b h ω * Complex.I) ∂coordLaw ι
      = ∫ ω, Complex.exp (noise b (t • h) ω * Complex.I) ∂coordLaw ι := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with ω hω
        rw [hω, Complex.ofReal_mul]
    _ = _ := by
        rw [ht]
        congr 1
        push_cast
        ring

/-- The covariance of the Gaussian isometry is the inner product. -/
theorem integral_noise_mul (b : HilbertBasis ι ℝ H) (g h : H) :
    ∫ ω, noise b g ω * noise b h ω ∂coordLaw ι = ⟪g, h⟫ := by
  rw [← (noise b).inner_map_map g h, L2.inner_def]
  simp_rw [inner_real]

/-- The Gaussian isometry of a finite linear combination, as functions. -/
theorem noise_sum (b : HilbertBasis ι ℝ H) {κ : Type*} (s : Finset κ) (a : κ → ℝ) (h : κ → H) :
    ∀ᵐ ω ∂coordLaw ι, noise b (∑ k ∈ s, a k • h k) ω = ∑ k ∈ s, a k * noise b (h k) ω := by
  have h1 := Lp.coeFn_finsetSum s fun k => a k • noise b (h k)
  have h2 : ∀ᵐ ω ∂coordLaw ι, ∀ k ∈ s,
      (a k • noise b (h k) : Lp ℝ 2 (coordLaw ι)) ω = a k * noise b (h k) ω := by
    rw [Finset.eventually_all]
    intro k _
    filter_upwards [Lp.coeFn_smul (a k) (noise b (h k))] with ω h3
    rw [h3, Pi.smul_apply, smul_eq_mul]
  rw [map_sum]
  simp_rw [map_smul]
  filter_upwards [h1, h2] with ω h3 h4
  rw [h3, Finset.sum_apply]
  exact Finset.sum_congr rfl h4

/-- The Gaussian isometry of a difference, as functions. -/
theorem noise_sub (b : HilbertBasis ι ℝ H) (g h : H) :
    ∀ᵐ ω ∂coordLaw ι, noise b (g - h) ω = noise b g ω - noise b h ω := by
  rw [map_sub]
  exact Lp.coeFn_sub _ _

/-- The values of the Gaussian isometry form a Gaussian process indexed by the Hilbert space. -/
theorem isGaussianProcess_noise (b : HilbertBasis ι ℝ H) :
    IsGaussianProcess (fun (h : H) ω => noise b h ω) (coordLaw ι) where
  hasGaussianLaw I := by
    classical
    have hX : AEMeasurable (fun ω => I.restrict fun h => noise b h ω) (coordLaw ι) :=
      aemeasurable_pi_lambda _ fun i => (Lp.aestronglyMeasurable _).aemeasurable
    refine ⟨⟨fun L => ?_⟩⟩
    have hL (x : I → ℝ) : L x = ∑ i : I, L (Pi.single i 1) * x i := by
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (x i) : I → ℝ) = x i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    have hg : HasGaussianLaw
        (fun ω => noise b (∑ i : I, L (Pi.single i 1) • (i : H)) ω) (coordLaw ι) := by
      refine ⟨?_⟩
      have h := map_noise b (∑ i : I, L (Pi.single i 1) • (i : H))
      change IsGaussian ((coordLaw ι).map (noise b (∑ i : I, L (Pi.single i 1) • (i : H))))
      rw [h]
      infer_instance
    have hae : (fun ω => noise b (∑ i : I, L (Pi.single i 1) • (i : H)) ω) =ᵐ[coordLaw ι]
        L ∘ fun ω => I.restrict fun h => noise b h ω := by
      filter_upwards [noise_sum b Finset.univ (fun i : I => L (Pi.single i 1)) fun i => (i : H)]
        with ω hω
      rw [hω, Function.comp_apply, hL]
      rfl
    have hm := (hg.congr hae).map_eq_gaussianReal
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX, hm,
      integral_map hX (by fun_prop), variance_map (by fun_prop) hX]
    rfl

end HearingTetrahedra.BridgeLaw
