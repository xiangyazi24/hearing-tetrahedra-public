import HearingTetrahedra.BridgeLaw.Isonormal
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Exponential tilts and equality of laws for Gaussian families

Let `noise` be a Gaussian isometry of a real Hilbert space.  Weighting by the exponential of
one value translates every other value by its inner product with the tilting vector.  Two countable
families of values with the same inner products have the same law, and orthogonal families are
independent.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every value of the Gaussian isometry is measurable. -/
theorem measurable_noise (b : HilbertBasis ι ℝ H) (h : H) : Measurable (noise b h) :=
  (Lp.stronglyMeasurable _).measurable

/-- Every value of the Gaussian isometry is square integrable. -/
theorem memLp_noise (b : HilbertBasis ι ℝ H) (h : H) :
    MemLp (fun ω => noise b h ω) 2 (coordLaw ι) := Lp.memLp _

/-- The mean of a value vanishes. -/
theorem integral_noise (b : HilbertBasis ι ℝ H) (h : H) : ∫ ω, noise b h ω ∂coordLaw ι = 0 := by
  have h1 := integral_map (μ := coordLaw ι) (φ := fun ω => noise b h ω) (f := fun x : ℝ => x)
    (measurable_noise b h).aemeasurable (by fun_prop)
  rw [← h1]
  change ∫ x, x ∂(coordLaw ι).map (noise b h) = 0
  rw [map_noise]
  simp

/-- The covariance of two values is their inner product. -/
theorem covariance_noise (b : HilbertBasis ι ℝ H) (g h : H) :
    cov[fun ω => noise b g ω, fun ω => noise b h ω; coordLaw ι] = ⟪g, h⟫ := by
  rw [covariance_eq_sub (memLp_noise b g) (memLp_noise b h), integral_noise, integral_noise,
    mul_zero, sub_zero, ← integral_noise_mul b]
  rfl

/-- The one-dimensional exponential tilt of a centered Gaussian law is a translation. -/
theorem lintegral_exp_mul_gaussian (v : ℝ≥0) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) * F x ∂gaussianReal 0 v =
      ENNReal.ofReal (Real.exp (v / 2)) * ∫⁻ x, F (x + v) ∂gaussianReal 0 v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var, lintegral_dirac]
  have hmap : ∫⁻ x, F (x + v) ∂gaussianReal 0 v = ∫⁻ x, F x ∂gaussianReal (v : ℝ) v := by
    have h := gaussianReal_map_add_const (μ := 0) (v := v) (v : ℝ)
    rw [zero_add] at h
    rw [← h, lintegral_map hF (measurable_add_const _)]
  rw [hmap, gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hF,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 2
  simp only [gaussianPDFReal]
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- Weighting by the exponential of one Gaussian value translates every value of a countable
family by its inner product with the tilting vector. -/
theorem lintegral_exp_noise_mul (b : HilbertBasis ι ℝ H) {κ : Type*} [Countable κ] (h : H)
    (k : κ → H) {F : (κ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (noise b h ω)) * F (fun s => noise b (k s) ω) ∂coordLaw ι =
      ENNReal.ofReal (Real.exp (‖h‖ ^ 2 / 2)) *
        ∫⁻ ω, F (fun s => noise b (k s) ω + ⟪h, k s⟫) ∂coordLaw ι := by
  let β : κ → ℝ := fun s => ⟪h, k s⟫ / ‖h‖ ^ 2
  let p : κ → H := fun s => k s - β s • h
  have horth (s : κ) : ⟪h, p s⟫ = 0 := by
    simp only [p, β, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · have : ‖h‖ ^ 2 ≠ 0 := by positivity
      field_simp
      ring
  have hβ (s : κ) : β s * ‖h‖ ^ 2 = ⟪h, k s⟫ := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · have : ‖h‖ ^ 2 ≠ 0 := by positivity
      simp only [β]
      field_simp
  have hsplit : ∀ᵐ ω ∂coordLaw ι, ∀ s, noise b (k s) ω = β s * noise b h ω + noise b (p s) ω := by
    refine ae_all_iff.mpr fun s => ?_
    have h1 : k s = β s • h + p s := by simp [p]
    have h2 : (noise b (k s) : (ι → ℝ) → ℝ) =ᵐ[coordLaw ι]
        fun ω => β s * noise b h ω + noise b (p s) ω := by
      rw [h1, map_add, map_smul]
      filter_upwards [Lp.coeFn_add (β s • noise b h) (noise b (p s)),
        Lp.coeFn_smul (β s) (noise b h)] with ω h3 h4
      rw [h3, Pi.add_apply, h4, Pi.smul_apply, smul_eq_mul]
    exact h2
  have hind : IndepFun (fun ω => noise b h ω) (fun ω s => noise b (p s) ω) (coordLaw ι) := by
    have hg : IsGaussianProcess
        (Sum.elim (fun (_ : Unit) ω => noise b h ω) fun s ω => noise b (p s) ω) (coordLaw ι) := by
      have := (isGaussianProcess_noise b).comp_right (Sum.elim (fun _ : Unit => h) p)
      have he : (fun (h : H) ω => noise b h ω) ∘ Sum.elim (fun _ : Unit => h) p =
          Sum.elim (fun (_ : Unit) ω => noise b h ω) fun s ω => noise b (p s) ω := by
        funext s
        cases s <;> rfl
      rwa [he] at this
    have h1 := hg.indepFun_of_covariance_eq_zero
      (fun _ => (measurable_noise b h).aemeasurable)
      (fun s => (measurable_noise b (p s)).aemeasurable)
      (fun _ s => (covariance_noise b h (p s)).trans (horth s))
    exact h1.comp (φ := fun x : Unit → ℝ => x ()) (measurable_pi_apply ()) measurable_id
  have hY : Measurable fun ω s => noise b (p s) ω :=
    measurable_pi_lambda _ fun s => measurable_noise b (p s)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map (measurable_noise b h).aemeasurable
    hY.aemeasurable).mp hind
  let μ : Measure (κ → ℝ) := (coordLaw ι).map fun ω s => noise b (p s) ω
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hY.aemeasurable
  have hpair {G : ℝ × (κ → ℝ) → ℝ≥0∞} (hG : Measurable G) :
      ∫⁻ ω, G (noise b h ω, fun s => noise b (p s) ω) ∂coordLaw ι =
        ∫⁻ y, ∫⁻ x, G (x, y) ∂gaussianReal 0 (‖h‖₊ ^ 2) ∂μ := by
    rw [← lintegral_map (f := G) hG ((measurable_noise b h).prodMk hY), hprod]
    change ∫⁻ z, G z ∂((coordLaw ι).map (noise b h)).prod μ = _
    rw [map_noise, lintegral_prod_symm _ hG.aemeasurable]
  have hm : Measurable fun z : ℝ × (κ → ℝ) => fun s => β s * z.1 + z.2 s := by fun_prop
  have hl : ∫⁻ ω, ENNReal.ofReal (Real.exp (noise b h ω)) * F (fun s => noise b (k s) ω)
      ∂coordLaw ι = ∫⁻ ω, (fun z : ℝ × (κ → ℝ) => ENNReal.ofReal (Real.exp z.1) *
        F (fun s => β s * z.1 + z.2 s)) (noise b h ω, fun s => noise b (p s) ω) ∂coordLaw ι := by
    refine lintegral_congr_ae ?_
    filter_upwards [hsplit] with ω hω
    simp only [hω]
  have hr : ∫⁻ ω, F (fun s => noise b (k s) ω + ⟪h, k s⟫) ∂coordLaw ι =
      ∫⁻ ω, (fun z : ℝ × (κ → ℝ) => F (fun s => β s * (z.1 + ‖h‖ ^ 2) + z.2 s))
        (noise b h ω, fun s => noise b (p s) ω) ∂coordLaw ι := by
    refine lintegral_congr_ae ?_
    filter_upwards [hsplit] with ω hω
    simp only [hω, mul_add, hβ]
    congr 1
    funext s
    ring
  have hG1 : Measurable fun z : ℝ × (κ → ℝ) => ENNReal.ofReal (Real.exp z.1) *
      F (fun s => β s * z.1 + z.2 s) :=
    (by fun_prop : Measurable fun z : ℝ × (κ → ℝ) => ENNReal.ofReal (Real.exp z.1)).mul
      (hF.comp hm)
  have hG2 : Measurable fun z : ℝ × (κ → ℝ) => F (fun s => β s * (z.1 + ‖h‖ ^ 2) + z.2 s) :=
    hF.comp (by fun_prop)
  rw [hl, hr, hpair hG1, hpair hG2, ← lintegral_const_mul]
  · refine lintegral_congr fun y => ?_
    have h1 := lintegral_exp_mul_gaussian (‖h‖₊ ^ 2)
      (F := fun x => F (fun s => β s * x + y s)) (hF.comp (by fun_prop))
    simpa using h1
  · exact (hF.comp (by fun_prop : Measurable fun z : (κ → ℝ) × ℝ =>
      fun s => β s * (z.2 + ‖h‖ ^ 2) + z.1 s)).lintegral_prod_right'

/-- The characteristic function of finitely many Gaussian values depends only on their inner
products. -/
theorem charFunDual_noise (b : HilbertBasis ι ℝ H) {κ : Type*} (k : κ → H) (I : Finset κ)
    (L : StrongDual ℝ (I → ℝ)) [DecidableEq I] :
    charFunDual ((coordLaw ι).map fun ω (s : I) => noise b (k s) ω) L =
      Complex.exp (-((∑ s : I, ∑ r : I, L (Pi.single s 1) * L (Pi.single r 1) *
        ⟪k s, k r⟫ : ℝ)) / 2) := by
  have hm : Measurable fun ω (s : I) => noise b (k s) ω :=
    measurable_pi_lambda _ fun s => measurable_noise b (k s)
  rw [charFunDual_apply, integral_map hm.aemeasurable (by fun_prop)]
  have h1 := integral_exp_noise b (∑ s : I, L (Pi.single s 1) • k s)
  have h2 : ‖∑ s : I, L (Pi.single s 1) • k s‖ ^ 2 =
      ∑ s : I, ∑ r : I, L (Pi.single s 1) * L (Pi.single r 1) * ⟪k s, k r⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  rw [h2] at h1
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [noise_sum b Finset.univ (fun s : I => L (Pi.single s 1)) fun s => k s]
    with ω hω
  rw [hω]
  congr 3
  conv_lhs => rw [← Finset.univ_sum_single fun s : I => noise b (k s) ω, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : (Pi.single s (noise b (k s) ω) : I → ℝ) = noise b (k s) ω • Pi.single s 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]

/-- Two families of Gaussian values with the same inner products have the same law. -/
theorem map_noise_family_eq {ι' : Type*} {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] (b : HilbertBasis ι ℝ H) (b' : HilbertBasis ι' ℝ H') {κ : Type*}
    (k : κ → H) (k' : κ → H') (hk : ∀ s r, ⟪k s, k r⟫ = ⟪k' s, k' r⟫) :
    (coordLaw ι).map (fun ω s => noise b (k s) ω) =
      (coordLaw ι').map (fun ω s => noise b' (k' s) ω) := by
  classical
  have hm : Measurable fun ω s => noise b (k s) ω :=
    measurable_pi_lambda _ fun s => measurable_noise b (k s)
  have hm' : Measurable fun ω s => noise b' (k' s) ω :=
    measurable_pi_lambda _ fun s => measurable_noise b' (k' s)
  have : IsProbabilityMeasure ((coordLaw ι).map fun ω s => noise b (k s) ω) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have : IsProbabilityMeasure ((coordLaw ι').map fun ω s => noise b' (k' s) ω) :=
    Measure.isProbabilityMeasure_map hm'.aemeasurable
  refine IsProjectiveLimit.unique
    (P := fun I => ((coordLaw ι').map fun ω s => noise b' (k' s) ω).map I.restrict)
    (fun I => ?_) fun I => rfl
  beta_reduce
  rw [Measure.map_map (Finset.measurable_restrict I) hm,
    Measure.map_map (Finset.measurable_restrict I) hm']
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have h1 := charFunDual_noise b k I L
  have h2 := charFunDual_noise b' k' I L
  simp only [hk] at h1
  exact h1.trans h2.symm

/-- Integrals of a measurable function of a countable family depend only on its inner products. -/
theorem lintegral_noise_family_eq {ι' : Type*} {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] (b : HilbertBasis ι ℝ H) (b' : HilbertBasis ι' ℝ H') {κ : Type*}
    (k : κ → H) (k' : κ → H') (hk : ∀ s r, ⟪k s, k r⟫ = ⟪k' s, k' r⟫) {F : (κ → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, F (fun s => noise b (k s) ω) ∂coordLaw ι =
      ∫⁻ ω, F (fun s => noise b' (k' s) ω) ∂coordLaw ι' := by
  have h := map_noise_family_eq b b' k k' hk
  have hm : Measurable fun ω s => noise b (k s) ω :=
    measurable_pi_lambda _ fun s => measurable_noise b (k s)
  have hm' : Measurable fun ω s => noise b' (k' s) ω :=
    measurable_pi_lambda _ fun s => measurable_noise b' (k' s)
  rw [← lintegral_map hF hm, h, lintegral_map hF hm']

/-- Mutually orthogonal families of Gaussian values are independent. -/
theorem iIndepFun_noise (b : HilbertBasis ι ℝ H) {α : Type*} {S : α → Type*}
    (k : ∀ i, S i → H) (hk : ∀ i j, i ≠ j → ∀ s r, ⟪k i s, k j r⟫ = 0) :
    iIndepFun (fun i ω s => noise b (k i s) ω) (coordLaw ι) := by
  have hg : IsGaussianProcess (fun (p : (i : α) × S i) ω => noise b (k p.1 p.2) ω)
      (coordLaw ι) := (isGaussianProcess_noise b).comp_right fun p : (i : α) × S i => k p.1 p.2
  exact hg.iIndepFun_of_covariance_eq_zero (X := fun i s ω => noise b (k i s) ω)
    (fun i s => (measurable_noise b (k i s)).aemeasurable)
    fun i j hij s r => (covariance_noise b _ _).trans (hk i j hij s r)

end HearingTetrahedra.BridgeGerm
