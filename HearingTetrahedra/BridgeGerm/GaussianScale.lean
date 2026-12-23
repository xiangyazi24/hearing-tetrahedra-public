import HearingTetrahedra.BridgeGerm.GaussianShift

/-!
# Changing the variance along finitely many directions

Reducing the variance of a Gaussian family along an orthonormal family of directions by a common factor,
and translating along these directions, multiplies its law by an explicit density.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

/-- The density of the Gaussian law with mean `μ` and variance `1 - l` with respect to the standard
Gaussian law. -/
def tiltDensity (l μ x : ℝ) : ℝ := (√(1 - l))⁻¹ * Real.exp (x ^ 2 / 2 - (x - μ) ^ 2 / (2 * (1 - l)))

/-- The density is nonnegative. -/
theorem tiltDensity_nonneg (l μ x : ℝ) : 0 ≤ tiltDensity l μ x := by
  unfold tiltDensity
  positivity

/-- The density is jointly measurable. -/
@[fun_prop]
theorem measurable_tiltDensity (l μ : ℝ) : Measurable (tiltDensity l μ) := by
  unfold tiltDensity
  fun_prop

/-- The change of variance and mean in one dimension. -/
theorem lintegral_scale_shift {l : ℝ} (hl : l < 1) (μ : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (√(1 - l) * x + μ) ∂gaussianReal 0 1 =
      ∫⁻ x, ENNReal.ofReal (tiltDensity l μ x) * F x ∂gaussianReal 0 1 := by
  have hl0 : 0 < 1 - l := by linarith
  let v : ℝ≥0 := ⟨1 - l, hl0.le⟩
  have hv : v ≠ 0 := by
    intro h
    exact hl0.ne' (congrArg NNReal.toReal h)
  have hmap : (gaussianReal 0 1).map (fun x => √(1 - l) * x + μ) = gaussianReal μ v := by
    have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) √(1 - l)
    have h2 := gaussianReal_map_add_const (μ := 0) (v := v) μ
    rw [zero_add] at h2
    rw [← h2, ← show (gaussianReal 0 1).map (√(1 - l) * ·) = gaussianReal 0 v by
      rw [h1, mul_zero]
      congr 1
      ext
      change √(1 - l) ^ 2 * 1 = 1 - l
      rw [mul_one, Real.sq_sqrt hl0.le], Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [← lintegral_map (f := F) (g := fun x => √(1 - l) * x + μ) hF (by fun_prop), hmap,
    gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hF,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 2
  simp only [gaussianPDFReal, tiltDensity, NNReal.coe_one, mul_one, sub_zero]
  change (√(2 * Real.pi * (1 - l)))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * (1 - l))) = _
  rw [Real.sqrt_mul (by positivity), mul_inv, mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A Gaussian family splits into its component along a unit vector and an independent rest. -/
theorem lintegral_noise_split (b : HilbertBasis ι ℝ H) {κ : Type*} [Countable κ] {e : H}
    (he : ‖e‖ = 1) (k : κ → H) {G : ℝ × (κ → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (noise b e ω, fun s => noise b (k s) ω) ∂coordLaw ι =
      ∫⁻ ω, ∫⁻ x, G (x, fun s => noise b (k s - ⟪e, k s⟫ • e) ω + ⟪e, k s⟫ * x)
        ∂gaussianReal 0 1 ∂coordLaw ι := by
  let p : κ → H := fun s => k s - ⟪e, k s⟫ • e
  have horth (s : κ) : ⟪e, p s⟫ = 0 := by
    simp only [p, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  have hsplit : ∀ᵐ ω ∂coordLaw ι, ∀ s,
      noise b (k s) ω = noise b (p s) ω + ⟪e, k s⟫ * noise b e ω := by
    refine ae_all_iff.mpr fun s => ?_
    have h1 : k s = p s + ⟪e, k s⟫ • e := by simp [p]
    have h2 : (noise b (p s + ⟪e, k s⟫ • e) : (ι → ℝ) → ℝ) =ᵐ[coordLaw ι]
        fun ω => noise b (p s) ω + ⟪e, k s⟫ * noise b e ω := by
      rw [map_add, map_smul]
      filter_upwards [Lp.coeFn_add (noise b (p s)) (⟪e, k s⟫ • noise b e),
        Lp.coeFn_smul ⟪e, k s⟫ (noise b e)] with ω h3 h4
      rw [h3, Pi.add_apply, h4, Pi.smul_apply, smul_eq_mul]
    rwa [← h1] at h2
  have hind : IndepFun (fun ω => noise b e ω) (fun ω s => noise b (p s) ω) (coordLaw ι) := by
    have hg : IsGaussianProcess
        (Sum.elim (fun (_ : Unit) ω => noise b e ω) fun s ω => noise b (p s) ω) (coordLaw ι) := by
      have := (isGaussianProcess_noise b).comp_right (Sum.elim (fun _ : Unit => e) p)
      have he : (fun (h : H) ω => noise b h ω) ∘ Sum.elim (fun _ : Unit => e) p =
          Sum.elim (fun (_ : Unit) ω => noise b e ω) fun s ω => noise b (p s) ω := by
        funext s
        cases s <;> rfl
      rwa [he] at this
    have h1 := hg.indepFun_of_covariance_eq_zero
      (fun _ => (measurable_noise b e).aemeasurable)
      (fun s => (measurable_noise b (p s)).aemeasurable)
      (fun _ s => (covariance_noise b e (p s)).trans (horth s))
    exact h1.comp (φ := fun x : Unit → ℝ => x ()) (measurable_pi_apply ()) measurable_id
  have hY : Measurable fun ω s => noise b (p s) ω :=
    measurable_pi_lambda _ fun s => measurable_noise b (p s)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map (measurable_noise b e).aemeasurable
    hY.aemeasurable).mp hind
  have : IsProbabilityMeasure ((coordLaw ι).map fun ω s => noise b (p s) ω) :=
    Measure.isProbabilityMeasure_map hY.aemeasurable
  let G' : ℝ × (κ → ℝ) → ℝ≥0∞ := fun z => G (z.1, fun s => z.2 s + ⟪e, k s⟫ * z.1)
  have hG' : Measurable G' := hG.comp (by fun_prop)
  have h1 : ∫⁻ ω, G (noise b e ω, fun s => noise b (k s) ω) ∂coordLaw ι =
      ∫⁻ ω, G' (noise b e ω, fun s => noise b (p s) ω) ∂coordLaw ι := by
    refine lintegral_congr_ae ?_
    filter_upwards [hsplit] with ω hω
    simp only [G', hω]
  have h2 : (coordLaw ι).map (fun ω => noise b e ω) = gaussianReal 0 1 := by
    have h3 : ‖e‖₊ = 1 := NNReal.eq he
    refine (map_noise b e).trans ?_
    rw [h3, one_pow]
  rw [h1, ← lintegral_map (f := G') hG' ((measurable_noise b e).prodMk hY), hprod, h2,
    lintegral_prod_symm _ hG'.aemeasurable,
    lintegral_map (f := fun y => ∫⁻ x, G' (x, y) ∂gaussianReal 0 1)
      (hG'.comp measurable_swap).lintegral_prod_right' hY]

/-- The change of variance and mean along one direction. -/
theorem lintegral_scale_noise_one (b : HilbertBasis ι ℝ H) {κ : Type*} [Countable κ] {e : H}
    (he : ‖e‖ = 1) {l : ℝ} (hl : l < 1) (μ : ℝ) (k : κ → H) {F : (κ → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, F (fun s => noise b (k s - ((1 - √(1 - l)) * ⟪e, k s⟫) • e) ω + μ * ⟪e, k s⟫)
      ∂coordLaw ι = ∫⁻ ω, ENNReal.ofReal (tiltDensity l μ (noise b e ω)) *
        F (fun s => noise b (k s) ω) ∂coordLaw ι := by
  let k' : κ → H := fun s => k s - ((1 - √(1 - l)) * ⟪e, k s⟫) • e
  have hk' (s : κ) : ⟪e, k' s⟫ = √(1 - l) * ⟪e, k s⟫ := by
    simp only [k', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  have hrest (s : κ) : k' s - ⟪e, k' s⟫ • e = k s - ⟪e, k s⟫ • e := by
    rw [hk']
    simp only [k']
    rw [sub_sub, ← add_smul]
    congr 2
    ring
  have h1 := lintegral_noise_split b he k'
    (G := fun z => F fun s => z.2 s + μ * ⟪e, k s⟫) (hF.comp (by fun_prop))
  have h2 := lintegral_noise_split b he k
    (G := fun z => ENNReal.ofReal (tiltDensity l μ z.1) * F z.2)
    ((by fun_prop : Measurable fun z : ℝ × (κ → ℝ) => ENNReal.ofReal (tiltDensity l μ z.1)).mul
      (hF.comp measurable_snd))
  refine h1.trans (Eq.trans (lintegral_congr fun ω => ?_) h2.symm)
  have h3 := lintegral_scale_shift hl μ
    (F := fun x => F fun s => noise b (k s - ⟪e, k s⟫ • e) ω + ⟪e, k s⟫ * x)
    (hF.comp (by fun_prop))
  refine Eq.trans (lintegral_congr fun x => ?_) h3
  simp only [hrest]
  simp only [hk']
  congr 1
  funext s
  ring

/-- The change of variance and mean along an orthonormal family of directions. -/
theorem lintegral_scale_noise (b : HilbertBasis ι ℝ H) {κ : Type*} [Countable κ] {D : ℕ}
    {e : Fin D → H} (he : Orthonormal ℝ e) {l : ℝ} (hl : l < 1) (μ : Fin D → ℝ) (k : κ → H)
    {F : (κ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (fun s => noise b (k s - ∑ c, ((1 - √(1 - l)) * ⟪e c, k s⟫) • e c) ω +
      ∑ c, μ c * ⟪e c, k s⟫) ∂coordLaw ι =
        ∫⁻ ω, ENNReal.ofReal (∏ c, tiltDensity l (μ c) (noise b (e c) ω)) *
          F (fun s => noise b (k s) ω) ∂coordLaw ι := by
  classical
  have key (S : Finset (Fin D)) : ∀ {κ : Type _} [Countable κ] (k : κ → H)
      {F : (κ → ℝ) → ℝ≥0∞}, Measurable F →
      ∫⁻ ω, F (fun s => noise b (k s - ∑ c ∈ S, ((1 - √(1 - l)) * ⟪e c, k s⟫) • e c) ω +
        ∑ c ∈ S, μ c * ⟪e c, k s⟫) ∂coordLaw ι =
          ∫⁻ ω, ENNReal.ofReal (∏ c ∈ S, tiltDensity l (μ c) (noise b (e c) ω)) *
            F (fun s => noise b (k s) ω) ∂coordLaw ι := by
    induction S using Finset.induction_on with
    | empty =>
      intro κ _ k F _
      simp
    | insert c S hc ih =>
      intro κ _ k F hF
      let k' : κ → H := fun s => k s - ∑ d ∈ S, ((1 - √(1 - l)) * ⟪e d, k s⟫) • e d
      have horth (d : Fin D) (hd : d ∈ S) : ⟪e c, e d⟫ = 0 :=
        he.2 fun h => hc (h ▸ hd)
      have h1 (s : κ) : ⟪e c, k' s⟫ = ⟪e c, k s⟫ := by
        simp only [k']
        rw [inner_sub_right, inner_sum, Finset.sum_eq_zero, sub_zero]
        intro d hd
        rw [real_inner_smul_right, horth d hd, mul_zero]
      have h2 := lintegral_scale_noise_one b (he.1 c) hl (μ c) k'
        (F := fun y => F fun s => y s + ∑ d ∈ S, μ d * ⟪e d, k s⟫) (hF.comp (by fun_prop))
      have h3 := ih (κ := Option κ) (fun o => o.elim (e c) k)
        (F := fun y => ENNReal.ofReal (tiltDensity l (μ c) (y none)) * F fun s => y (some s))
        ((by fun_prop : Measurable fun y : Option κ → ℝ =>
          ENNReal.ofReal (tiltDensity l (μ c) (y none))).mul (hF.comp (by fun_prop)))
      have h4 : e c - ∑ d ∈ S, ((1 - √(1 - l)) * ⟪e d, e c⟫) • e d = e c := by
        rw [Finset.sum_eq_zero, sub_zero]
        intro d hd
        rw [real_inner_comm, horth d hd, mul_zero, zero_smul]
      have h5 : ∑ d ∈ S, μ d * ⟪e d, e c⟫ = 0 := Finset.sum_eq_zero fun d hd => by
        rw [real_inner_comm, horth d hd, mul_zero]
      simp only [Option.elim_none, Option.elim_some, h4, h5, add_zero] at h3
      simp only [h1] at h2
      refine Eq.trans (lintegral_congr fun ω => ?_) (h2.trans (h3.trans
        (lintegral_congr fun ω => ?_)))
      · congr 1
        funext s
        have h6 : k s - ∑ d ∈ insert c S, ((1 - √(1 - l)) * ⟪e d, k s⟫) • e d =
            k' s - ((1 - √(1 - l)) * ⟪e c, k s⟫) • e c := by
          rw [Finset.sum_insert hc]
          simp only [k']
          abel
        rw [h6, Finset.sum_insert hc, add_assoc]
      · rw [Finset.prod_insert hc, ENNReal.ofReal_mul (tiltDensity_nonneg _ _ _), ← mul_assoc,
          mul_comm (ENNReal.ofReal (tiltDensity l (μ c) _))]
  exact key Finset.univ k hF

end HearingTetrahedra.BridgeGerm
