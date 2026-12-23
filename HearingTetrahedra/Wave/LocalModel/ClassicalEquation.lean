import HearingTetrahedra.Wave.LocalModel.ClassicalSolutions

/-!
# Weak equations of classical solutions

A continuous function vanishing off `U`, smooth in `U`, with square integrable gradient and
Laplacian, is the weak solution for its own source.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Distributions InnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

variable {U : Opens Point}

/-- The coordinatewise real part of a complex vector. -/
private def realPart : Jet →L[ℝ] Jet :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun i => ((z i).re : ℂ)
      map_add' := fun z z' => by
        ext i
        simp only [PiLp.add_apply, Complex.add_re, Complex.ofReal_add]
      map_smul' := fun c z => by
        ext i
        simp only [PiLp.smul_apply, RingHom.id_apply, Complex.real_smul, Complex.re_ofReal_mul,
          Complex.ofReal_mul] }

private theorem realPart_samples (d : Point →L[ℝ] ℂ) :
    realPart (samples d) = realSamples (Complex.reCLM.comp d) := rfl

/-- The gradient of the real part. -/
private theorem re_gradient {φ : Point → ℂ} {x : Point} (h : DifferentiableAt ℝ φ x) :
    realSamples (fderiv ℝ (fun y => (φ y).re) x) = realPart (samples (fderiv ℝ φ x)) := by
  have h1 : HasFDerivAt (fun y => (φ y).re) (Complex.reCLM.comp (fderiv ℝ φ x)) x :=
    Complex.reCLM.hasFDerivAt.comp x h.hasFDerivAt
  rw [h1.fderiv, realPart_samples]

private theorem inForm_re {φ : Point → ℂ} (hc : Continuous φ)
    (h0 : ∀ x ∉ (U : Set Point), φ x = 0) (hs : ContDiffOn ℝ ∞ φ U) (h2 : MemLp φ 2 volume)
    (hG : MemLp ((U : Set Point).indicator fun x => samples (fderiv ℝ φ x)) 2 volume) :
    ∃ (h2' : MemLp (fun x => ((φ x).re : ℂ)) 2 volume)
      (hG' : MemLp (fun x => realPart ((U : Set Point).indicator
        (fun x => samples (fderiv ℝ φ x)) x)) 2 volume),
      InForm U (h2'.toLp _) (hG'.toLp _) := by
  have h2' : MemLp (fun x => ((φ x).re : ℂ)) 2 volume :=
    (Complex.ofRealCLM.comp Complex.reCLM).comp_memLp' h2
  have hG' := realPart.comp_memLp' hG
  have he : (fun x => realPart ((U : Set Point).indicator
      (fun x => samples (fderiv ℝ φ x)) x)) = (U : Set Point).indicator
        fun x => realSamples (fderiv ℝ (fun y => (φ y).re) x) := by
    funext x
    by_cases hx : x ∈ (U : Set Point)
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        re_gradient ((hs.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp))]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]
  have hG'' : MemLp ((U : Set Point).indicator
      fun x => realSamples (fderiv ℝ (fun y => (φ y).re) x)) 2 volume := he ▸ hG'
  refine ⟨h2', hG', ?_⟩
  have h3 := inForm_real (Complex.continuous_re.comp hc) (fun x hx => by
    simp only [Function.comp, h0 x hx, Complex.zero_re])
    (Complex.reCLM.contDiff.comp_contDiffOn hs) h2' hG''
  have h4 : hG'.toLp (fun x => realPart ((U : Set Point).indicator
      (fun x => samples (fderiv ℝ φ x)) x)) = hG''.toLp _ :=
    MemLp.toLp_congr hG' hG'' (.of_forall (congrFun he))
  exact h4.symm ▸ h3

/-- A continuous function that vanishes off `U` and is smooth in `U` lies in the form
domain if the function and its gradient are square integrable. -/
theorem inForm_classical {φ : Point → ℂ} (hc : Continuous φ)
    (h0 : ∀ x ∉ (U : Set Point), φ x = 0) (hs : ContDiffOn ℝ ∞ φ U) (h2 : MemLp φ 2 volume)
    (hG : MemLp ((U : Set Point).indicator fun x => samples (fderiv ℝ φ x)) 2 volume) :
    InForm U (h2.toLp φ) (hG.toLp _) := by
  have hψs : ContDiffOn ℝ ∞ (fun x => -Complex.I * φ x) U := contDiffOn_const.mul hs
  have hψG : MemLp ((U : Set Point).indicator
      fun x => samples (fderiv ℝ (fun y => -Complex.I * φ y) x)) 2 volume := by
    refine (hG.const_smul (-Complex.I)).ae_eq (.of_forall fun x => ?_)
    rw [Pi.smul_apply]
    by_cases hx : x ∈ (U : Set Point)
    · have hd : DifferentiableAt ℝ φ x :=
        (hs.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
      rw [indicator_of_mem hx, indicator_of_mem hx, fderiv_const_mul hd, map_smul]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
  obtain ⟨a1, b1, h3⟩ := inForm_re hc h0 hs h2 hG
  obtain ⟨a2, b2, h4⟩ := inForm_re (φ := fun x => -Complex.I * φ x) (continuous_const.mul hc)
    (fun x hx => by rw [h0 x hx, mul_zero]) hψs (h2.const_mul (-Complex.I)) hψG
  have h5 := h3.add (h4.smul Complex.I)
  have hsplit (z : ℂ) : (z.re : ℂ) + Complex.I * ((-Complex.I * z).re : ℂ) = z := by
    have h6 : (-Complex.I * z).re = z.im := by simp
    rw [h6, mul_comm]
    exact Complex.re_add_im z
  have e1 : a1.toLp _ + Complex.I • a2.toLp _ = h2.toLp φ := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun x => hsplit (φ x))
  have e2 : b1.toLp _ + Complex.I • b2.toLp _ = hG.toLp _ := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.smul_apply]
    by_cases hx : x ∈ (U : Set Point)
    · have hd : DifferentiableAt ℝ φ x :=
        (hs.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
      rw [indicator_of_mem hx, indicator_of_mem hx, fderiv_const_mul hd, map_smul]
      ext i
      exact hsplit _
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero, smul_zero, add_zero]
  rwa [e1, e2] at h5

/-- A product of a continuous function vanishing off a compact subset of `U` with a
function continuous on `U` is integrable. -/
private theorem integrable_local {K : Set Point} (hK : IsCompact K) (hKU : K ⊆ U)
    {a b : Point → ℂ} (ha : Continuous a) (haK : ∀ x ∉ K, a x = 0) (hb : ContinuousOn b U) :
    Integrable fun x => conj (a x) * b x := by
  have hs : tsupport (fun x => conj (a x) * b x) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    exact hx (by simp only [haK x h, map_zero, zero_mul])
  apply Continuous.integrable_of_hasCompactSupport
  · apply continuous_of_tsupport
    intro x hx
    exact ((Complex.continuous_conj.comp ha).continuousAt).mul
      (hb.continuousAt (U.isOpen.mem_nhds (hKU (hs hx))))
  · exact hK.of_isClosed_subset (isClosed_tsupport _) hs

private theorem green_coordinate {φ : Point → ℂ} (hs : ContDiffOn ℝ ∞ φ U) (f : 𝓓(U, ℂ))
    (i : Fin 3) :
    Integrable (fun x => conj (fderiv ℝ f x (frame i)) * fderiv ℝ φ x (frame i)) ∧
    Integrable (fun x => conj (f x) *
      fderiv ℝ (fun y => fderiv ℝ φ y (frame i)) x (frame i)) ∧
    ∫ x, conj (fderiv ℝ f x (frame i)) * fderiv ℝ φ x (frame i) =
      -∫ x, conj (f x) * fderiv ℝ (fun y => fderiv ℝ φ y (frame i)) x (frame i) := by
  let ψ : Point → ℂ := fun y => fderiv ℝ φ y (frame i)
  have hψ : ContDiffOn ℝ ∞ ψ U :=
    (hs.fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const
  have hψ' : ContinuousOn (fun x => fderiv ℝ ψ x (frame i)) U :=
    ((hψ.fderiv_of_isOpen (m := 0) U.isOpen (by simp)).clm_apply contDiffOn_const).continuousOn
  have hf' : Continuous fun x => fderiv ℝ f x (frame i) :=
    (f.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hf0 (x : Point) (hx : x ∉ tsupport f) : f x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hf0' (x : Point) (hx : x ∉ tsupport f) : fderiv ℝ f x (frame i) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)]
    rfl
  have i1 := integrable_local f.hasCompactSupport f.tsupport_subset hf' hf0' hψ.continuousOn
  have i2 := integrable_local f.hasCompactSupport f.tsupport_subset f.continuous hf0 hψ'
  have i3 := integrable_local f.hasCompactSupport f.tsupport_subset f.continuous hf0
    hψ.continuousOn
  refine ⟨i1, i2, ?_⟩
  let P : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  have h1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (B := P)
    (μ := volume) (v := frame i) (f := (f : Point → ℂ)) (g := ψ)
    (f' := fun x => fderiv ℝ f x (frame i)) (g' := fun x => fderiv ℝ ψ x (frame i)) i1 i2 i3
    (fun x _ => ((f.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _))
    (fun x hx => (((hψ.contDiffAt (U.isOpen.mem_nhds (f.tsupport_subset hx))).differentiableAt
      (by simp)).hasFDerivAt.hasLineDerivAt _))
  rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
  exact h1

/-- A classical function vanishing off `U` is the weak solution of the equation whose source
is computed from its Laplacian. -/
theorem resolves_classical {φ g : Point → ℂ} (hc : Continuous φ)
    (h0 : ∀ x ∉ (U : Set Point), φ x = 0) (hs : ContDiffOn ℝ ∞ φ U) (h2 : MemLp φ 2 volume)
    (hG : MemLp ((U : Set Point).indicator fun x => samples (fderiv ℝ φ x)) 2 volume)
    (hg : MemLp g 2 volume)
    (hL : ∀ x ∈ (U : Set Point),
      ∑ i, fderiv ℝ (fun y => fderiv ℝ φ y (frame i)) x (frame i) = -g x) (l : ℝ) :
    Resolves U l (hg.toLp g + (l : ℂ) ^ 2 • h2.toLp φ) (h2.toLp φ) (hG.toLp _) := by
  refine ⟨inForm_classical hc h0 hs h2 hG, fun f => ?_⟩
  rw [inner_add_right, inner_smul_right]
  congr 1
  have hoff (x : Point) (hx : x ∉ (U : Set Point)) : x ∉ tsupport f :=
    fun h => hx (f.tsupport_subset h)
  have e1 : ⟪gradientLp U f, hG.toLp _⟫_ℂ =
      ∫ x, ∑ i, conj (fderiv ℝ f x (frame i)) * fderiv ℝ φ x (frame i) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coeFn_gradientLp f, hG.coeFn_toLp] with x h3 h4
    rw [h3, h4]
    by_cases hx : x ∈ (U : Set Point)
    · rw [indicator_of_mem hx, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => RCLike.inner_apply' _ _
    · have h5 : fderiv ℝ f x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hoff x hx (tsupport_fderiv_subset ℝ h)
      simp [h5, indicator_of_notMem hx]
  have e2 : ⟪testLp U f, hg.toLp g⟫_ℂ = ∫ x, conj (f x) * g x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coeFn_testLp f, hg.coeFn_toLp] with x h3 h4
    rw [h3, h4, RCLike.inner_apply']
  rw [e1, e2, integral_finsetSum _ fun i _ => (green_coordinate hs f i).1]
  simp only [fun i => (green_coordinate hs f i).2.2]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => (green_coordinate hs f i).2.1,
    ← integral_neg]
  congr 1
  funext x
  rw [← Finset.mul_sum]
  by_cases hx : x ∈ (U : Set Point)
  · rw [hL x hx, mul_neg, neg_neg]
  · rw [image_eq_zero_of_notMem_tsupport (hoff x hx), map_zero, zero_mul, zero_mul, neg_zero]

end HearingTetrahedra.Wave.LocalModel
