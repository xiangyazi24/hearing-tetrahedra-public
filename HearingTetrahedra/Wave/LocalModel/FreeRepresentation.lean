import HearingTetrahedra.Wave.PeriodicTrace.ImageChain
import HearingTetrahedra.Wave.LocalModel.ClassicalEquation
import HearingTetrahedra.Wave.LocalModel.ModeTransform
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Plane waves represent the free Dirichlet form

Plancherel's theorem and the formula for the Fourier transform of the Laplacian show that the
normalized plane waves represent the Dirichlet form of the whole space.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Distributions InnerProductSpace ComplexConjugate FourierTransform
  SchwartzMap LineDeriv Laplacian
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

/-- The plane wave family in standard coordinates. -/
abbrev freeGap : GapModes := WaveModel.free.modes (AffineIsometryEquiv.refl ℝ Point)

/-- The normalization of the plane waves. -/
def waveConstant : ℝ := ((Real.sqrt (2 * Real.pi)) ^ 3)⁻¹

private theorem waveConstant_sq : waveConstant ^ 2 * (2 * Real.pi) ^ 3 = 1 := by
  have h1 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have h2 : (Real.sqrt (2 * Real.pi) ^ 3) ^ 2 = (2 * Real.pi) ^ 3 := by
    calc
      _ = (Real.sqrt (2 * Real.pi) ^ 2) ^ 3 := by ring
      _ = _ := by rw [h1]
  rw [waveConstant, inv_pow, h2, inv_mul_cancel₀ (by positivity)]

/-- The coefficient of a function in a plane wave is a dilated Fourier transform. -/
theorem coefficient_free (u : Point → ℂ) (a : ModeIndex) :
    freeGap.coefficient u a = (waveConstant : ℂ) * 𝓕 u ((2 * Real.pi)⁻¹ • a.1) := by
  have h1 (y : Point) : freeGap.mode a y = (waveConstant : ℂ) * planeWave a.1 y := by
    change WaveModel.free.baseMode a y = _
    rw [baseMode_eq_groupMode (M := .free) trivial]
    change (univ : Set Point).indicator (fun x =>
      ((Real.sqrt (Fintype.card Unit) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) *
        ∑ g : Unit, ((((1 : Unit →* ℤˣ) g : ℤˣ) : ℤ) : ℂ) *
          planeWave a.1 ((1 : Unit →* (Point ≃ₗᵢ[ℝ] Point)) g x)) y = _
    rw [indicator_of_mem (mem_univ y)]
    simp [waveConstant]
  rw [GapModes.coefficient, Real.fourier_eq', ← integral_const_mul]
  congr 1
  funext y
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [h1, map_mul, Complex.conj_ofReal, mul_assoc, planeWave, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal, inner_smul_right, real_inner_comm, smul_eq_mul]
  congr 3
  push_cast
  field_simp

private theorem free_memLp (u : Ambient ℂ) :
    MemLp (fun a : ModeIndex => (waveConstant : ℂ) *
      (𝓕 u : Ambient ℂ) ((2 * Real.pi)⁻¹ • a.1)) 2 freeGap.measure := by
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have h1 : MemLp (fun ξ : Point => (𝓕 u : Ambient ℂ) ((2 * Real.pi)⁻¹ • ξ)) 2 volume := by
    have h2 : AEStronglyMeasurable
        (fun ξ : Point => (𝓕 u : Ambient ℂ) ((2 * Real.pi)⁻¹ • ξ)) volume :=
      (Lp.aestronglyMeasurable (𝓕 u : Ambient ℂ)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume hc)
    rw [memLp_two_iff_integrable_sq_norm h2]
    exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (𝓕 u : Ambient ℂ))).comp_smul hc
  exact (h1.const_mul (waveConstant : ℂ)).comp_measurePreserving
    (measurePreserving_fst (μ := (volume : Measure Point)) (ν := Measure.dirac (0 : ℕ)))

private theorem free_inner (u v : Ambient ℂ) :
    ⟪(free_memLp u).toLp _, (free_memLp v).toLp _⟫_ℂ = ⟪u, v⟫_ℂ := by
  have h1 : ⟪(free_memLp u).toLp _, (free_memLp v).toLp _⟫_ℂ =
      ∫ a : ModeIndex, ((waveConstant ^ 2 : ℝ) : ℂ) *
        ⟪(𝓕 u : Ambient ℂ) ((2 * Real.pi)⁻¹ • a.1),
          (𝓕 v : Ambient ℂ) ((2 * Real.pi)⁻¹ • a.1)⟫_ℂ ∂freeGap.measure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(free_memLp u).coeFn_toLp, (free_memLp v).coeFn_toLp] with a h2 h3
    rw [h2, h3, RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have h2 : ∫ a : ModeIndex, ((waveConstant ^ 2 : ℝ) : ℂ) *
        ⟪(𝓕 u : Ambient ℂ) ((2 * Real.pi)⁻¹ • a.1),
          (𝓕 v : Ambient ℂ) ((2 * Real.pi)⁻¹ • a.1)⟫_ℂ ∂freeGap.measure =
      ∫ ξ : Point, ((waveConstant ^ 2 : ℝ) : ℂ) *
        ⟪(𝓕 u : Ambient ℂ) ((2 * Real.pi)⁻¹ • ξ),
          (𝓕 v : Ambient ℂ) ((2 * Real.pi)⁻¹ • ξ)⟫_ℂ := by
    change ∫ a : ModeIndex, _ ∂((volume : Measure Point).prod (Measure.dirac (0 : ℕ))) = _
    rw [integral_fun_fst (fun ξ : Point => ((waveConstant ^ 2 : ℝ) : ℂ) *
      ⟪(𝓕 u : Ambient ℂ) ((2 * Real.pi)⁻¹ • ξ), (𝓕 v : Ambient ℂ) ((2 * Real.pi)⁻¹ • ξ)⟫_ℂ)]
    simp
  have hd : Module.finrank ℝ Point = 3 := finrank_euclideanSpace_fin
  rw [h1, h2, integral_const_mul, Measure.integral_comp_smul volume
    (fun ξ : Point => ⟪(𝓕 u : Ambient ℂ) ξ, (𝓕 v : Ambient ℂ) ξ⟫_ℂ), hd, ← L2.inner_def,
    MeasureTheory.Lp.inner_fourier_eq, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  have h3 : waveConstant ^ 2 * |(((2 * Real.pi)⁻¹) ^ 3)⁻¹| = 1 := by
    rw [inv_pow, inv_inv, abs_of_pos (by positivity), waveConstant_sq]
  rw [h3, Complex.ofReal_one, one_mul]

/-- The normalized Fourier transform, as an isometry into the functions of the mode. -/
def freeTransform : Ambient ℂ →ₗᵢ[ℂ] Spectral freeGap :=
  LinearMap.isometryOfInner
    { toFun := fun u => (free_memLp u).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
        have h1 : ∀ᵐ ξ : Point, (𝓕 (u + v) : Ambient ℂ) ((2 * Real.pi)⁻¹ • ξ) =
            (𝓕 u : Ambient ℂ) ((2 * Real.pi)⁻¹ • ξ) + (𝓕 v : Ambient ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
          have h2 : (𝓕 (u + v) : Ambient ℂ) = 𝓕 u + 𝓕 v :=
            (Lp.fourierTransformₗᵢ Point ℂ).map_add u v
          rw [h2]
          exact (Measure.quasiMeasurePreserving_smul volume hc).ae (Lp.coeFn_add (𝓕 u) (𝓕 v))
        filter_upwards [(measurePreserving_fst (μ := (volume : Measure Point))
          (ν := Measure.dirac (0 : ℕ))).quasiMeasurePreserving.ae h1] with a ha
        rw [Pi.add_apply, ha, mul_add]
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
        have h1 : ∀ᵐ ξ : Point, (𝓕 (c • u) : Ambient ℂ) ((2 * Real.pi)⁻¹ • ξ) =
            c • (𝓕 u : Ambient ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
          have h2 : (𝓕 (c • u) : Ambient ℂ) = c • 𝓕 u :=
            (Lp.fourierTransformₗᵢ Point ℂ).map_smul c u
          rw [h2]
          exact (Measure.quasiMeasurePreserving_smul volume hc).ae (Lp.coeFn_smul c (𝓕 u))
        filter_upwards [(measurePreserving_fst (μ := (volume : Measure Point))
          (ν := Measure.dirac (0 : ℕ))).quasiMeasurePreserving.ae h1] with a ha
        rw [Pi.smul_apply, ha, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    free_inner

/-- The transform of a rapidly decreasing function. -/
theorem coeFn_freeTransform (f : 𝓢(Point, ℂ)) :
    freeTransform (f.toLp 2) =ᵐ[freeGap.measure]
      fun a => (waveConstant : ℂ) * (𝓕 f : 𝓢(Point, ℂ)) ((2 * Real.pi)⁻¹ • a.1) := by
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have h1 : ∀ᵐ ξ : Point, (𝓕 (f.toLp 2) : Ambient ℂ) ((2 * Real.pi)⁻¹ • ξ) =
      (𝓕 f : 𝓢(Point, ℂ)) ((2 * Real.pi)⁻¹ • ξ) := by
    rw [SchwartzMap.toLp_fourier_eq]
    exact (Measure.quasiMeasurePreserving_smul volume hc).ae ((𝓕 f).coeFn_toLp 2 volume)
  filter_upwards [(free_memLp (f.toLp 2)).coeFn_toLp,
    (measurePreserving_fst (μ := (volume : Measure Point))
      (ν := Measure.dirac (0 : ℕ))).quasiMeasurePreserving.ae h1] with a h2 h3
  exact h2.trans (by rw [h3])

/-- The normalized Fourier transform gives the coefficients of plane waves. -/
theorem isTransform_free : IsTransform freeGap freeTransform.toContinuousLinearMap := by
  intro f
  let q : 𝓢(Point, ℂ) := f.hasCompactSupport.toSchwartzMap f.contDiff
  have h1 : testLp ⊤ f = q.toLp 2 := by
    apply Lp.ext
    exact (coeFn_testLp f).trans (q.coeFn_toLp 2 volume).symm
  filter_upwards [coeFn_freeTransform q] with a ha
  change freeTransform (testLp ⊤ f) a = _
  rw [h1, ha, coefficient_free, SchwartzMap.fourier_coe]
  rfl

section SmoothResolvent

variable (l : ℝ)

/-- The Fourier symbol of the free resolvent. -/
def symbol (ξ : Point) : ℝ := (((2 * Real.pi) * ‖ξ‖) ^ 2 + l ^ 2)⁻¹

private theorem symbol_temperate (hl : 1 ≤ l) : (symbol l).HasTemperateGrowth := by
  have hl0 : 0 < l := one_pos.trans_le hl
  let L : Point →L[ℝ] Point := (2 * Real.pi / l) • ContinuousLinearMap.id ℝ Point
  have h1 : (fun ξ => (l ^ 2)⁻¹ * (1 + ‖L ξ‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul
      ((Function.hasTemperateGrowth_one_add_norm_sq_rpow Point (-1)).comp L.hasTemperateGrowth)
  have h2 : symbol l = fun ξ => (l ^ 2)⁻¹ * (1 + ‖L ξ‖ ^ 2) ^ (-1 : ℝ) := by
    funext ξ
    have h3 : ‖L ξ‖ = 2 * Real.pi / l * ‖ξ‖ := by
      change ‖(2 * Real.pi / l) • ξ‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [h3, Real.rpow_neg_one, ← mul_inv, symbol]
    congr 1
    field_simp
    ring
  rw [h2]
  exact h1

/-- The free resolvent on rapidly decreasing functions. -/
def smoothResolvent (f : 𝓢(Point, ℂ)) : 𝓢(Point, ℂ) :=
  𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (symbol l) (𝓕 f))

/-- The Fourier transform of the resolvent. -/
theorem fourier_smoothResolvent (hl : 1 ≤ l) (f : 𝓢(Point, ℂ)) (ξ : Point) :
    (𝓕 (smoothResolvent l f) : 𝓢(Point, ℂ)) ξ = (symbol l ξ : ℂ) * (𝓕 f : 𝓢(Point, ℂ)) ξ := by
  rw [smoothResolvent, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (symbol_temperate l hl), Complex.real_smul]

/-- The resolvent solves the differential equation. -/
theorem laplacian_smoothResolvent (hl : 1 ≤ l) (f : 𝓢(Point, ℂ)) :
    Δ (smoothResolvent l f) = (l : ℂ) ^ 2 • smoothResolvent l f - f := by
  have hinj : Function.Injective (𝓕 : 𝓢(Point, ℂ) → 𝓢(Point, ℂ)) := fun p q h => by
    have h2 := congrArg (fun r : 𝓢(Point, ℂ) => (𝓕⁻ r : 𝓢(Point, ℂ))) h
    simpa only [FourierTransform.fourierInv_fourier_eq] using h2
  have hn : (fun ξ : Point => ‖ξ‖ ^ 2).HasTemperateGrowth := by fun_prop
  apply hinj
  ext ξ
  have h1 : (𝓕 (Δ (smoothResolvent l f)) : 𝓢(Point, ℂ)) ξ =
      -(((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 (smoothResolvent l f) : 𝓢(Point, ℂ)) ξ := by
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
      SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      smul_apply, SchwartzMap.smulLeftCLM_apply_apply hn, Complex.real_smul,
      Complex.real_smul]
    push_cast
    ring
  have h0 : (𝓕 ((l : ℂ) ^ 2 • smoothResolvent l f - f) : 𝓢(Point, ℂ)) =
      (l : ℂ) ^ 2 • 𝓕 (smoothResolvent l f) - 𝓕 f := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ f, FourierTransform.fourier_add,
      FourierTransform.fourier_smul, FourierTransform.fourier_smul, neg_one_smul,
      ← sub_eq_add_neg]
  rw [h1, h0, sub_apply, smul_apply, fourier_smoothResolvent l hl, smul_eq_mul]
  have h2 : ((2 * Real.pi) * ‖ξ‖) ^ 2 + l ^ 2 ≠ 0 := by
    have : 1 ≤ l ^ 2 := one_le_pow₀ hl
    positivity
  have h3 : (symbol l ξ : ℂ) * (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + l ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, symbol, ← mul_pow, inv_mul_cancel₀ h2, Complex.ofReal_one]
  push_cast at h3 ⊢
  linear_combination -(𝓕 f : 𝓢(Point, ℂ)) ξ * h3

/-- The Laplacian as the sum of second derivatives along the frame. -/
theorem sum_second_derivatives (f : 𝓢(Point, ℂ)) (x : Point) :
    ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (frame i)) x (frame i) = (Δ f) x := by
  rw [SchwartzMap.laplacian_eq_sum frame, sum_apply]
  rfl

/-- The gradient of a rapidly decreasing function is square integrable. -/
theorem memLp_gradient (f : 𝓢(Point, ℂ)) :
    MemLp (fun x => samples (fderiv ℝ f x)) 2 volume :=
  (samples.restrictScalars ℝ).comp_memLp'
    ((SchwartzMap.fderivCLM ℝ Point ℂ f).memLp 2 volume)

/-- The resolvent of a rapidly decreasing function is the weak solution in free space. -/
theorem resolves_smoothResolvent (hl : 1 ≤ l) (f : 𝓢(Point, ℂ)) :
    ∃ G, Resolves ⊤ l (f.toLp 2) ((smoothResolvent l f).toLp 2) G := by
  let ψ := smoothResolvent l f
  have hg : MemLp ((f - (l : ℂ) ^ 2 • ψ : 𝓢(Point, ℂ)) : Point → ℂ) 2 volume :=
    SchwartzMap.memLp _ 2 volume
  have hG : MemLp (((⊤ : Opens Point) : Set Point).indicator
      fun x => samples (fderiv ℝ ψ x)) 2 volume := by
    rw [Opens.coe_top, indicator_univ]
    exact memLp_gradient ψ
  have h1 := resolves_classical (U := ⊤) ψ.continuous (fun x hx => (hx (mem_univ x)).elim)
    (ψ.smooth ⊤).contDiffOn (ψ.memLp 2 volume) hG hg (fun x _ => by
      rw [sum_second_derivatives, laplacian_smoothResolvent l hl, ← neg_apply,
        neg_sub]) l
  have h2 : hg.toLp _ + (l : ℂ) ^ 2 • (ψ.memLp 2 volume).toLp ψ = f.toLp 2 := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, sub_apply, smul_apply]
    exact sub_add_cancel _ _
  rw [h2] at h1
  exact ⟨_, h1⟩

/-- If an isometry carries `z` to the image of `T u` under `M`, then `T* M T u = z`. -/
private theorem adjoint_of_intertwining {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] (T : X →ₗᵢ[ℂ] Y) (M : Y →L[ℂ] Y) {u z : X} (h : M (T u) = T z) :
    (T.toContinuousLinearMap.adjoint.comp (M.comp T.toContinuousLinearMap)) u = z := by
  apply ext_inner_left ℂ
  intro v
  change ⟪v, T.toContinuousLinearMap.adjoint (M (T u))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, h]
  exact T.inner_map_map v z

/-- The spectral resolvent of the plane waves is the smooth resolvent. -/
theorem spectralResolvent_free (hl : 1 ≤ l) (f : 𝓢(Point, ℂ)) :
    spectralResolvent freeTransform.toContinuousLinearMap l hl (f.toLp 2) =
      (smoothResolvent l f).toLp 2 := by
  have h1 : resolventMultiplier freeGap l hl (freeTransform (f.toLp 2)) =
      freeTransform ((smoothResolvent l f).toLp 2) := by
    apply resolventMultiplier_eq
    filter_upwards [coeFn_freeTransform f, coeFn_freeTransform (smoothResolvent l f)]
      with a h2 h3
    have h4 : ((2 * Real.pi) * ‖(2 * Real.pi)⁻¹ • a.1‖) ^ 2 = freeGap.frequency a ^ 2 := by
      change _ = ‖a.1‖ ^ 2
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ (by positivity)]
    have h5 : (freeGap.frequency a ^ 2 + l ^ 2 : ℝ) ≠ 0 := by
      have : 1 ≤ l ^ 2 := one_le_pow₀ hl
      positivity
    have h6 : ((freeGap.frequency a ^ 2 + l ^ 2 : ℝ) : ℂ) *
        (((freeGap.frequency a ^ 2 + l ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ h5, Complex.ofReal_one]
    rw [h2, h3, fourier_smoothResolvent l hl, symbol, h4]
    linear_combination -(waveConstant : ℂ) * (𝓕 f : 𝓢(Point, ℂ)) ((2 * Real.pi)⁻¹ • a.1) * h6
  exact adjoint_of_intertwining freeTransform (resolventMultiplier freeGap l hl) h1

end SmoothResolvent

/-- Rapidly decreasing functions are dense among the square integrable functions. -/
theorem dense_schwartz : Dense (range fun f : 𝓢(Point, ℂ) => (f.toLp 2 : Ambient ℂ)) :=
  (SchwartzMap.denseRange_toLpCLM (E := Point) (F := ℂ) (p := 2) (μ := volume)
    (by norm_num)).mono (by
      rintro _ ⟨f, rfl⟩
      exact ⟨f, rfl⟩)

/-- The spectral resolvent of the plane waves is the weak resolvent of free space. -/
theorem resolves_free {l : ℝ} (hl : 1 ≤ l) (u : Ambient ℂ) :
    ∃ G, Resolves ⊤ l u (spectralResolvent freeTransform.toContinuousLinearMap l hl u) G := by
  apply exists_resolves_of_dense (S := range fun f : 𝓢(Point, ℂ) => (f.toLp 2 : Ambient ℂ)) _ hl
  · rintro _ ⟨f, rfl⟩
    obtain ⟨G, hG⟩ := resolves_smoothResolvent l hl f
    exact ⟨G, by rw [spectralResolvent_free]; exact hG⟩
  · rw [eq_top_iff]
    intro z _
    exact closure_mono Submodule.subset_span (dense_schwartz z)

/-- The coefficients of plane waves on functions of bounded support. -/
theorem coeFn_freeTransform_bounded {u : Point → ℂ} (hu : MemLp u 2 volume)
    (hu' : ∃ R, Function.support u ⊆ Metric.closedBall 0 R) :
    freeTransform (hu.toLp u) =ᵐ[freeGap.measure] freeGap.coefficient u :=
  isTransform_free.coeFn (regular_free (AffineIsometryEquiv.refl ℝ Point)).local_sq hu hu'

/-- Plane waves represent the Dirichlet form of the whole space. -/
theorem represents_free : Represents freeGap ⊤ :=
  represents_of_transform freeTransform.toContinuousLinearMap
    (fun _ hu hu' => coeFn_freeTransform_bounded hu hu') fun _ hl u => resolves_free hl u

end HearingTetrahedra.Wave.LocalModel
