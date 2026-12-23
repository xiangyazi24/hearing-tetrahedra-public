import HearingTetrahedra.Wave.LocalModel.ClassicalEquation
import HearingTetrahedra.Wave.LocalModel.ModeTransform
import HearingTetrahedra.Wave.LocalModel.WeakSolutions
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Families of generalized eigenfunctions represent the Dirichlet form

A generalized eigenfunction of an open set `U` is a continuous function which vanishes off `U`,
solves `-Δ e = ω² e` in `U` and has polynomial growth together with its gradient. The weak
solution `w` of `(A + l²) w = u` decays exponentially, so the weak equation may be tested with
`e`; this gives `(ω² + l²) ⟨e, w⟩ = ⟨e, u⟩`. A family of generalized eigenfunctions with the
Parseval identity therefore represents the Dirichlet form of `U`.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Distributions InnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

/-- A generalized eigenfunction of the Dirichlet operator of `U` with frequency `ω`. -/
structure IsEigenfunction (U : Opens Point) (τ : ℝ) (e : Point → ℂ) : Prop where
  /-- Continuity up to the boundary. -/
  continuous : Continuous e
  /-- The Dirichlet condition. -/
  zero_off : ∀ x ∉ (U : Set Point), e x = 0
  /-- Smoothness in `U`. -/
  smooth : ContDiffOn ℝ ∞ e U
  /-- The eigenvalue equation in `U`. -/
  equation : ∀ x ∈ (U : Set Point),
    ∑ i, fderiv ℝ (fun y => fderiv ℝ e y (frame i)) x (frame i) = -((τ : ℂ) ^ 2 * e x)
  /-- Polynomial growth of the function and its gradient. -/
  growth : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ (∀ x, ‖e x‖ ≤ C * (1 + ‖x‖) ^ N) ∧
    ∀ x ∈ (U : Set Point), ‖fderiv ℝ e x‖ ≤ C * (1 + ‖x‖) ^ N

section Cutoffs

/-- Smooth cutoffs at all scales `r ≥ 1` with uniformly bounded derivatives. -/
private theorem exists_cutoffs : ∃ c : ℝ, 0 ≤ c ∧ ∀ r : ℝ, 1 ≤ r → ∃ χ : Point → ℝ,
    ContDiff ℝ ∞ χ ∧ (∀ x, |χ x| ≤ 1) ∧
    (∀ x ∈ Metric.closedBall (0 : Point) r, χ =ᶠ[𝓝 x] fun _ => 1) ∧
    (∀ x ∉ Metric.closedBall (0 : Point) (3 * r), χ =ᶠ[𝓝 x] fun _ => 0) ∧
    (∀ x, ‖fderiv ℝ χ x‖ ≤ c) ∧
    ∀ x i, |fderiv ℝ (fun y => fderiv ℝ χ y (frame i)) x (frame i)| ≤ c := by
  let χ : ContDiffBump (0 : Point) := ⟨2, 3, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hχ1 (i : Fin 3) : ContDiff ℝ ∞ fun y => fderiv ℝ χ y (frame i) :=
    (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hc1 : HasCompactSupport (fderiv ℝ χ) := χ.hasCompactSupport.fderiv ℝ
  obtain ⟨c1, h1⟩ := hc1.exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
  have h2 (i : Fin 3) : ∃ c, ∀ x,
      ‖fderiv ℝ (fun y => fderiv ℝ χ y (frame i)) x (frame i)‖ ≤ c := by
    have h3 : HasCompactSupport fun y => fderiv ℝ χ y (frame i) :=
      hc1.comp_left (g := fun L : Point →L[ℝ] ℝ => L (frame i)) rfl
    exact ((h3.fderiv ℝ).comp_left (g := fun L : Point →L[ℝ] ℝ => L (frame i))
      rfl).exists_bound_of_continuous
      (((hχ1 i).continuous_fderiv (by simp)).clm_apply continuous_const)
  choose c2 h3 using h2
  let c : ℝ := |c1| + ∑ i, |c2 i|
  have hc : 0 ≤ c := by positivity
  refine ⟨c, hc, fun r hr => ⟨fun x => χ (r⁻¹ • x), hχ.comp (contDiff_const_smul _), ?_, ?_, ?_,
    ?_, ?_⟩⟩
  · intro x
    rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  · intro x hx
    have hr0 : 0 < r := one_pos.trans_le hr
    have h4 : r⁻¹ • x ∈ Metric.ball (0 : Point) 2 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
        inv_mul_lt_iff₀ hr0]
      have := mem_closedBall_zero_iff.mp hx
      linarith
    exact (continuous_const_smul r⁻¹).continuousAt.eventually (χ.eventuallyEq_one_of_mem_ball h4)
  · intro x hx
    have hr0 : 0 < r := one_pos.trans_le hr
    have h4 : x ∈ (Metric.closedBall (0 : Point) (3 * r))ᶜ := hx
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h4] with y hy
    apply χ.zero_of_le_dist
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, le_inv_mul_iff₀ hr0]
    have h5 : ¬ ‖y‖ ≤ 3 * r := fun h => hy (mem_closedBall_zero_iff.mpr h)
    change r * 3 ≤ ‖y‖
    linarith [not_le.mp h5]
  · intro x
    have hr0 : 0 < r := one_pos.trans_le hr
    rw [fderiv_comp_smul, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le]
    calc
      _ ≤ 1 * |c1| := mul_le_mul (inv_le_one_of_one_le₀ hr) ((h1 _).trans (le_abs_self _))
        (norm_nonneg _) zero_le_one
      _ ≤ c := by
        rw [one_mul]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
  · intro x i
    have hr0 : 0 < r := one_pos.trans_le hr
    have h4 : (fun y => fderiv ℝ (fun z => χ (r⁻¹ • z)) y (frame i)) =
        fun y => r⁻¹ * (fun z => fderiv ℝ χ z (frame i)) (r⁻¹ • y) := by
      funext y
      rw [fderiv_comp_smul]
      rfl
    have h5 : DifferentiableAt ℝ (fun y => (fun z => fderiv ℝ χ z (frame i)) (r⁻¹ • y)) x :=
      (((hχ1 i).comp (contDiff_const_smul r⁻¹)).differentiable (by simp)) x
    have h8 : fderiv ℝ (fun y => (fun z => fderiv ℝ χ z (frame i)) (r⁻¹ • y)) x =
        r⁻¹ • fderiv ℝ (fun z => fderiv ℝ χ z (frame i)) (r⁻¹ • x) :=
      fderiv_comp_smul (f := fun z => fderiv ℝ χ z (frame i)) r⁻¹
    rw [h4, fderiv_const_mul h5, h8]
    change |r⁻¹ * (r⁻¹ * _)| ≤ c
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hr0)]
    have h6 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    have h7 : 0 ≤ r⁻¹ := (inv_pos.mpr hr0).le
    calc
      _ ≤ 1 * (1 * |c2 i|) := by
        apply mul_le_mul h6 _ (by positivity) zero_le_one
        exact mul_le_mul h6 ((h3 i _).trans (le_abs_self _)) (abs_nonneg _) zero_le_one
      _ ≤ c := by
        rw [one_mul, one_mul]
        exact (Finset.single_le_sum (f := fun i => |c2 i|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg _))

end Cutoffs

section Product

variable {U : Opens Point} {e : Point → ℂ} {χ : Point → ℝ}

private theorem fderiv_product (hχ : ContDiff ℝ ∞ χ) (he : ContDiffOn ℝ ∞ e U) {x : Point}
    (hx : x ∈ (U : Set Point)) (v : Point) :
    fderiv ℝ (fun y => (χ y : ℂ) * e y) x v =
      (χ x : ℂ) * fderiv ℝ e x v + (fderiv ℝ χ x v : ℂ) * e x := by
  have h1 : HasFDerivAt (fun y => (χ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ χ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hχ.differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt e (fderiv ℝ e x) x :=
    ((he.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h3 : fderiv ℝ (fun y => (χ y : ℂ) * e y) x = _ := (h1.mul h2).fderiv
  rw [h3]
  change (χ x : ℂ) • fderiv ℝ e x v + e x • (fderiv ℝ χ x v : ℂ) = _
  rw [smul_eq_mul, smul_eq_mul, mul_comm (e x)]

/-- The commutator of the Laplacian with a cutoff. -/
private def commutator (χ : Point → ℝ) (e : Point → ℂ) (x : Point) : ℂ :=
  ∑ i, (2 * (fderiv ℝ χ x (frame i) : ℂ) * fderiv ℝ e x (frame i) +
    (fderiv ℝ (fun y => fderiv ℝ χ y (frame i)) x (frame i) : ℂ) * e x)

private theorem laplacian_product (hχ : ContDiff ℝ ∞ χ) (he : ContDiffOn ℝ ∞ e U) {x : Point}
    (hx : x ∈ (U : Set Point)) :
    ∑ i, fderiv ℝ (fun y => fderiv ℝ (fun z => (χ z : ℂ) * e z) y (frame i)) x (frame i) =
      (χ x : ℂ) * ∑ i, fderiv ℝ (fun y => fderiv ℝ e y (frame i)) x (frame i) +
        commutator χ e x := by
  rw [commutator, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun y => fderiv ℝ (fun z => (χ z : ℂ) * e z) y (frame i)) =ᶠ[𝓝 x]
      fun y => (χ y : ℂ) * fderiv ℝ e y (frame i) + (fderiv ℝ χ y (frame i) : ℂ) * e y := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact fderiv_product hχ he hy _
  have hχi : ContDiff ℝ ∞ fun y => fderiv ℝ χ y (frame i) :=
    (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hei : ContDiffOn ℝ ∞ (fun y => fderiv ℝ e y (frame i)) U :=
    (he.fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const
  have hof {f : Point → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (fun y => (f y : ℂ)) U :=
    (Complex.ofRealCLM.contDiff.comp hf).contDiffOn
  have hd {f : Point → ℂ} (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [h1.fderiv_eq, fderiv_fun_add (hd ((hof hχ).mul hei)) (hd ((hof hχi).mul he)),
    add_apply, fderiv_product hχ hei hx, fderiv_product hχi he hx]
  ring

end Product

section Decay

/-- The square integrable comparison function. -/
private def bracket (x : Point) : ℝ := (1 + ‖x‖) ^ (-2 : ℝ)

private theorem memLp_bracket : MemLp bracket 2 volume := by
  have h1 : Measurable bracket := by
    unfold bracket
    fun_prop
  rw [memLp_two_iff_integrable_sq h1.aestronglyMeasurable]
  have h2 : (Module.finrank ℝ Point : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  refine (integrable_one_add_norm (μ := (volume : Measure Point)) h2).congr
    (.of_forall fun x => ?_)
  have h3 : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  change _ = ((1 + ‖x‖) ^ (-2 : ℝ)) ^ 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul h3]
  norm_num

/-- A function with polynomial bounds and support in a ball is bounded by the comparison
function. -/
private theorem bound_of_support {V : Type*} [NormedAddCommGroup V] {f : Point → V} {C r : ℝ}
    {N : ℕ} (hC : 0 ≤ C) (hr : 0 ≤ r) (h : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ N)
    (h0 : ∀ x ∉ Metric.closedBall (0 : Point) r, f x = 0) (x : Point) :
    ‖f x‖ ≤ C * (1 + r) ^ (N + 2) * ‖bracket x‖ := by
  have h3 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  have h4 : bracket x = ((1 + ‖x‖) ^ 2)⁻¹ := by
    rw [bracket, Real.rpow_neg h3.le]
    norm_num
  by_cases hx : x ∈ Metric.closedBall (0 : Point) r
  · have h5 := mem_closedBall_zero_iff.mp hx
    rw [h4, Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ C * (1 + ‖x‖) ^ N * (1 + ‖x‖) ^ 2 := mul_le_mul_of_nonneg_right (h x) (by positivity)
      _ = C * (1 + ‖x‖) ^ (N + 2) := by ring
      _ ≤ _ := by gcongr
  · rw [h0 x hx, norm_zero]
    positivity

private theorem memLp_of_support {V : Type*} [NormedAddCommGroup V] {f : Point → V} {C r : ℝ}
    {N : ℕ} (hf : AEStronglyMeasurable f volume) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (h : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ N)
    (h0 : ∀ x ∉ Metric.closedBall (0 : Point) r, f x = 0) : MemLp f 2 volume :=
  memLp_bracket.of_le_mul hf (.of_forall fun x => bound_of_support hC hr h h0 x)

private theorem tendsto_scale (N : ℕ) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n : ℕ => (1 + 3 * ((n : ℝ) + 1)) ^ N * Real.exp (-(l / 2 * ((n : ℝ) + 1))))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => l / 6 * (1 + 3 * ((n : ℝ) + 1))) atTop atTop := by
    apply Tendsto.const_mul_atTop (by positivity)
    apply tendsto_atTop_add_const_left
    apply Tendsto.const_mul_atTop (by norm_num)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp h1).const_mul
    ((l / 6) ^ N)⁻¹ |>.mul_const (Real.exp (l / 6))
  rw [mul_zero, zero_mul] at h2
  refine h2.congr fun n => ?_
  have h3 : (l / 6) ^ N ≠ 0 := by positivity
  have h4 : Real.exp (-(l / 2 * ((n : ℝ) + 1))) =
      Real.exp (-(l / 6 * (1 + 3 * ((n : ℝ) + 1)))) * Real.exp (l / 6) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h4, Function.comp, mul_pow]
  field_simp

end Decay

variable {U : Opens Point}

/-- Testing the weak equation with a generalized eigenfunction along cutoffs. -/
theorem IsEigenfunction.exists_pairing {τ : ℝ} {e : Point → ℂ} (he : IsEigenfunction U τ e)
    {l : ℝ} (hl : 1 ≤ l) {u w : Ambient ℂ} {G : Ambient Jet} (h : Resolves U l u w G) {R : ℝ}
    (hu : ∀ᵐ x, x ∉ Metric.closedBall (0 : Point) R → u x = 0)
    {χ : ℕ → Point → ℝ} {c : ℝ} (hc : 0 ≤ c) (hs : ∀ n, ContDiff ℝ ∞ (χ n))
    (hb : ∀ n x, |χ n x| ≤ 1)
    (h1 : ∀ n : ℕ, ∀ x ∈ Metric.closedBall (0 : Point) ((n : ℝ) + 1), χ n =ᶠ[𝓝 x] fun _ => 1)
    (h0 : ∀ n : ℕ, ∀ x ∉ Metric.closedBall (0 : Point) (3 * ((n : ℝ) + 1)),
      χ n =ᶠ[𝓝 x] fun _ => 0)
    (hd : ∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ c)
    (hdd : ∀ n x i, |fderiv ℝ (fun y => fderiv ℝ (χ n) y (frame i)) x (frame i)| ≤ c) :
    ∃ E : ℕ → Ambient ℂ, (∀ n, E n =ᵐ[volume] fun x => (χ n x : ℂ) * e x) ∧
      Tendsto (fun n => ((τ ^ 2 + l ^ 2 : ℝ) : ℂ) * ⟪E n, w⟫_ℂ - ⟪E n, u⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨C, N, hC, hgrow, hslope⟩ := he.growth
  obtain ⟨D, hD, hdecay⟩ := exists_exponential_pairing U hl h hu
  have hr (n : ℕ) : (0 : ℝ) ≤ 3 * ((n : ℝ) + 1) := by positivity
  have hframe (i : Fin 3) : ‖(frame i : Point)‖ = 1 := frame.orthonormal.1 i
  have hdi (n : ℕ) (x : Point) (i : Fin 3) : |fderiv ℝ (χ n) x (frame i)| ≤ c := by
    have h2 := (fderiv ℝ (χ n) x).le_opNorm (frame i)
    rw [hframe, mul_one] at h2
    exact h2.trans (hd n x)
  let φ (n : ℕ) : Point → ℂ := fun x => (χ n x : ℂ) * e x
  have hφc (n : ℕ) : Continuous (φ n) :=
    (Complex.continuous_ofReal.comp (hs n).continuous).mul he.continuous
  have hφs (n : ℕ) : ContDiffOn ℝ ∞ (φ n) U :=
    (Complex.ofRealCLM.contDiff.comp (hs n)).contDiffOn.mul he.smooth
  have hφ0 (n : ℕ) (x : Point) (hx : x ∉ (U : Set Point)) : φ n x = 0 := by
    simp only [φ, he.zero_off x hx, mul_zero]
  have hχ0 (n : ℕ) (x : Point) (hx : x ∉ Metric.closedBall (0 : Point) (3 * ((n : ℝ) + 1))) :
      χ n x = 0 := (h0 n x hx).self_of_nhds
  have hχd (n : ℕ) (x : Point) (hx : x ∉ Metric.closedBall (0 : Point) (3 * ((n : ℝ) + 1))) :
      fderiv ℝ (χ n) x = 0 := by
    rw [(h0 n x hx).fderiv_eq]
    exact fderiv_const_apply _
  have hφb (n : ℕ) (x : Point) : ‖φ n x‖ ≤ C * (1 + ‖x‖) ^ N := by
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb n x)).trans (hgrow x)
  have h2 (n : ℕ) : MemLp (φ n) 2 volume :=
    memLp_of_support (hφc n).aestronglyMeasurable hC (hr n) (hφb n) fun x hx => by
      simp only [φ, hχ0 n x hx, Complex.ofReal_zero, zero_mul]
  let γ (n : ℕ) : Point → Jet :=
    (U : Set Point).indicator fun x => samples (fderiv ℝ (φ n) x)
  have hφd (n : ℕ) (x : Point) (hx : x ∈ (U : Set Point)) :
      fderiv ℝ (φ n) x = (χ n x : ℂ) • fderiv ℝ e x +
        e x • Complex.ofRealCLM.comp (fderiv ℝ (χ n) x) := by
    ext v
    change fderiv ℝ (fun y => (χ n y : ℂ) * e y) x v =
      (χ n x : ℂ) • fderiv ℝ e x v + e x • (fderiv ℝ (χ n) x v : ℂ)
    rw [fderiv_product (hs n) he.smooth hx, smul_eq_mul, smul_eq_mul, mul_comm (e x)]
  have hγm (n : ℕ) : AEStronglyMeasurable (γ n) volume := by
    apply (aestronglyMeasurable_indicator_iff U.isOpen.measurableSet).mpr
    exact (samples.continuous.comp_continuousOn
      ((hφs n).continuousOn_fderiv_of_isOpen U.isOpen (by simp))).aestronglyMeasurable
      U.isOpen.measurableSet
  have hG (n : ℕ) : MemLp (γ n) 2 volume := by
    refine memLp_of_support (C := ‖samples‖ * (C + C * c)) (N := N) (hγm n) (by positivity)
      (hr n) (fun x => ?_) fun x hx => ?_
    · by_cases hxU : x ∈ (U : Set Point)
      · simp only [γ, indicator_of_mem hxU]
        refine (samples.le_opNorm _).trans ?_
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [hφd n x hxU]
        have h3 : ‖Complex.ofRealCLM.comp (fderiv ℝ (χ n) x)‖ ≤ c := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [Complex.ofRealCLM_norm, one_mul]
          exact hd n x
        calc
          _ ≤ ‖(χ n x : ℂ) • fderiv ℝ e x‖ +
              ‖e x • Complex.ofRealCLM.comp (fderiv ℝ (χ n) x)‖ := norm_add_le _ _
          _ ≤ C * (1 + ‖x‖) ^ N + C * (1 + ‖x‖) ^ N * c := by
            rw [norm_smul, norm_smul, Complex.norm_real]
            apply add_le_add
            · exact (mul_le_of_le_one_left (norm_nonneg _) (hb n x)).trans (hslope x hxU)
            · exact mul_le_mul (hgrow x) h3 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · simp only [γ, indicator_of_notMem hxU, norm_zero]
        positivity
    · by_cases hxU : x ∈ (U : Set Point)
      · simp only [γ, indicator_of_mem hxU]
        rw [hφd n x hxU, hχ0 n x hx, hχd n x hx]
        simp
      · exact indicator_of_notMem hxU _
  let ε (n : ℕ) : Point → ℂ := (U : Set Point).indicator (commutator (χ n) e)
  have hεm (n : ℕ) : AEStronglyMeasurable (ε n) volume := by
    apply (aestronglyMeasurable_indicator_iff U.isOpen.measurableSet).mpr
    refine ContinuousOn.aestronglyMeasurable ?_ U.isOpen.measurableSet
    unfold commutator
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hχi : ContDiff ℝ ∞ fun y => fderiv ℝ (χ n) y (frame i) :=
      ((hs n).fderiv_right (by simp)).clm_apply contDiff_const
    have hχii : Continuous fun x => fderiv ℝ (fun y => fderiv ℝ (χ n) y (frame i)) x (frame i) :=
      (hχi.continuous_fderiv (by simp)).clm_apply continuous_const
    have hei : ContinuousOn (fun y => fderiv ℝ e y (frame i)) U :=
      (he.smooth.continuousOn_fderiv_of_isOpen U.isOpen (by simp)).clm_apply continuousOn_const
    exact ((continuousOn_const.mul
      (Complex.continuous_ofReal.comp hχi.continuous).continuousOn).mul hei).add
      ((Complex.continuous_ofReal.comp hχii).continuousOn.mul he.continuous.continuousOn)
  have hεb (n : ℕ) (x : Point) : ‖ε n x‖ ≤ 9 * c * C * (1 + ‖x‖) ^ N := by
    by_cases hxU : x ∈ (U : Set Point)
    · simp only [ε, indicator_of_mem hxU, commutator]
      refine (norm_sum_le _ _).trans ?_
      have h3 (i : Fin 3) : ‖2 * (fderiv ℝ (χ n) x (frame i) : ℂ) * fderiv ℝ e x (frame i) +
          (fderiv ℝ (fun y => fderiv ℝ (χ n) y (frame i)) x (frame i) : ℂ) * e x‖ ≤
          3 * c * C * (1 + ‖x‖) ^ N := by
        have h4 : ‖fderiv ℝ e x (frame i)‖ ≤ C * (1 + ‖x‖) ^ N := by
          have h5 := (fderiv ℝ e x).le_opNorm (frame i)
          rw [hframe, mul_one] at h5
          exact h5.trans (hslope x hxU)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_ofNat]
        have h6 := mul_le_mul (hdi n x i) h4 (norm_nonneg _) hc
        have h7 := mul_le_mul (hdd n x i) (hgrow x) (norm_nonneg _) hc
        nlinarith
      refine (Finset.sum_le_sum fun i _ => h3 i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    · simp only [ε, indicator_of_notMem hxU, norm_zero]
      positivity
  have hεout (n : ℕ) (x : Point) (hx : x ∉ Metric.closedBall (0 : Point) (3 * ((n : ℝ) + 1))) :
      ε n x = 0 := by
    have h3 (i : Fin 3) : fderiv ℝ (fun y => fderiv ℝ (χ n) y (frame i)) x = 0 := by
      have h4 : (fun y => fderiv ℝ (χ n) y (frame i)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(h0 n x hx).fderiv (𝕜 := ℝ)] with y hy
        rw [hy, fderiv_fun_const]
        rfl
      rw [h4.fderiv_eq]
      exact fderiv_const_apply _
    apply indicator_apply_eq_zero.mpr
    intro _
    simp [commutator, hχd n x hx, h3]
  have hεin (n : ℕ) (x : Point) (hx : x ∈ Metric.closedBall (0 : Point) ((n : ℝ) + 1)) :
      ε n x = 0 := by
    have h3 : fderiv ℝ (χ n) x = 0 := by
      rw [(h1 n x hx).fderiv_eq]
      exact fderiv_const_apply _
    have h5 (i : Fin 3) : fderiv ℝ (fun y => fderiv ℝ (χ n) y (frame i)) x = 0 := by
      have h4 : (fun y => fderiv ℝ (χ n) y (frame i)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(h1 n x hx).fderiv (𝕜 := ℝ)] with y hy
        rw [hy, fderiv_fun_const]
        rfl
      rw [h4.fderiv_eq]
      exact fderiv_const_apply _
    apply indicator_apply_eq_zero.mpr
    intro _
    simp [commutator, h3, h5]
  have hC' : 0 ≤ 9 * c * C := by positivity
  have h3 (n : ℕ) : MemLp (ε n) 2 volume :=
    memLp_of_support (hεm n) hC' (hr n) (hεb n) (hεout n)
  have hg (n : ℕ) : MemLp (fun x => (τ : ℂ) ^ 2 * φ n x - ε n x) 2 volume :=
    ((h2 n).const_mul _).sub (h3 n)
  have hres (n : ℕ) := resolves_classical (hφc n) (hφ0 n) (hφs n) (h2 n) (hG n) (hg n)
    (fun x hx => by
      change ∑ i, fderiv ℝ (fun y => fderiv ℝ (fun z => (χ n z : ℂ) * e z) y (frame i)) x
        (frame i) = _
      rw [laplacian_product (hs n) he.smooth hx, he.equation x hx]
      simp only [ε, indicator_of_mem hx, φ]
      ring) l
  have hkey (n : ℕ) : ((τ ^ 2 + l ^ 2 : ℝ) : ℂ) * ⟪(h2 n).toLp _, w⟫_ℂ -
      ⟪(h2 n).toLp _, u⟫_ℂ = ⟪(h3 n).toLp _, w⟫_ℂ := by
    have e1 := h.pair (hres n).inForm
    have e2 := congrArg conj ((hres n).pair h.inForm)
    rw [map_add, map_mul, map_pow, Complex.conj_ofReal, inner_conj_symm, inner_conj_symm,
      inner_conj_symm] at e2
    have e3 : (hg n).toLp _ + (l : ℂ) ^ 2 • (h2 n).toLp (φ n) =
        ((τ ^ 2 + l ^ 2 : ℝ) : ℂ) • (h2 n).toLp (φ n) - (h3 n).toLp (ε n) := by
      rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]
      refine MemLp.toLp_congr _ _ (.of_forall fun x => ?_)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e3, inner_sub_left, inner_smul_left, Complex.conj_ofReal] at e2
    linear_combination e1 - e2
  refine ⟨fun n => (h2 n).toLp _, fun n => (h2 n).coeFn_toLp, ?_⟩
  simp only [hkey]
  let B : ℝ := ‖memLp_bracket.toLp bracket‖
  have hbound (n : ℕ) : ‖⟪(h3 n).toLp _, w⟫_ℂ‖ ≤ D * (9 * c * C) * B *
      ((1 + 3 * ((n : ℝ) + 1)) ^ (N + 2) * Real.exp (-(l / 2 * ((n : ℝ) + 1)))) := by
    have h4 := hdecay ((n : ℝ) + 1) (by positivity) ((h3 n).toLp _) (by
      filter_upwards [(h3 n).coeFn_toLp] with x hx hx'
      rw [hx, hεin n x hx'])
    have h5 : ‖(h3 n).toLp (ε n)‖ ≤ 9 * c * C * (1 + 3 * ((n : ℝ) + 1)) ^ (N + 2) * B := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(h3 n).coeFn_toLp, memLp_bracket.coeFn_toLp] with x hx hx'
      rw [hx, hx']
      exact bound_of_support hC' (hr n) (hεb n) (hεout n) x
    refine h4.trans ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_)
    ring
  refine squeeze_zero_norm hbound ?_
  have h6 := (tendsto_scale (N + 2) (one_pos.trans_le hl)).const_mul (D * (9 * c * C) * B)
  rwa [mul_zero] at h6

/-- The transform of a weak solution is the transform of the source divided by
`ω² + l²`. -/
theorem transform_resolves {F : GapModes} (hF : ∀ a, IsEigenfunction U (F.frequency a) (F.mode a))
    (T : Ambient ℂ →L[ℂ] Spectral F)
    (hT : ∀ (u : Point → ℂ) (hu : MemLp u 2 volume),
      (∃ R, Function.support u ⊆ Metric.closedBall 0 R) →
      T (hu.toLp u) =ᵐ[F.measure] F.coefficient u)
    {l : ℝ} (hl : 1 ≤ l) {u : Point → ℂ} (hu : MemLp u 2 volume)
    (hu' : ∃ R, Function.support u ⊆ Metric.closedBall 0 R) {w : Ambient ℂ} {G : Ambient Jet}
    (h : Resolves U l (hu.toLp u) w G) :
    T w =ᵐ[F.measure] fun a =>
      (((F.frequency a ^ 2 + l ^ 2)⁻¹ : ℝ) : ℂ) * F.coefficient u a := by
  obtain ⟨R, hR⟩ := hu'
  have hR' : Function.support u ⊆ Metric.closedBall 0 (max R 0) :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨c, hc, hcut⟩ := exists_cutoffs
  choose χ hs hb h1 h0 hd hdd using fun n : ℕ => hcut ((n : ℝ) + 1) (by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith)
  have hsupp (n : ℕ) (x : Point) (hx : x ∉ Metric.closedBall (0 : Point) (3 * ((n : ℝ) + 1))) :
      χ n x = 0 := (h0 n x hx).self_of_nhds
  let q (n : ℕ) : Point → ℂ := fun x => (χ n x : ℂ) * w x
  have hqb (n : ℕ) (x : Point) : ‖q n x‖ ≤ ‖w x‖ := by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n x)
  have hq (n : ℕ) : MemLp (q n) 2 volume :=
    (Lp.memLp w).of_le ((Complex.continuous_ofReal.comp
      (hs n).continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable w))
      (.of_forall (hqb n))
  have hqs (n : ℕ) : ∃ r, Function.support (q n) ⊆ Metric.closedBall 0 r := by
    refine ⟨3 * ((n : ℝ) + 1), fun x hx => ?_⟩
    by_contra hx'
    exact hx (by simp only [q, hsupp n x hx', Complex.ofReal_zero, zero_mul])
  have hlim : Tendsto (fun n => (hq n).toLp (q n)) atTop (𝓝 w) := by
    have h2 := tendsto_toLp_of_dominated hq (Lp.memLp w) ((Lp.memLp w).norm.const_mul 2)
      (fun n => .of_forall fun x => (norm_sub_le _ _).trans (by linarith [hqb n x]))
      (.of_forall fun x => ?_)
    · rwa [Lp.toLp_coeFn] at h2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
      have h3 : x ∈ Metric.closedBall (0 : Point) ((n : ℝ) + 1) := by
        rw [mem_closedBall_zero_iff]
        have := (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hn)
        linarith
      simp only [q, (h1 n x h3).self_of_nhds, Complex.ofReal_one, one_mul]
  have h2 : Tendsto (fun n => T ((hq n).toLp (q n))) atTop (𝓝 (T w)) :=
    (T.continuous.tendsto _).comp hlim
  obtain ⟨ns, hns, h3⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  have h4 : ∀ᵐ a ∂F.measure, ∀ n, T ((hq n).toLp (q n)) a = F.coefficient (q n) a :=
    ae_all_iff.mpr fun n => hT _ (hq n) (hqs n)
  filter_upwards [h3, h4] with a h5 h6
  obtain ⟨E, hE, hElim⟩ := (hF a).exists_pairing hl h (by
    filter_upwards [hu.coeFn_toLp] with x hx hx'
    rw [hx]
    exact Function.notMem_support.mp fun h => hx' (hR' h)) hc hs hb h1 h0 hd hdd
  have e1 (n : ℕ) : F.coefficient (q n) a = ⟪E n, w⟫_ℂ := by
    rw [L2.inner_def, GapModes.coefficient]
    apply integral_congr_ae
    filter_upwards [hE n] with x hx
    rw [hx, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    simp only [q]
    ring
  have e2 : ∀ᶠ n in atTop, ⟪E n, hu.toLp u⟫_ℂ = F.coefficient u a := by
    filter_upwards [eventually_ge_atTop ⌈max R 0⌉₊] with n hn
    rw [L2.inner_def, GapModes.coefficient]
    apply integral_congr_ae
    filter_upwards [hE n, hu.coeFn_toLp] with x hx hx'
    rw [hx, hx', RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    by_cases hx0 : u x = 0
    · rw [hx0, zero_mul, mul_zero]
    · have h7 : x ∈ Metric.closedBall (0 : Point) ((n : ℝ) + 1) := by
        have h8 := mem_closedBall_zero_iff.mp (hR' hx0)
        rw [mem_closedBall_zero_iff]
        have := (Nat.le_ceil (max R 0)).trans (Nat.cast_le.mpr hn)
        linarith
      rw [(h1 n x h7).self_of_nhds, Complex.ofReal_one, one_mul, mul_comm]
  have hpos : ((F.frequency a ^ 2 + l ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : 1 ≤ l ^ 2 := one_le_pow₀ hl
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have h7 : Tendsto (fun n => ⟪E n, w⟫_ℂ) atTop
      (𝓝 ((((F.frequency a ^ 2 + l ^ 2)⁻¹ : ℝ) : ℂ) * F.coefficient u a)) := by
    have h8 := (hElim.add_const (F.coefficient u a)).const_mul
      (((F.frequency a ^ 2 + l ^ 2)⁻¹ : ℝ) : ℂ)
    rw [zero_add] at h8
    refine h8.congr' ?_
    filter_upwards [e2] with n hn
    rw [hn, sub_add_cancel, Complex.ofReal_inv, inv_mul_cancel_left₀ hpos]
  exact tendsto_nhds_unique (h5.congr fun n => (h6 (ns n)).trans (e1 (ns n)))
    (h7.comp hns.tendsto_atTop)

/-- A family of generalized eigenfunctions of `U` whose transform satisfies the Parseval
identity on `U` represents the Dirichlet form of `U`. -/
theorem represents_of_eigenfunctions {F : GapModes}
    (hF : ∀ a, IsEigenfunction U (F.frequency a) (F.mode a))
    (T : Ambient ℂ →L[ℂ] Spectral F)
    (hT : ∀ (u : Point → ℂ) (hu : MemLp u 2 volume),
      (∃ R, Function.support u ⊆ Metric.closedBall 0 R) →
      T (hu.toLp u) =ᵐ[F.measure] F.coefficient u)
    (hP : ∀ v w : Ambient ℂ, (∀ᵐ x, x ∉ (U : Set Point) → w x = 0) → ⟪T v, T w⟫_ℂ = ⟪v, w⟫_ℂ) :
    Represents F U := by
  refine ⟨fun u hu hu' => ?_, fun l hl u v hu hv hu' hv' => ?_⟩
  · have h1 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (T (hu.toLp u)))
    refine h1.congr ?_
    filter_upwards [hT u hu hu'] with a ha
    rw [ha]
  · obtain ⟨w, G, hG⟩ := exists_resolves U hl (hu.toLp u)
    refine ⟨w, G, hG, ?_⟩
    rw [← hP _ _ hG.inForm.ae_zero, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hT v hv hv', transform_resolves hF T hT hl hu hu' hG] with a h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_assoc]

end HearingTetrahedra.Wave.LocalModel
