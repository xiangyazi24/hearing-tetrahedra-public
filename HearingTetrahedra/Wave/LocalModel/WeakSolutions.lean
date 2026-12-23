import HearingTetrahedra.Wave.LocalModel.SolutionSpace
import HearingTetrahedra.Wave.LocalModel.WeightedDecay
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Existence and localization of weak solutions

For every open set and every square integrable source the equation `(A + l²) w = u` has a weak
solution in the form domain. If the source has bounded support, the solution decays
exponentially.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Distributions InnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

/-- A closed subspace of a product contains the element that represents a functional of the
first component on it. -/
private theorem exists_representative {D X Y : Type*} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (a : D →ₗ[ℂ] X) (b : D →ₗ[ℂ] Y) (u : X) {l : ℝ} (hl : l ≠ 0) :
    ∃ w G, (w, G) ∈ closure (range fun d => (a d, b d)) ∧
      ∀ d, ⟪b d, G⟫_ℂ + (l : ℂ) ^ 2 * ⟪a d, w⟫_ℂ = ⟪a d, u⟫_ℂ := by
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  let J : D →ₗ[ℂ] WithLp 2 (X × Y) :=
    (WithLp.linearEquiv 2 ℂ (X × Y)).symm.toLinearMap.comp (((l : ℂ) • a).prod b)
  let K : Submodule ℂ (WithLp 2 (X × Y)) := J.range.topologicalClosure
  have hK : IsClosed (K : Set (WithLp 2 (X × Y))) := J.range.isClosed_topologicalClosure
  have : CompleteSpace K := hK.completeSpace_coe
  let s : WithLp 2 (X × Y) := WithLp.toLp 2 ((l : ℂ)⁻¹ • u, 0)
  let v : WithLp 2 (X × Y) := K.starProjection s
  let p : X × Y := WithLp.ofLp v
  refine ⟨(l : ℂ)⁻¹ • p.1, p.2, ?_, fun d => ?_⟩
  · have hc : Continuous fun q : WithLp 2 (X × Y) =>
        ((l : ℂ)⁻¹ • (WithLp.ofLp q).1, (WithLp.ofLp q).2) := by fun_prop
    have h1 : v ∈ closure (J.range : Set (WithLp 2 (X × Y))) := K.starProjection_apply_mem s
    refine map_mem_closure (f := fun q : WithLp 2 (X × Y) =>
      ((l : ℂ)⁻¹ • (WithLp.ofLp q).1, (WithLp.ofLp q).2)) hc h1 ?_
    rintro _ ⟨d, rfl⟩
    refine ⟨d, ?_⟩
    change (a d, b d) = ((l : ℂ)⁻¹ • (l : ℂ) • a d, b d)
    rw [smul_smul, inv_mul_cancel₀ hl', one_smul]
  · have h1 : ⟪J d, s - v⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (K.starProjection_inner_eq_zero s (J d)
        (J.range.le_topologicalClosure ⟨d, rfl⟩))
    rw [inner_sub_right, sub_eq_zero, WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h1
    have h2 : ⟪(l : ℂ) • a d, (l : ℂ)⁻¹ • u⟫_ℂ + ⟪b d, (0 : Y)⟫_ℂ =
        ⟪(l : ℂ) • a d, p.1⟫_ℂ + ⟪b d, p.2⟫_ℂ := h1
    rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_zero_right,
      Complex.conj_ofReal, add_zero, ← mul_assoc, mul_inv_cancel₀ hl', one_mul] at h2
    rw [inner_smul_right, h2]
    field_simp
    ring

/-- The weak equation has a solution for every square integrable source. -/
theorem exists_resolves (U : Opens Point) {l : ℝ} (hl : 1 ≤ l) (u : Ambient ℂ) :
    ∃ w G, Resolves U l u w G := by
  obtain ⟨w, G, h1, h2⟩ := exists_representative (testLp (V := ℂ) U) (gradientLp U) u
    (l := l) (by linarith)
  exact ⟨w, G, h1, h2⟩

/-- Elements of the form domain vanish almost everywhere off the open set. -/
theorem InForm.ae_zero {U : Opens Point} {w : Ambient ℂ} {G : Ambient Jet}
    (h : InForm U w G) : ∀ᵐ x, x ∉ (U : Set Point) → w x = 0 := by
  have h1 : w ∈ closure (range fun f : 𝓓(U, ℂ) => testLp U f) := by
    refine map_mem_closure (f := fun p : Ambient ℂ × Ambient Jet => p.1) continuous_fst h ?_
    rintro _ ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  obtain ⟨s, hs, hsw⟩ := mem_closure_iff_seq_limit.mp h1
  obtain ⟨ns, -, h2⟩ := (tendstoInMeasure_of_tendsto_Lp hsw).exists_seq_tendsto_ae
  have h3 : ∀ᵐ x, ∀ n, x ∉ (U : Set Point) → s n x = 0 := by
    refine ae_all_iff.mpr fun n => ?_
    obtain ⟨f, hf⟩ := hs n
    filter_upwards [coeFn_testLp f] with x hx hxU
    rw [← hf]
    change testLp U f x = 0
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun h => hxU (f.tsupport_subset h)
  filter_upwards [h2, h3] with x h4 h5 hx
  refine tendsto_nhds_unique h4 ?_
  simp only [h5 _ hx]
  exact tendsto_const_nhds

/-- Two exponential weights with opposite exponents cancel. -/
private theorem expWeight_cancel {φ : Point → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hb : ∃ c, ∀ x, |φ x| ≤ c) (hs : ∀ x, ‖fderiv ℝ φ x‖ ≤ 1) (μ : ℝ) (w : Ambient ℂ) :
    (expWeight φ hφ hb hs (-μ)).mul ℂ ((expWeight φ hφ hb hs μ).mul ℂ w) = w := by
  apply Lp.ext
  filter_upwards [(expWeight φ hφ hb hs (-μ)).coeFn_mul ((expWeight φ hφ hb hs μ).mul ℂ w),
    (expWeight φ hφ hb hs μ).coeFn_mul w] with x h1 h2
  rw [h1, h2, smul_smul, ← Complex.ofReal_mul]
  change ((Real.exp (-μ * φ x) * Real.exp (μ * φ x) : ℝ) : ℂ) • w x = w x
  rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]

/-- The solution for a source of bounded support pairs with a function vanishing in a ball
of radius `r` with an exponentially small error. -/
theorem exists_exponential_pairing (U : Opens Point) {l : ℝ} (hl : 1 ≤ l) {u w : Ambient ℂ}
    {G : Ambient Jet} (h : Resolves U l u w G) {R : ℝ}
    (hu : ∀ᵐ x, x ∉ Metric.closedBall (0 : Point) R → u x = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (r : ℝ), 0 ≤ r → ∀ q : Ambient ℂ,
      (∀ᵐ x, x ∈ Metric.closedBall (0 : Point) r → q x = 0) →
      ‖⟪q, w⟫_ℂ‖ ≤ D * Real.exp (-(l / 2 * r)) * ‖q‖ := by
  refine ⟨Real.exp (l / 2) * ((1 - (1 / 2 : ℝ) ^ 2)⁻¹ * (Real.exp (l / 2 * (1 + R)) * ‖u‖)),
    by norm_num; positivity, fun r hr q hq => ?_⟩
  obtain ⟨φ, hφ, hφb, hφs, hφC, hφO⟩ :=
    exists_smooth_distance (singleton_nonempty (0 : Point)) hr one_pos
  have hb : ∃ c, ∀ x, |φ x| ≤ c := ⟨_, hφb⟩
  have hl2 : 0 ≤ l / 2 := by linarith
  let a : Weight := expWeight φ hφ hb hφs (l / 2)
  let b : Weight := expWeight φ hφ hb hφs (-(l / 2))
  have h1 : ⟪q, w⟫_ℂ = ⟪b.mul ℂ q, a.mul ℂ w⟫_ℂ := by
    rw [b.inner_mul_left]
    congr 1
    exact (expWeight_cancel hφ hb hφs (l / 2) w).symm
  have h2 : ‖a.mul ℂ w‖ ≤ (1 - (1 / 2 : ℝ) ^ 2)⁻¹ * ‖a.mul ℂ u‖ :=
    h.weighted_bound a (by norm_num) (by norm_num) hl fun x =>
      (expWeight_slope hφ hb hφs hl2 x).trans_eq (by ring)
  have hφR (x : Point) (hx : x ∈ Metric.closedBall (0 : Point) R) : φ x ≤ 1 + R := by
    have h3 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (C := 1)
      (fun y _ => hφ.differentiable (by simp) y) (fun y _ => hφs y) convex_univ
      (mem_univ (0 : Point)) (mem_univ x)
    rw [sub_zero, one_mul] at h3
    have h4 := (le_abs_self _).trans h3
    have h5 := hφC 0 (mem_singleton _)
    have h6 := mem_closedBall_zero_iff.mp hx
    linarith
  have h3 : ‖a.mul ℂ u‖ ≤ Real.exp (l / 2 * (1 + R)) * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [a.coeFn_mul u, hu] with x h4 h5
    by_cases hx : x ∈ Metric.closedBall (0 : Point) R
    · rw [h4, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      change |Real.exp (l / 2 * φ x)| ≤ _
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (hφR x hx) hl2
    · rw [h4, h5 hx, smul_zero, norm_zero, mul_zero]
  have h4 : ‖b.mul ℂ q‖ ≤ Real.exp (l / 2) * Real.exp (-(l / 2 * r)) * ‖q‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [b.coeFn_mul q, hq] with x h5 h6
    by_cases hx : x ∈ Metric.closedBall (0 : Point) r
    · rw [h5, h6 hx, smul_zero, norm_zero, mul_zero]
    · rw [h5, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      change |Real.exp (-(l / 2) * φ x)| ≤ _
      have h7 : r - 1 ≤ φ x := hφO x (by rwa [Metric.cthickening_singleton _ hr])
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left h7 hl2
      linarith
  rw [h1]
  calc
    _ ≤ ‖b.mul ℂ q‖ * ‖a.mul ℂ w‖ := norm_inner_le_norm _ _
    _ ≤ (Real.exp (l / 2) * Real.exp (-(l / 2 * r)) * ‖q‖) *
        ((1 - (1 / 2 : ℝ) ^ 2)⁻¹ * (Real.exp (l / 2 * (1 + R)) * ‖u‖)) := by
      apply mul_le_mul h4 (h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num)))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

end HearingTetrahedra.Wave.LocalModel
