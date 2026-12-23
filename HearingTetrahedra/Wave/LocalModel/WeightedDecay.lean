import HearingTetrahedra.Wave.PeriodicTrace.Carriers
import HearingTetrahedra.Wave.LocalModel.FormDomain
import HearingTetrahedra.Wave.LocalModel.SmoothDistance
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential decay of resolvents and comparison of two open sets

Let `(A + l²) w = u` with `u` supported in a compact set `C`. The weight `exp (θ l φ)`, with
`θ < 1` and `φ` a smooth substitute for the distance to `C`, shows that `w` is `O(exp (-l ρ))`
at distance more than `ρ` from `C`. If two open sets agree in a neighborhood of the closed
`r`-neighborhood of `C`, the solutions for the two sets differ by `O(exp (-l ρ))` for every
`ρ < r`.
-/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff InnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

variable {U U' : Opens Point} {w u w' : Ambient ℂ} {G G' : Ambient Jet} {l : ℝ}

/-- A pointwise bound of the slope by another weight bounds the product with the
gradient. -/
theorem Weight.norm_slopeMul_le (a b : Weight) {c : ℝ}
    (h : ∀ x, ‖fderiv ℝ a x‖ ≤ c * |b x|) (w : Ambient ℂ) :
    ‖a.slopeMul w‖ ≤ c * ‖b.mul ℂ w‖ := by
  apply norm_pointwise_le
  intro x v
  rw [a.gradientField_apply, b.multiplier_apply, norm_smul, norm_smul, a.norm_gradient,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ‖v‖ * (c * |b x|) := mul_le_mul_of_nonneg_left (h x) (norm_nonneg v)
    _ = _ := by ring

/-- A pointwise bound of a weight by another weight bounds the products. -/
theorem Weight.norm_mul_le (a b : Weight) {c : ℝ} (h : ∀ x, |a x| ≤ c * |b x|)
    (w : Ambient ℂ) : ‖a.mul ℂ w‖ ≤ c * ‖b.mul ℂ w‖ := by
  apply norm_pointwise_le
  intro x v
  rw [a.multiplier_apply, b.multiplier_apply, norm_smul, norm_smul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg v)

/-- The weighted resolvent estimate for a weight whose logarithmic slope is less than the
spectral parameter. -/
theorem Resolves.weighted_bound (h : Resolves U l u w G) (a : Weight) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) (hl : 1 ≤ l) (ha : ∀ x, ‖fderiv ℝ a x‖ ≤ θ * l * |a x|) :
    ‖a.mul ℂ w‖ ≤ (1 - θ ^ 2)⁻¹ * ‖a.mul ℂ u‖ := by
  have h1 := h.weighted a
  have h2 := a.norm_slopeMul_le a ha w
  have h3 : (⟪a.mul ℂ w, a.mul ℂ u⟫_ℂ).re ≤ ‖a.mul ℂ w‖ * ‖a.mul ℂ u‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hq : 0 < 1 - θ ^ 2 := by nlinarith
  have h4 : ‖a.slopeMul w‖ ^ 2 ≤ (θ * l * ‖a.mul ℂ w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
  rw [inv_mul_eq_div, le_div_iff₀ hq]
  rcases (norm_nonneg (a.mul ℂ w)).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact norm_nonneg _
  · have h5 : (1 - θ ^ 2) * ‖a.mul ℂ w‖ ^ 2 ≤ l ^ 2 * ((1 - θ ^ 2) * ‖a.mul ℂ w‖ ^ 2) :=
      le_mul_of_one_le_left (by positivity) hl2
    have h6 : ‖a.mul ℂ w‖ * (‖a.mul ℂ w‖ * (1 - θ ^ 2)) ≤ ‖a.mul ℂ w‖ * ‖a.mul ℂ u‖ := by
      nlinarith [sq_nonneg ‖a.mul Jet G + a.slopeMul w‖]
    exact le_of_mul_le_mul_left h6 h0

/-- The exponential of a bounded function of slope at most one. -/
def expWeight (φ : Point → ℝ) (hφ : ContDiff ℝ ∞ φ) (hb : ∃ c, ∀ x, |φ x| ≤ c)
    (hs : ∀ x, ‖fderiv ℝ φ x‖ ≤ 1) (μ : ℝ) : Weight where
  toFun := fun x => Real.exp (μ * φ x)
  smooth := (contDiff_const.mul hφ).exp
  bounded := by
    obtain ⟨c, hc⟩ := hb
    refine ⟨Real.exp (|μ| * c), fun x => ?_⟩
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact (le_abs_self _).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hc x) (abs_nonneg μ)))
  slope := by
    obtain ⟨c, hc⟩ := hb
    refine ⟨Real.exp (|μ| * c) * |μ|, fun x => ?_⟩
    have hd := (((hφ.differentiable (by simp) x).hasFDerivAt.const_mul μ).exp).fderiv
    rw [hd, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul _ (mul_le_of_le_one_right (abs_nonneg _) (hs x)) (by positivity)
      (Real.exp_pos _).le
    rw [Real.exp_le_exp]
    exact (le_abs_self _).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hc x) (abs_nonneg μ)))

/-- The logarithmic slope of the exponential weight. -/
theorem expWeight_slope {φ : Point → ℝ} (hφ : ContDiff ℝ ∞ φ) (hb : ∃ c, ∀ x, |φ x| ≤ c)
    (hs : ∀ x, ‖fderiv ℝ φ x‖ ≤ 1) {μ : ℝ} (hμ : 0 ≤ μ) (x : Point) :
    ‖fderiv ℝ (expWeight φ hφ hb hs μ) x‖ ≤ μ * |expWeight φ hφ hb hs μ x| := by
  have hd := (((hφ.differentiable (by simp) x).hasFDerivAt.const_mul μ).exp).fderiv
  change ‖fderiv ℝ (fun y => Real.exp (μ * φ y)) x‖ ≤ μ * |Real.exp (μ * φ x)|
  rw [hd, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hμ, mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hμ (hs x)) (abs_nonneg _)

/-- A smooth compactly supported function is a weight. -/
def cutoffWeight (η : Point → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) : Weight where
  toFun := η
  smooth := hη
  bounded := hc.exists_bound_of_continuous hη.continuous
  slope := (hc.fderiv ℝ).exists_bound_of_continuous (hη.continuous_fderiv (by simp))

/-- The complement of a weight. -/
def Weight.compl (a : Weight) : Weight where
  toFun := fun x => 1 - a x
  smooth := contDiff_const.sub a.smooth
  bounded := by
    obtain ⟨c, hc⟩ := a.bounded
    refine ⟨1 + c, fun x => (abs_sub _ _).trans ?_⟩
    rw [abs_one]
    exact add_le_add le_rfl (hc x)
  slope := by
    obtain ⟨c, hc⟩ := a.slope
    refine ⟨c, fun x => ?_⟩
    rw [fderiv_const_sub, norm_neg]
    exact hc x

/-- A function is the sum of its products with a weight and its complement. -/
theorem Weight.mul_add_compl (a : Weight) (w : Ambient ℂ) :
    a.mul ℂ w + a.compl.mul ℂ w = w := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (a.mul ℂ w) (a.compl.mul ℂ w), a.coeFn_mul w,
    a.compl.coeFn_mul w] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, ← add_smul]
  change ((a x : ℂ) + ((1 - a x : ℝ) : ℂ)) • w x = w x
  push_cast
  rw [add_sub_cancel, one_smul]

/-- Comparison of the resolvents of two open sets which agree near a neighborhood of the
support of the source. -/
theorem exists_resolvent_comparison {O C : Set Point} (hO : IsOpen O)
    (hU : (U : Set Point) ∩ O = (U' : Set Point) ∩ O) (hC : IsCompact C) (hne : C.Nonempty)
    {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < r) (hCO : Metric.cthickening r C ⊆ O) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ l : ℝ, 1 ≤ l → ∀ (u w w' : Ambient ℂ) (G G' : Ambient Jet),
      (∀ᵐ x, x ∉ C → u x = 0) → Resolves U l u w G → Resolves U' l u w' G' →
      ‖w - w'‖ ≤ D * Real.exp (-l * ρ) * ‖u‖ := by
  let g : ℝ := r - ρ
  have hg : 0 < g := sub_pos.mpr hr
  let ε : ℝ := g / 4
  have hε : 0 < ε := by positivity
  let θ : ℝ := ρ / (ρ + g / 2)
  have hθ : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hθρ : θ * (r - 2 * ε) = ρ := by
    have h1 : r - 2 * ε = ρ + g / 2 := by
      change r - 2 * ((r - ρ) / 4) = ρ + (r - ρ) / 2
      ring
    rw [h1]
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨φ, hφ, hφb, hφs, hφC, hφO⟩ := exists_smooth_distance hne (hρ.trans hr.le) hε
  have hdis : Disjoint (Metric.cthickening r C) Oᶜ :=
    disjoint_left.mpr fun x hx hx' => hx' (hCO hx)
  obtain ⟨η, hη, hηc, hη1, hη0⟩ :=
    PeriodicTrace.exists_smooth_selector hC.cthickening hO.isClosed_compl hdis
  let b : Weight := cutoffWeight η hη hηc
  have hbO : tsupport b ⊆ O := by
    intro x hx
    by_contra hxO
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hη0 x hxO)) hx
  have hs : tsupport b ∩ (U : Set Point) ⊆ U' := fun x hx =>
    (hU.subset ⟨hx.2, hbO hx.1⟩).1
  have hs' : tsupport b ∩ (U' : Set Point) ⊆ U := fun x hx =>
    (hU.symm.subset ⟨hx.2, hbO hx.1⟩).1
  obtain ⟨c0, hc0⟩ := b.compl.bounded
  obtain ⟨c1, hc1⟩ := b.slope
  have hc0' : 0 ≤ c0 := (abs_nonneg _).trans (hc0 0)
  have hc1' : 0 ≤ c1 := (norm_nonneg _).trans (hc1 0)
  let K : ℝ := (1 - θ ^ 2)⁻¹
  have hK : 0 ≤ K := inv_nonneg.mpr (by nlinarith)
  refine ⟨(c1 + c0) * (2 * K), by positivity, fun l hl u w w' G G' hu hw hw' => ?_⟩
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  let a : Weight := expWeight φ hφ ⟨r + ε, hφb⟩ hφs (θ * l)
  have ha (x : Point) : |a x| = Real.exp (θ * l * φ x) := abs_of_pos (Real.exp_pos _)
  have has := expWeight_slope hφ ⟨r + ε, hφb⟩ hφs (mul_nonneg hθ hl0)
  have hau : ‖a.mul ℂ u‖ ≤ Real.exp (θ * l * ε) * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [a.coeFn_mul u, hu] with x h1 h2
    rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, ha]
    by_cases hx : x ∈ C
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (hφC x hx) (by positivity)
    · rw [h2 hx, norm_zero, mul_zero, mul_zero]
  have hdiff : ‖a.mul ℂ (w - w')‖ ≤ 2 * K * (Real.exp (θ * l * ε) * ‖u‖) := by
    rw [map_sub]
    calc
      _ ≤ ‖a.mul ℂ w‖ + ‖a.mul ℂ w'‖ := norm_sub_le _ _
      _ ≤ K * ‖a.mul ℂ u‖ + K * ‖a.mul ℂ u‖ :=
        add_le_add (hw.weighted_bound a hθ hθ1 hl has) (hw'.weighted_bound a hθ hθ1 hl has)
      _ = 2 * K * ‖a.mul ℂ u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hau (by positivity)
  let q : ℝ := Real.exp (-(θ * l * (r - ε)))
  have hq (x : Point) (hx : x ∉ Metric.cthickening r C) : 1 ≤ q * |a x| := by
    rw [ha, ← Real.exp_add]
    apply Real.one_le_exp
    have := mul_le_mul_of_nonneg_left (hφO x hx) (mul_nonneg hθ hl0)
    linarith
  have hslope : ‖b.slopeMul (w - w')‖ ≤ c1 * q * ‖a.mul ℂ (w - w')‖ := by
    apply b.norm_slopeMul_le a
    intro x
    by_cases hx : x ∈ Metric.cthickening r C
    · have h1 : fderiv ℝ b x = 0 := by
        change fderiv ℝ η x = 0
        rw [Filter.EventuallyEq.fderiv_eq (hη1 x hx)]
        exact fderiv_const_apply (1 : ℝ)
      rw [h1, norm_zero]
      positivity
    · rw [mul_assoc]
      exact (hc1 x).trans (le_mul_of_one_le_right hc1' (hq x hx))
  have hcompl : ‖b.compl.mul ℂ (w - w')‖ ≤ c0 * q * ‖a.mul ℂ (w - w')‖ := by
    apply b.compl.norm_mul_le a
    intro x
    by_cases hx : x ∈ Metric.cthickening r C
    · have h1 : b.compl x = 0 := by
        change 1 - η x = 0
        rw [(hη1 x hx).self_of_nhds, Pi.one_apply, sub_self]
      rw [h1, abs_zero]
      positivity
    · rw [mul_assoc]
      exact (hc0 x).trans (le_mul_of_one_le_right hc0' (hq x hx))
  have hcut : ‖b.mul ℂ (w - w')‖ ≤ ‖b.slopeMul (w - w')‖ := by
    have h1 := hw.weighted_sub hw' b hs hs'
    have h2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg ‖b.mul Jet (G - G') + b.slopeMul (w - w')‖,
      sq_nonneg ‖b.mul ℂ (w - w')‖]
  have hexp : q * Real.exp (θ * l * ε) = Real.exp (-l * ρ) := by
    rw [← Real.exp_add]
    congr 1
    rw [← hθρ]
    ring
  calc
    ‖w - w'‖ = ‖b.mul ℂ (w - w') + b.compl.mul ℂ (w - w')‖ := by rw [b.mul_add_compl]
    _ ≤ ‖b.mul ℂ (w - w')‖ + ‖b.compl.mul ℂ (w - w')‖ := norm_add_le _ _
    _ ≤ c1 * q * ‖a.mul ℂ (w - w')‖ + c0 * q * ‖a.mul ℂ (w - w')‖ :=
      add_le_add (hcut.trans hslope) hcompl
    _ = (c1 + c0) * q * ‖a.mul ℂ (w - w')‖ := by ring
    _ ≤ (c1 + c0) * q * (2 * K * (Real.exp (θ * l * ε) * ‖u‖)) :=
      mul_le_mul_of_nonneg_left hdiff (mul_nonneg (add_nonneg hc1' hc0') (Real.exp_pos _).le)
    _ = (c1 + c0) * (2 * K) * (q * Real.exp (θ * l * ε)) * ‖u‖ := by ring
    _ = _ := by rw [hexp]

end HearingTetrahedra.Wave.LocalModel
