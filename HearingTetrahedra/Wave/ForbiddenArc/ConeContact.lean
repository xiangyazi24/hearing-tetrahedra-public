import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic

/-! # Straight fragments at a cone contact

We use orthogonal tangential and transverse coordinates, not the sup norm on
a product. A one-sided interval is parametrized by `s ∈ [0,1]`; its signed
physical length is `T`, so the same statement treats incoming legs.
-/

namespace HearingTetrahedra.Wave.ForbiddenArc

open scoped RealInnerProductSpace

private theorem vanishingLinearTerm {c b : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      0 ≤ c * s ^ 2 + b * s ∧ c * s ^ 2 + b * s ≤ c * s ^ 2) :
    b = 0 := by
  have hb : b ≤ 0 := by
    have hi := (h 1 (by norm_num) (by norm_num)).2
    linarith
  by_contra hn
  have hb' : b < 0 := lt_of_le_of_ne hb hn
  let K : ℝ := |c| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let u : ℝ := min 1 (-b / (2 * K))
  have hu : 0 < u := lt_min (by norm_num) (div_pos (neg_pos.mpr hb') (by positivity))
  have hu1 : u ≤ 1 := min_le_left _ _
  have huK : u * (2 * K) ≤ -b :=
    (le_div_iff₀ (by positivity : 0 < 2 * K)).mp (min_le_right _ _)
  have hcK : c ≤ K := by dsimp [K]; linarith [le_abs_self c]
  have hcu := mul_le_mul_of_nonneg_right hcK hu.le
  have hneg : c * u + b < 0 := by nlinarith
  have hprod := mul_neg_of_neg_of_pos hneg hu
  nlinarith [(h u hu.le hu1).1]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A maximal displacement bound with the exact squared radii forces two
points of a real inner product space onto the same parametrized ray. -/
theorem eq_smul_of_radial_displacement (x z : F) {c s : ℝ} (hs : 0 ≤ s)
    (hx : ‖x‖ ^ 2 = c * s ^ 2) (hz : ‖z‖ ^ 2 = c)
    (hxz : ‖x - z‖ ^ 2 ≤ c * (s - 1) ^ 2) : x = s • z := by
  rw [norm_sub_sq_real, hx, hz] at hxz
  have hinner : c * s ≤ inner ℝ x z := by nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hinner hs
  have hn : ‖x - s • z‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hx, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs, mul_pow, hz]
    nlinarith
  have hn' : ‖x - s • z‖ = 0 := by nlinarith [norm_nonneg (x - s • z)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn')

/-- In an orthogonal cone chart, a contact and an affine defect of the full
squared radius determine the transverse leg. Neither the contact's being
an interior time nor the contact's being a two-sided minimum is assumed.
The last equality gives total speed one in physical time whenever T ≠ 0. -/
theorem cone_contact_segment (o v : E) (y : ℝ → F) (t₀ T A B : ℝ)
    (hzero : y 0 = 0)
    (ha : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ‖o + s • v‖ ^ 2 + ‖y s‖ ^ 2 - (t₀ + s * T) ^ 2 = A + B * s)
    (hlip : ∀ s u : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ u → u ≤ 1 →
      (s - u) ^ 2 * ‖v‖ ^ 2 + ‖y s - y u‖ ^ 2 ≤ (s - u) ^ 2 * T ^ 2) :
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖y s‖ ^ 2 = (T ^ 2 - ‖v‖ ^ 2) * s ^ 2) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 → y s = s • y 1) ∧
    ‖v‖ ^ 2 + ‖y 1‖ ^ 2 = T ^ 2 := by
  let c := T ^ 2 - ‖v‖ ^ 2
  let b := B + 2 * t₀ * T - 2 * inner ℝ o v
  have hA := ha 0 (by norm_num) (by norm_num)
  simp [hzero] at hA
  have hquad (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
      ‖y s‖ ^ 2 = c * s ^ 2 + b * s := by
    have hi := ha s hs hs'
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs, mul_pow] at hi
    dsimp [b, c]
    nlinarith
  have hb : b = 0 := by
    apply vanishingLinearTerm (c := c)
    intro s hs hs'
    constructor
    · rw [← hquad s hs hs']; positivity
    · rw [← hquad s hs hs']
      have hi := hlip s 0 hs hs' (by norm_num) (by norm_num)
      simp only [sub_zero, hzero] at hi
      dsimp [c]
      nlinarith
  have hrad (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) : ‖y s‖ ^ 2 = c * s ^ 2 := by
    simpa only [hb, zero_mul, add_zero] using hquad s hs hs'
  have hend : ‖y 1‖ ^ 2 = c := by simpa using hrad 1 (by norm_num) (by norm_num)
  refine ⟨hrad, ?_, ?_⟩
  · intro s hs hs'
    apply eq_smul_of_radial_displacement (c := c) _ _ hs (hrad s hs hs') hend
    have hi := hlip s 1 hs hs' (by norm_num) (by norm_num)
    dsimp [c]
    nlinarith
  · dsimp [c] at hend
    linarith

end HearingTetrahedra.Wave.ForbiddenArc
