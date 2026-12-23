import HearingTetrahedra.FirstActive.Length
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Tactic.FieldSimp

/-!
# Splitting an acute end of a spanning segment

The variation of a collinear triangle replaces one end by two points on its incident walls.  In
an inner-product model the new middle leg has length a multiple of the parameter, while the
axial legs have their usual distance derivatives.  The deficit of the two axial projections
exceeds the middle-leg square by exactly `4rs·cos γ`.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram
open scoped RealInnerProductSpace

/-- The exact excess in the acute-end splitting calculation. -/
theorem acute_split_excess {r s γ φ ψ : ℝ} (hγ : φ + ψ = γ)
    (hsin : r * Real.sin φ = s * Real.sin ψ) :
    (r * Real.cos φ + s * Real.cos ψ) ^ 2 -
      (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos γ) = 4 * r * s * Real.cos γ := by
  have hprod : r ^ 2 * Real.sin φ ^ 2 + s ^ 2 * Real.sin ψ ^ 2 =
      2 * r * s * Real.sin φ * Real.sin ψ := by
    calc
      _ = (r * Real.sin φ) ^ 2 + (s * Real.sin ψ) ^ 2 := by ring
      _ = 2 * (r * Real.sin φ) * (s * Real.sin ψ) := by rw [← hsin]; ring
      _ = _ := by ring
  have hg : Real.cos γ = Real.cos φ * Real.cos ψ - Real.sin φ * Real.sin ψ := by
    rw [← hγ, Real.cos_add]
  rw [hg]
  nlinarith only [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq ψ, hprod]

/-- An acute end makes the first derivative of the split strictly negative. -/
theorem sqrt_sub_cos_projections_neg {r s γ φ ψ : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hγ : φ + ψ = γ) (hacute : 0 < Real.cos γ)
    (hφ : 0 ≤ Real.cos φ) (hψ : 0 ≤ Real.cos ψ)
    (hsin : r * Real.sin φ = s * Real.sin ψ) :
    Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos γ) -
      (r * Real.cos φ + s * Real.cos ψ) < 0 := by
  let D := r ^ 2 + s ^ 2 - 2 * r * s * Real.cos γ
  let Q := r * Real.cos φ + s * Real.cos ψ
  have hex : Q ^ 2 - D = 4 * r * s * Real.cos γ := acute_split_excess hγ hsin
  have hDsquare : 0 ≤ D := by
    have hc1 : Real.cos γ ≤ 1 := Real.cos_le_one γ
    have hc2 : -1 ≤ Real.cos γ := Real.neg_one_le_cos γ
    nlinarith [mul_nonneg (sq_nonneg (r - s)) (by linarith : 0 ≤ 1 + Real.cos γ),
      mul_nonneg (sq_nonneg (r + s)) (by linarith : 0 ≤ 1 - Real.cos γ)]
  have hQ : 0 ≤ Q := add_nonneg (mul_nonneg hr.le hφ) (mul_nonneg hs.le hψ)
  have hsquare : Real.sqrt D ^ 2 < Q ^ 2 := by
    rw [Real.sq_sqrt hDsquare]
    dsimp only [Q, D] at hex
    nlinarith [mul_pos (mul_pos hr hs) hacute]
  exact sub_neg.mpr ((sq_lt_sq₀ (Real.sqrt_nonneg D) hQ).mp hsquare)

/-- The squared norm of two scaled wall vectors has the usual trigonometric expansion. -/
theorem norm_sq_scaled_sub_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : E} {r s γ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hcos : ⟪p, q⟫ = Real.cos γ) :
    ‖r • p - s • q‖ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos γ := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hr, abs_of_nonneg hs, hp, hq, real_inner_smul_left, real_inner_smul_right, hcos]
  ring

/-- For a nonzero axial displacement, moving a point linearly has derivative
the normalized inner product of its wall direction with the axis. -/
theorem hasDerivAt_add_smul_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X Y u : E} (hne : Y ≠ X) :
    HasDerivAt (fun ε : ℝ => dist (Y + ε • u) X)
      (⟪u, Y - X⟫ / ‖Y - X‖) 0 := by
  let d := Y - X
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hpos : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have hlin : HasDerivAt (fun ε : ℝ => d + ε • u) u 0 := by
    rw [← hasDerivWithinAt_univ]
    have h : HasDerivWithinAt (𝕜 := ℝ) (AffineMap.lineMap d (d + u)) ((d + u) - d)
        (Set.univ : Set ℝ) 0 :=
      (AffineMap.hasDerivAt_lineMap (𝕜 := ℝ) (a := d) (b := d + u)
        (x := (0 : ℝ))).hasDerivWithinAt
    refine (h.congr_of_mem (fun ε _ => ?_) (by simp)).congr_deriv ?_
    · simp only [AffineMap.lineMap_apply_module', add_sub_cancel_right, add_comm]
    · abel
  have hn : HasDerivAt (fun ε : ℝ => Real.sqrt (‖d + ε • u‖ ^ 2))
      (2 * ⟪d + (0 : ℝ) • u, u⟫ / (2 * Real.sqrt (‖d + (0 : ℝ) • u‖ ^ 2))) 0 :=
    hlin.norm_sq.sqrt (by simpa only [zero_smul, add_zero] using hpos)
  have he : (fun ε : ℝ => dist (Y + ε • u) X) = fun ε => ‖d + ε • u‖ := by
    funext ε
    simp only [dist_eq_norm, d]
    congr 1
    abel
  rw [he]
  have hn' := hn
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] at hn'
  have hnY : ‖Y - X‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  dsimp only [d] at hn'
  refine hn'.congr_deriv ?_
  rw [real_inner_comm u (Y - X)]
  field_simp [hnY]

/-- The perimeter of the three replacement legs at an acute end. -/
def acuteSplitLength {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Y p q : E) (r s ε : ℝ) : ℝ :=
  dist (Y + ε • (r • p)) X + dist X (Y + ε • (s • q)) +
    dist (Y + ε • (r • p)) (Y + ε • (s • q))

/-- Replacing the two axial legs and their spanning segment has the prescribed
negative right derivative at an acute wall corner. -/
theorem acuteSplitLength_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X Y p q : E} {r s γ φ ψ : ℝ}
    (hne : Y ≠ X) (hr : 0 < r) (hs : 0 < s)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hcos : ⟪p, q⟫ = Real.cos γ)
    (hφ : ⟪p, Y - X⟫ / ‖Y - X‖ = -Real.cos φ)
    (hψ : ⟪q, Y - X⟫ / ‖Y - X‖ = -Real.cos ψ) :
    HasDerivWithinAt (acuteSplitLength X Y p q r s)
      (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos γ) -
        (r * Real.cos φ + s * Real.cos ψ)) (Set.Ici 0) 0 := by
  have hleft : HasDerivAt (fun ε : ℝ => dist (Y + ε • (r • p)) X)
      (-r * Real.cos φ) 0 := by
    simpa only [real_inner_smul_left, mul_div_assoc, hφ, mul_neg, neg_mul] using
      hasDerivAt_add_smul_dist (u := r • p) hne
  have hright : HasDerivAt (fun ε : ℝ => dist X (Y + ε • (s • q)))
      (-s * Real.cos ψ) 0 := by
    simp_rw [dist_comm X]
    simpa only [real_inner_smul_left, mul_div_assoc, hψ, mul_neg, neg_mul] using
      hasDerivAt_add_smul_dist (u := s • q) hne
  have hmiddle : HasDerivWithinAt (fun ε : ℝ =>
      dist (Y + ε • (r • p)) (Y + ε • (s • q)))
      (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos γ)) (Set.Ici 0) 0 := by
    have hmul : HasDerivWithinAt (fun ε : ℝ => ε *
        Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos γ))
        (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos γ)) (Set.Ici 0) 0 := by
      simpa using (hasDerivAt_mul_const (x := (0 : ℝ))
        (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos γ))).hasDerivWithinAt
    refine hmul.congr_of_mem (fun ε hε => ?_) (by simp)
    rw [dist_eq_norm]
    have heq : Y + ε • (r • p) - (Y + ε • (s • q)) = ε • (r • p - s • q) := by
      rw [smul_sub]
      abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    have hnorm : ‖r • p - s • q‖ =
        Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos γ) := by
      calc
        _ = Real.sqrt (‖r • p - s • q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ = _ := congrArg Real.sqrt (norm_sq_scaled_sub_norm hr.le hs.le hp hq hcos)
    rw [hnorm]
  change HasDerivWithinAt (fun ε : ℝ =>
    dist (Y + ε • (r • p)) X + dist X (Y + ε • (s • q)) +
      dist (Y + ε • (r • p)) (Y + ε • (s • q)))
    (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos γ) -
      (r * Real.cos φ + s * Real.cos ψ)) (Set.Ici 0) 0
  exact HasDerivWithinAt.congr_deriv (HasDerivWithinAt.add
    (HasDerivWithinAt.add hleft.hasDerivWithinAt hright.hasDerivWithinAt) hmiddle) (by ring)

/-- The characteristic excess `4rs·cos γ` is exactly what makes the preceding
variation negative. -/
theorem acuteSplitLength_slope_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X Y p q : E} {r s γ φ ψ : ℝ}
    (hne : Y ≠ X) (hr : 0 < r) (hs : 0 < s)
    (hγ : φ + ψ = γ) (hacute : 0 < Real.cos γ)
    (hφnonneg : 0 ≤ Real.cos φ) (hψnonneg : 0 ≤ Real.cos ψ)
    (hsin : r * Real.sin φ = s * Real.sin ψ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hcos : ⟪p, q⟫ = Real.cos γ)
    (hφ : ⟪p, Y - X⟫ / ‖Y - X‖ = -Real.cos φ)
    (hψ : ⟪q, Y - X⟫ / ‖Y - X‖ = -Real.cos ψ) :
    ∃ d : ℝ, d < 0 ∧ HasDerivWithinAt (acuteSplitLength X Y p q r s) d (Set.Ici 0) 0 := by
  exact ⟨_, sqrt_sub_cos_projections_neg hr hs hγ hacute hφnonneg hψnonneg hsin,
    acuteSplitLength_hasDerivWithinAt hne hr hs hp hq hcos hφ hψ⟩

end HearingTetrahedra.FirstActive
