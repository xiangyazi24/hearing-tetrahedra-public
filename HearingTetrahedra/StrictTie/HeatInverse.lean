import HearingTetrahedra.StrictTie.HeatDefects
import HearingTetrahedra.StrictTie.DividedDifference
import HearingTetrahedra.StrictTie.NormalForm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Strict monotonicity of the normalized heat inverse

For four ordered roots of the strict-tie quartic, the sum of normalized area radicals has a
strictly positive third divided difference as its derivative. Continuity at possibly repeated
endpoint roots extends strict monotonicity to the whole level interval. This gives uniqueness.
-/

noncomputable section

namespace HearingTetrahedra.StrictTie

open TetraGram
open scoped BigOperators InnerProductSpace

/-- The first derivative of the weighted radical slope on the unit interval. -/
def areaRadicalSlopeFirst (x : ℝ) : ℝ :=
  (1 - 8 * x + 8 * x ^ 2) / (4 * areaRadical x)

/-- The second derivative of the weighted radical slope on the unit interval. -/
def areaRadicalSlopeSecond (x : ℝ) : ℝ :=
  -(1 - 2 * x) * (1 + 8 * x - 8 * x ^ 2) /
    (8 * (x * (1 - x)) * areaRadical x)

/-- The third derivative of the weighted radical slope on the unit interval. -/
def areaRadicalSlopeThird (x : ℝ) : ℝ :=
  3 / (16 * (x * (1 - x)) ^ 2 * areaRadical x)

/-- The weighted radical slope has its elementary first derivative formula. -/
theorem hasDerivAt_areaRadicalSlopeFirst {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt areaRadicalSlope (areaRadicalSlopeFirst x) x := by
  have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have h := (((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 2)).mul
    (hasDerivAt_areaRadical hx)).div_const 2
  change HasDerivAt (fun y : ℝ => (1 - 2 * y) * areaRadical y / 2)
    (areaRadicalSlopeFirst x) x
  apply h.congr_deriv
  simp only [areaRadicalSlopeFirst, areaRadicalSlope,
    Pi.sub_apply, id_eq]
  set r : ℝ := areaRadical x with hr

  have hs : r ^ 2 = x * (1 - x) := by rw [hr]; exact Real.sq_sqrt hp.le
  rw [← hs]
  have hr0 : r ≠ 0 := by rw [hr]; exact Real.sqrt_ne_zero'.mpr hp
  field_simp [hr0]
  linear_combination (-16) * hs

/-- Differentiating once more gives the elementary second derivative formula. -/
theorem hasDerivAt_areaRadicalSlopeSecond {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt areaRadicalSlopeFirst (areaRadicalSlopeSecond x) x := by
  have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hn := (((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 8)).add
    (((hasDerivAt_id x).pow 2).const_mul 8))
  have hd := hn.div ((hasDerivAt_areaRadical hx).const_mul 4)
    (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (Real.sqrt_ne_zero'.mpr hp))
  change HasDerivAt (fun y : ℝ => (1 - 8 * y + 8 * y ^ 2) / (4 * areaRadical y))
    (areaRadicalSlopeSecond x) x
  apply hd.congr_deriv
  simp only [areaRadicalSlopeSecond, areaRadicalSlope,
    Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]
  set r : ℝ := areaRadical x with hr

  have hs : r ^ 2 = x * (1 - x) := by rw [hr]; exact Real.sq_sqrt hp.le
  rw [← hs]
  have hr0 : r ≠ 0 := by rw [hr]; exact Real.sqrt_ne_zero'.mpr hp
  field_simp [hr0]
  linear_combination 128 * (2 * x - 1) * hs

/-- The third derivative of the weighted radical slope is the stated positive
multiple of the negative fifth power of `x(1-x)`. -/
theorem hasDerivAt_areaRadicalSlopeThird {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt areaRadicalSlopeSecond (areaRadicalSlopeThird x) x := by
  have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hp' : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x :=
    ((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).congr_deriv (by
      simp only [Pi.sub_apply, id_eq]
      ring)
  have hn := (((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 2)).neg.mul
    ((((hasDerivAt_const x 1).add ((hasDerivAt_id x).const_mul 8)).sub
      (((hasDerivAt_id x).pow 2).const_mul 8))))
  have hd := hn.div ((hp'.const_mul 8).mul (hasDerivAt_areaRadical hx))
    (mul_ne_zero (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) hp.ne')
      (Real.sqrt_ne_zero'.mpr hp))
  change HasDerivAt (fun y : ℝ => -(1 - 2 * y) * (1 + 8 * y - 8 * y ^ 2) /
    (8 * (y * (1 - y)) * areaRadical y)) (areaRadicalSlopeThird x) x
  apply hd.congr_deriv
  simp only [areaRadicalSlopeThird, areaRadicalSlope,
    Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, id_eq]
  set r : ℝ := areaRadical x with hr

  have hs : r ^ 2 = x * (1 - x) := by rw [hr]; exact Real.sq_sqrt hp.le
  rw [← hs]
  have hr0 : r ≠ 0 := by rw [hr]; exact Real.sqrt_ne_zero'.mpr hp
  field_simp [hr0]
  linear_combination (-192 * (8 * x ^ 2 - 8 * x + 1)) * hs

/-- The weighted radical slope is three times continuously differentiable on
the open unit interval. -/
theorem contDiffOn_areaRadicalSlope : ContDiffOn ℝ 3 areaRadicalSlope (Set.Ioo 0 1) := by
  have hp : ContDiffOn ℝ 3 (fun x : ℝ => x * (1 - x)) (Set.Ioo 0 1) :=
    contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)
  have hr : ContDiffOn ℝ 3 areaRadical (Set.Ioo 0 1) := by
    change ContDiffOn ℝ 3 (fun x : ℝ => √(x * (1 - x))) (Set.Ioo 0 1)
    exact hp.sqrt fun x hx => (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  exact ((contDiffOn_const.sub ((contDiffOn_const.mul contDiffOn_id) :
    ContDiffOn ℝ 3 (fun x : ℝ => 2 * x) (Set.Ioo 0 1))).mul hr).div_const 2

/-- The third iterated derivative agrees with the elementary positive formula. -/
theorem iteratedDeriv_three_areaRadicalSlope {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    iteratedDeriv 3 areaRadicalSlope x = areaRadicalSlopeThird x := by
  have h₁ : Set.EqOn (deriv areaRadicalSlope) areaRadicalSlopeFirst (Set.Ioo 0 1) :=
    fun y hy => (hasDerivAt_areaRadicalSlopeFirst hy).deriv
  have h₂ : Set.EqOn (deriv areaRadicalSlopeFirst) areaRadicalSlopeSecond (Set.Ioo 0 1) :=
    fun y hy => (hasDerivAt_areaRadicalSlopeSecond hy).deriv
  calc
    iteratedDeriv 3 areaRadicalSlope x = iteratedDeriv 2 (deriv areaRadicalSlope) x := by
      rw [iteratedDeriv_succ']
    _ = iteratedDeriv 2 areaRadicalSlopeFirst x :=
      h₁.iteratedDeriv_of_isOpen isOpen_Ioo 2 hx
    _ = iteratedDeriv 1 (deriv areaRadicalSlopeFirst) x := by rw [iteratedDeriv_succ']
    _ = iteratedDeriv 1 areaRadicalSlopeSecond x :=
      h₂.iteratedDeriv_of_isOpen isOpen_Ioo 1 hx
    _ = deriv areaRadicalSlopeSecond x := by rw [iteratedDeriv_one]
    _ = areaRadicalSlopeThird x := (hasDerivAt_areaRadicalSlopeThird hx).deriv

/-- The third divided difference of the weighted radical slope is strictly
positive at every strictly ordered quadruple of unit-interval nodes. -/
theorem fourthDividedDifference_areaRadicalSlope_pos
    {x : Fin 4 → ℝ} (hx : StrictMono x) (hxmem : ∀ i, x i ∈ Set.Ioo 0 1) :
    0 < fourthDividedDifference areaRadicalSlope x := by
  obtain ⟨ξ, hξ, hm⟩ :=
    DividedDifference.exists_iteratedDeriv_eq_factorial_mul_coefficient
      contDiffOn_areaRadicalSlope hx hxmem
  have heq : fourthDividedDifference areaRadicalSlope x =
      DividedDifference.coefficient areaRadicalSlope x := rfl
  rw [heq]
  rw [iteratedDeriv_three_areaRadicalSlope hξ] at hm
  have hp : 0 < areaRadicalSlopeThird ξ := by
    have hq : 0 < ξ * (1 - ξ) := mul_pos hξ.1 (sub_pos.mpr hξ.2)
    unfold areaRadicalSlopeThird areaRadical
    positivity
  have hf : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf] at hm
  nlinarith

/-- A continuous four-root curve on a level interval. Interior roots are
simple and differentiable; endpoint roots are allowed to coalesce. -/
structure HeatRootCurve (U B a b : ℝ) where
  /-- The four ordered root branches. -/
  root : Fin 4 → ℝ → ℝ
  /-- Every root branch is continuous including both endpoints. -/
  root_cont : ∀ i, ContinuousOn (root i) (Set.Icc a b)
  /-- All four roots lie in the open unit interval. -/
  root_mem : ∀ t ∈ Set.Icc a b, ∀ i, root i t ∈ Set.Ioo 0 1
  /-- Interior root nodes have strict pairwise order. -/
  root_strict : ∀ t ∈ Set.Ioo a b, StrictMono fun i => root i t
  /-- Interior root branches are differentiable. -/
  root_diff : ∀ t ∈ Set.Ioo a b, ∀ i, DifferentiableAt ℝ (root i) t
  /-- The four roots factor the heat quartic, with multiplicity. -/
  factor : ∀ t ∈ Set.Icc a b, ∀ z,
    heatQuartic U B t z = ∏ j, (z - root j t)

namespace HeatRootCurve

variable {U B a b : ℝ} (C : HeatRootCurve U B a b)

/-- The area-radical reading along a root curve. -/def radicalSum (t : ℝ) : ℝ := ∑ i, areaRadical (C.root i t)

/-- The radical reading is continuous through both interval endpoints. -/
theorem continuousOn_radicalSum : ContinuousOn C.radicalSum (Set.Icc a b) := by
  change ContinuousOn (fun t => ∑ i, areaRadical (C.root i t)) (Set.Icc a b)
  apply continuousOn_finsetSum
  intro i hi
  change ContinuousOn (fun t => √((C.root i t) * (1 - C.root i t))) (Set.Icc a b)
  exact Real.continuous_sqrt.comp_continuousOn
    ((C.root_cont i).mul (continuousOn_const.sub (C.root_cont i)))

/-- The derivative of the radical reading is strictly positive at every
interior level. -/
theorem hasDerivAt_radicalSum {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt C.radicalSum
      (fourthDividedDifference areaRadicalSlope (fun i => C.root i t)) t := by
  have hfac : ∀ᶠ s in nhds t, ∀ z,
      heatQuartic U B s z = ∏ j, (z - C.root j s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact C.factor s ⟨hs.1.le, hs.2.le⟩
  exact hasDerivAt_sum_areaRadical
    (fun i => (C.root_diff t ht i).hasDerivAt) hfac
    (fun i => C.root_mem t ⟨ht.1.le, ht.2.le⟩ i) (C.root_strict t ht)

/-- The same heat radical reading cannot occur at two different levels. -/
theorem strictMonoOn_radicalSum : StrictMonoOn C.radicalSum (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) C.continuousOn_radicalSum
  intro t ht
  have ht' : t ∈ Set.Ioo a b := by simpa only [interior_Icc] using ht
  have hd := C.hasDerivAt_radicalSum ht'
  change 0 < deriv C.radicalSum t
  rw [hd.deriv]
  exact fourthDividedDifference_areaRadicalSlope_pos (C.root_strict t ht')
    (fun i => C.root_mem t ⟨ht'.1.le, ht'.2.le⟩ i)

/-- Equality of the radical component of the heat data determines the level
parameter, including at endpoints with repeated roots. -/
theorem level_eq_of_radicalSum_eq {t u : ℝ} (ht : t ∈ Set.Icc a b) (hu : u ∈ Set.Icc a b)
    (h : C.radicalSum t = C.radicalSum u) : t = u :=
  C.strictMonoOn_radicalSum.injOn ht hu h

end HeatRootCurve

/-- Two strict-tie shapes represented on the same complete root curve have
all their weights and area-vector Gram entries matched, up to a face
permutation, when the heat quantities coincide. -/
theorem gram_eq_of_common_heat_root_curve
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : StrictTieShape (E := E)} {T : StrictTieShape (E := F)}
    {U B a b P Q R A : ℝ} {H : HeatRootCurve U B a b} {t u : ℝ}
    (ht : t ∈ Set.Icc a b) (hu : u ∈ Set.Icc a b)
    (hSD : Q = S.weightSum ^ 2 * S.weightProduct)
    (hTD : Q = T.weightSum ^ 2 * T.weightProduct)
    (hSC : CrelleEquation P Q R (-2 * S.weightProduct))
    (hTC : CrelleEquation P Q R (-2 * T.weightProduct))
    (hSA : A = ∑ i, ‖S.areaVector i‖) (hTA : A = ∑ i, ‖T.areaVector i‖)
    (σ τ : Equiv.Perm Face)
    (hS : ∀ i, S.normalizedWeight i = H.root (σ i) t)
    (hT : ∀ i, T.normalizedWeight i = H.root (τ i) u) :
    ∃ ρ : Equiv.Perm Face, (∀ i, S.weight i = T.weight (ρ i)) ∧
      ∀ i j, ⟪S.areaVector i, S.areaVector j⟫_ℝ =
        ⟪T.areaVector (ρ i), T.areaVector (ρ j)⟫_ℝ := by
  have hW : S.weightSum = T.weightSum :=
    (S.weightSum_eq_heat hSD hSC).trans (T.weightSum_eq_heat hTD hTC).symm
  have hrS : A / S.weightSum = H.radicalSum t := by
    rw [S.surface_div_weightSum hSA]
    unfold HeatRootCurve.radicalSum
    calc
      ∑ i, areaRadical (S.normalizedWeight i) =
          ∑ i, areaRadical (H.root (σ i) t) := Finset.sum_congr rfl fun i _ => by rw [hS i]
      _ = ∑ i, areaRadical (H.root i t) :=
        Equiv.sum_comp σ (fun i => areaRadical (H.root i t))
  have hrT : A / T.weightSum = H.radicalSum u := by
    rw [T.surface_div_weightSum hTA]
    unfold HeatRootCurve.radicalSum
    calc
      ∑ i, areaRadical (T.normalizedWeight i) =
          ∑ i, areaRadical (H.root (τ i) u) := Finset.sum_congr rfl fun i _ => by rw [hT i]
      _ = ∑ i, areaRadical (H.root i u) :=
        Equiv.sum_comp τ (fun i => areaRadical (H.root i u))
  rw [hW] at hrS
  have htu : t = u := H.level_eq_of_radicalSum_eq ht hu (hrS.symm.trans hrT)
  let ρ := σ.trans τ.symm
  have heq (i : Face) : S.normalizedWeight i = T.normalizedWeight (ρ i) := by
    rw [hS i, hT (ρ i), ← htu]
    dsimp only [ρ, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
  have hw (i : Face) : S.weight i = T.weight (ρ i) := by
    calc
      S.weight i = S.weightSum * S.normalizedWeight i := by
        unfold StrictTieShape.normalizedWeight
        simpa only [mul_div_assoc] using
          (mul_div_cancel_left₀ (S.weight i) S.weightSum_pos.ne').symm
      _ = T.weightSum * T.normalizedWeight (ρ i) := by rw [hW, heq i]
      _ = T.weight (ρ i) := by
        unfold StrictTieShape.normalizedWeight
        simpa only [mul_div_assoc] using
          (mul_div_cancel_left₀ (T.weight (ρ i)) T.weightSum_pos.ne')
  exact ⟨ρ, hw, S.gram_eq_of_weight_eq ρ hw⟩

end HearingTetrahedra.StrictTie
