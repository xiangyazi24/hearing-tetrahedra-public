import HearingTetrahedra.StrictTie.QuarticLevel
import HearingTetrahedra.StrictTie.LevelConvexity
import HearingTetrahedra.StrictTie.HeatInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Complete root curves of the strict-tie heat quartic

The roots in the open unit interval are the level sets of `R₀(x) = -x² + U/x + B/(1-x)`.  The
four-root levels form an interval, and the ordered roots vary continuously on that interval.
-/

noncomputable section

namespace HearingTetrahedra.StrictTie

/-- A heat level has four roots in the open unit interval, counted with
algebraic multiplicity. -/
def HasFourHeatRoots (U B t : ℝ) : Prop :=
  ∃ x : Fin 4 → ℝ, (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧
    ∀ z, heatQuartic U B t z = ∏ j, (z - x j)

/-- A root curve whose interval contains exactly the levels having four roots
in the open unit interval, counted with multiplicity. -/
structure CompleteHeatRootCurve (U B a b : ℝ) extends HeatRootCurve U B a b where
  /-- The interval is precisely the four-root level set. -/
  level_iff (t : ℝ) : t ∈ Set.Icc a b ↔ HasFourHeatRoots U B t

/-- The second derivative of the heat quartic in its root variable. -/
def heatQuarticXSecond (_U _B t x : ℝ) : ℝ := 12 * x ^ 2 - 6 * x + 2 * t

/-- The heat quartic derivative has its elementary second derivative. -/
theorem hasDerivAt_heatQuarticXSecond (U B t x : ℝ) :
    HasDerivAt (heatQuarticXDeriv U B t) (heatQuarticXSecond U B t x) x := by
  have h := (((hasDerivAt_const (x := x) (c := (4 : ℝ))).mul
      ((hasDerivAt_id x).pow 3)).sub ((hasDerivAt_const (x := x) (c := (3 : ℝ))).mul
      ((hasDerivAt_id x).pow 2))).add ((hasDerivAt_const (x := x) (c := (2 * t))).mul
      (hasDerivAt_id x)) |>.sub_const (t + U - B)
  have h' : HasDerivAt _ (heatQuarticXSecond U B t x) x := h.congr_deriv (by
    simp only [heatQuarticXSecond, id_eq, Pi.pow_apply, Nat.cast_ofNat,
      Nat.reduceSub, zero_mul, zero_add]
    ring)
  change HasDerivAt (fun y : ℝ => 4 * y ^ 3 - 3 * y ^ 2 + 2 * t * y - (t + U - B))
    (heatQuarticXSecond U B t x) x
  exact h'

/-- A cubic factor forces the second derivative of the heat quartic to vanish
at its base point. -/
theorem heatQuarticXSecond_eq_zero_of_cube {U B t d l : ℝ}
    (h : ∀ z, heatQuartic U B t z = (z - d) ^ 3 * (z - l)) :
    heatQuarticXSecond U B t d = 0 := by
  have heq : heatQuartic U B t = fun z => (z - d) ^ 3 * (z - l) := funext h
  have hd : heatQuarticXDeriv U B t = fun z => 3 * (z - d) ^ 2 * (z - l) + (z - d) ^ 3 := by
    funext z
    apply (hasDerivAt_heatQuartic U B t z).unique
    rw [heq]
    have hp := (((hasDerivAt_id z).sub_const d).pow 3).mul ((hasDerivAt_id z).sub_const l)
    have he : (fun w : ℝ => (w - d) ^ 3 * (w - l)) =
        (fun w : ℝ => w - d) ^ 3 * (fun w : ℝ => w - l) := by
      ext w
      rfl
    rw [he]
    apply HasDerivAt.congr_deriv hp
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, mul_one, Pi.pow_apply]
  have hs := hasDerivAt_heatQuarticXSecond U B t d
  rw [hd] at hs
  apply hs.unique
  have h1 : HasDerivAt (fun z : ℝ => 3 * (z - d) ^ 2) 0 d := by
    have h := (((hasDerivAt_id d).sub_const d).pow 2).const_mul 3
    apply h.congr_deriv
    simp
  have h2 : HasDerivAt (fun z : ℝ => (z - d) ^ 3) 0 d := by
    have h := ((hasDerivAt_id d).sub_const d).pow 3
    apply h.congr_deriv
    simp
  have hp := h1.mul ((hasDerivAt_id d).sub_const l) |>.add h2
  have he : (fun z : ℝ => 3 * (z - d) ^ 2 * (z - l) + (z - d) ^ 3) =
      (fun z : ℝ => 3 * (z - d) ^ 2) * (fun z : ℝ => z - l) + (fun z : ℝ => (z - d) ^ 3) := by
    ext z
    rfl
  rw [he]
  simpa using hp

/-- Two four-factor expansions with the same values at every real point have
the same root tuple up to a permutation. -/
theorem exists_perm_of_prod_sub_eq {x y : Fin 4 → ℝ}
    (h : ∀ z, ∏ i, (z - x i) = ∏ i, (z - y i)) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, x i = y (σ i) := by
  have hp : (∏ i, (Polynomial.X - Polynomial.C (x i))) =
      ∏ i, (Polynomial.X - Polynomial.C (y i)) := by
    apply Polynomial.funext
    intro z
    simpa only [Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using h z
  have hm := congrArg Polynomial.roots hp
  have hmul : (Finset.univ.val.map x : Multiset ℝ) =
      Finset.univ.val.map y := by
    change (Multiset.map (fun i => Polynomial.X - Polynomial.C (x i))
      Finset.univ.val).prod.roots = (Multiset.map (fun i =>
        Polynomial.X - Polynomial.C (y i)) Finset.univ.val).prod.roots at hm
    change (Multiset.map ((fun a : ℝ => Polynomial.X - Polynomial.C a) ∘ x)
      Finset.univ.val).prod.roots = (Multiset.map ((fun a : ℝ =>
        Polynomial.X - Polynomial.C a) ∘ y) Finset.univ.val).prod.roots at hm
    rw [← Multiset.map_map, ← Multiset.map_map] at hm
    simpa only [Polynomial.roots_multiset_prod_X_sub_C] using hm
  have hxy : List.Perm (List.ofFn x) (List.ofFn y) := by
    apply Multiset.coe_eq_coe.mp
    simpa only [Fin.univ_val_map] using hmul
  have hsort : x ∘ Tuple.sort x = y ∘ Tuple.sort y := by
    apply List.ofFn_injective
    apply List.Perm.eq_of_sortedLE
      (Tuple.monotone_sort x).sortedLE_ofFn (Tuple.monotone_sort y).sortedLE_ofFn
    exact ((Tuple.sort x).ofFn_comp_perm x).trans
      (hxy.trans ((Tuple.sort y).ofFn_comp_perm y).symm)
  refine ⟨(Tuple.sort x).symm.trans (Tuple.sort y), fun i => ?_⟩
  calc
    x i = x (Tuple.sort x ((Tuple.sort x).symm i)) := by rw [Equiv.apply_symm_apply]
    _ = y (Tuple.sort y ((Tuple.sort x).symm i)) := congrFun hsort ((Tuple.sort x).symm i)
    _ = y (((Tuple.sort x).symm.trans (Tuple.sort y)) i) := rfl

/-- The level function whose intersections with horizontal lines are the heat
quartic roots in the open unit interval. -/
def heatLevel (U B x : ℝ) : ℝ := -x ^ 2 + U / x + B / (1 - x)

/-- The first derivative of `heatLevel` on the open unit interval. -/
def heatLevelFirst (U B x : ℝ) : ℝ := -2 * x - U / x ^ 2 + B / (1 - x) ^ 2

/-- The second derivative of `heatLevel` on the open unit interval. -/
def heatLevelSecond (U B x : ℝ) : ℝ := -2 + 2 * U / x ^ 3 + 2 * B / (1 - x) ^ 3

/-- The elementary first-derivative formula for the heat level function. -/
theorem hasDerivAt_heatLevelFirst (U B x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (heatLevel U B) (heatLevelFirst U B x) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_of_lt hx.2))
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun y : ℝ => U / y) (-U / x ^ 2) x := by
    have h := HasDerivAt.div (hasDerivAt_const (x := x) (c := U))
      (hasDerivAt_id' (x := x)) hx0
    refine HasDerivAt.congr_deriv h ?_
    field_simp
    ring
  have h3 : HasDerivAt (fun y : ℝ => B / (1 - y)) (B / (1 - x) ^ 2) x := by
    have hi : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      (hasDerivAt_id' (x := x)).const_sub 1
    have h := HasDerivAt.div (hasDerivAt_const (x := x) (c := B)) hi hx1
    refine HasDerivAt.congr_deriv h ?_
    field_simp
    ring
  have hsum : HasDerivAt (fun y : ℝ => -y ^ 2 + U / y + B / (1 - y))
      (-(2 * x) + (-U / x ^ 2) + B / (1 - x) ^ 2) x :=
    HasDerivAt.add (HasDerivAt.add (HasDerivAt.neg h1) h2) h3
  unfold heatLevel heatLevelFirst
  exact HasDerivAt.congr_deriv hsum (by ring)

/-- The elementary second-derivative formula for the heat level function. -/
theorem hasDerivAt_heatLevelSecond (U B x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (heatLevelFirst U B) (heatLevelSecond U B x) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_of_lt hx.2))
  have h1 : HasDerivAt (fun y : ℝ => -2 * y) (-2) x := hasDerivAt_const_mul (-2)
  have h2 : HasDerivAt (fun y : ℝ => U / y ^ 2) (-2 * U / x ^ 3) x := by
    have h := HasDerivAt.div (hasDerivAt_const (x := x) (c := U))
      (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx0)
    refine HasDerivAt.congr_deriv h ?_
    field_simp
    ring
  have h3 : HasDerivAt (fun y : ℝ => B / (1 - y) ^ 2) (2 * B / (1 - x) ^ 3) x := by
    have hi : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      (hasDerivAt_id' (x := x)).const_sub 1
    have hs : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (-2 * (1 - x)) x := by
      have h := HasDerivAt.pow hi 2
      refine HasDerivAt.congr_deriv h ?_
      ring
    have h := HasDerivAt.div (hasDerivAt_const (x := x) (c := B)) hs (pow_ne_zero 2 hx1)
    refine HasDerivAt.congr_deriv h ?_
    field_simp
    ring
  have hsum : HasDerivAt (fun y : ℝ => -2 * y - U / y ^ 2 + B / (1 - y) ^ 2)
      ((-2) - (-2 * U / x ^ 3) + 2 * B / (1 - x) ^ 3) x :=
    HasDerivAt.add (HasDerivAt.sub h1 h2) h3
  unfold heatLevelFirst heatLevelSecond
  exact HasDerivAt.congr_deriv hsum (by ring)

/-- The second derivative of the heat level is strictly convex for positive
product parameters. -/
theorem strictConvexOn_heatLevelSecond (U B : ℝ) (hU : 0 < U) (hB : 0 < B) :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (heatLevelSecond U B) := by
  unfold heatLevelSecond
  exact HearingTetrahedra.StrictTie.level_deriv2_strictConvex U B hU hB

/-- Strictly convex functions cannot vanish at three ordered points. -/
theorem not_three_eq_zero_of_strictConvexOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) {x y z : ℝ} (hx : x ∈ s) (hz : z ∈ s)
    (hxy : x < y) (hyz : y < z) (hx0 : f x = 0) (hy0 : f y = 0) (hz0 : f z = 0) : False := by
  have h := hf.slope_strict_mono_adjacent hx hz hxy hyz
  rw [hx0, hy0, hz0] at h
  norm_num at h

/-- The first quartic derivative has an algebraic expression in the heat level
and its first derivative. -/
theorem heatQuarticXDeriv_eq_level (U B t x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    heatQuarticXDeriv U B t x = (1 - 2 * x) * (heatLevel U B x - t) +
      x * (1 - x) * heatLevelFirst U B x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_of_lt hx.2))
  simp only [heatQuarticXDeriv, heatLevel, heatLevelFirst]
  field_simp
  ring

/-- The second quartic derivative has an algebraic expression in the heat
level and its first two derivatives. -/
theorem heatQuarticXSecond_eq_level (U B t x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    heatQuarticXSecond U B t x = -2 * (heatLevel U B x - t) +
      2 * (1 - 2 * x) * heatLevelFirst U B x + x * (1 - x) * heatLevelSecond U B x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_of_lt hx.2))
  simp only [heatQuarticXSecond, heatLevel, heatLevelFirst, heatLevelSecond]
  field_simp
  ring

/-- The heat level exceeds the explicit left reciprocal lower bound. -/
theorem sub_one_lt_heatLevel_left (U B : ℝ) (hB : 0 < B) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : U / x - 1 < heatLevel U B x := by
  have hx2 : x ^ 2 < 1 := by
    have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
    nlinarith
  have hp : 0 < B / (1 - x) := div_pos hB (sub_pos.mpr hx.2)
  simp only [heatLevel]
  nlinarith

/-- The heat level exceeds the explicit right reciprocal lower bound. -/
theorem sub_one_lt_heatLevel_right (U B : ℝ) (hU : 0 < U) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : B / (1 - x) - 1 < heatLevel U B x := by
  have hx2 : x ^ 2 < 1 := by
    have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
    nlinarith
  have hp : 0 < U / x := div_pos hU hx.1
  simp only [heatLevel]
  nlinarith

/-- Three ordered stationary points of the heat level function in the open
unit interval. -/
def HasThreeLevelCriticalPoints (U B : ℝ) : Prop :=
  ∃ p q r : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 ∧ q ∈ Set.Ioo (0 : ℝ) 1 ∧
    r ∈ Set.Ioo (0 : ℝ) 1 ∧ p < q ∧ q < r ∧
    heatLevelFirst U B p = 0 ∧ heatLevelFirst U B q = 0 ∧ heatLevelFirst U B r = 0

/-- A level whose value is attained at a point where the heat level's first
two derivatives vanish. -/
def HasDegenerateLevelPoint (U B t : ℝ) : Prop :=
  ∃ d : ℝ, d ∈ Set.Ioo (0 : ℝ) 1 ∧ heatLevel U B d = t ∧
    heatLevelFirst U B d = 0 ∧ heatLevelSecond U B d = 0

/-- A repeated factor at an indexed root makes the heat quartic derivative
vanish there. -/
theorem heatQuarticXDeriv_eq_zero_of_duplicate {U B t : ℝ} {x : Fin 4 → ℝ}
    {i j : Fin 4} (hij : i ≠ j) (hijx : x i = x j)
    (hfactor : ∀ z, heatQuartic U B t z = ∏ k, (z - x k)) :
    heatQuarticXDeriv U B t (x i) = 0 := by
  rw [heatQuarticXDeriv_eq_nodeProduct hfactor]
  unfold nodeProduct
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
  exact sub_eq_zero.mpr hijx

/-- The first heat-level derivative vanishes at a repeated heat root. -/
theorem heatLevelFirst_eq_zero_of_duplicate {U B t : ℝ} {x : Fin 4 → ℝ}
    {i j : Fin 4} (hij : i ≠ j) (hijx : x i = x j)
    (hx : x i ∈ Set.Ioo (0 : ℝ) 1)
    (hfactor : ∀ z, heatQuartic U B t z = ∏ k, (z - x k)) :
    heatLevelFirst U B (x i) = 0 := by
  have hr : heatLevel U B (x i) = t := by
    apply (HearingTetrahedra.StrictTie.quartic_root_iff U B t (x i) hx).mp
    change heatQuartic U B t (x i) = 0
    rw [hfactor]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (x i))
  have hd := heatQuarticXDeriv_eq_zero_of_duplicate hij hijx hfactor
  rw [heatQuarticXDeriv_eq_level U B t (x i) hx, hr] at hd
  simp only [sub_self, mul_zero, zero_add] at hd
  exact (mul_eq_zero.mp hd).resolve_left
    (mul_ne_zero (ne_of_gt hx.1) (sub_ne_zero.mpr (Ne.symm (ne_of_lt hx.2))))

/-- Rolle's theorem supplies a heat-level critical point strictly between two
distinct roots at the same level. -/
theorem exists_heatLevelFirst_eq_zero_between {U B t x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hxy : x < y) (hRx : heatLevel U B x = t) (hRy : heatLevel U B y = t) :
    ∃ c ∈ Set.Ioo x y, heatLevelFirst U B c = 0 := by
  have hmem : Set.Icc x y ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro z hz
    exact ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  have hc : ContinuousOn (heatLevel U B) (Set.Icc x y) := fun z hz =>
    (hasDerivAt_heatLevelFirst U B z (hmem hz)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hzero⟩ := exists_hasDerivAt_eq_zero hxy hc (hRx.trans hRy.symm)
    (fun z hz => hasDerivAt_heatLevelFirst U B z
      (hmem (Set.Ioo_subset_Icc_self hz)))
  exact ⟨c, hc, hzero⟩

/-- An adjacent pair of sorted heat roots supplies a critical point in the
corresponding closed interval and strictly inside every strict gap. -/
theorem exists_critical_between_roots {U B t : ℝ} {x : Fin 4 → ℝ}
    {i j : Fin 4} (hij : i ≠ j) (hx : ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1)
    (hlevel : ∀ k, heatLevel U B (x k) = t)
    (hfactor : ∀ z, heatQuartic U B t z = ∏ k, (z - x k)) (hle : x i ≤ x j) :
    ∃ c ∈ Set.Icc (x i) (x j), c ∈ Set.Ioo (0 : ℝ) 1 ∧
      heatLevelFirst U B c = 0 ∧ (x i < x j → x i < c ∧ c < x j) := by
  rcases hle.eq_or_lt with heq | hlt
  · rw [← heq]
    refine ⟨x i, Set.right_mem_Icc.mpr le_rfl, hx i,
      heatLevelFirst_eq_zero_of_duplicate hij heq (hx i) hfactor, fun h => (lt_irrefl _ h).elim⟩
  · obtain ⟨c, hc, hzero⟩ := exists_heatLevelFirst_eq_zero_between (hx i) (hx j) hlt
      (hlevel i) (hlevel j)
    exact ⟨c, Set.Ioo_subset_Icc_self hc, ⟨hx i |>.1.trans hc.1, hc.2.trans (hx j).2⟩,
      hzero, fun _ => hc⟩

/-- Four heat roots either produce three distinct critical points or a single
degenerate critical point at their own level. -/
theorem three_critical_or_degenerate {U B t : ℝ} (h : HasFourHeatRoots U B t) :
    HasThreeLevelCriticalPoints U B ∨ HasDegenerateLevelPoint U B t := by
  obtain ⟨x, hx, hfactor⟩ := h
  let y := x ∘ Tuple.sort x
  have hy : Monotone y := Tuple.monotone_sort x
  have hmem : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1 := fun i => hx (Tuple.sort x i)
  have hfacy : ∀ z, heatQuartic U B t z = ∏ j, (z - y j) := by
    intro z
    rw [hfactor]
    exact (Equiv.prod_comp (Tuple.sort x) (fun j => z - x j)).symm
  have hlevel : ∀ i, heatLevel U B (y i) = t := by
    intro i
    apply (HearingTetrahedra.StrictTie.quartic_root_iff U B t (y i) (hmem i)).mp
    change heatQuartic U B t (y i) = 0
    rw [hfacy]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (y i))
  have h01 := hy (show (0 : Fin 4) ≤ 1 by decide)
  have h12 := hy (show (1 : Fin 4) ≤ 2 by decide)
  have h23 := hy (show (2 : Fin 4) ≤ 3 by decide)
  have hD01 (h0 : y 0 = y 1) (h1 : y 1 = y 2) : HasDegenerateLevelPoint U B t := by
    have hcube : ∀ z, heatQuartic U B t z = (z - y 0) ^ 3 * (z - y 3) := by
      intro z
      rw [hfacy]
      simp only [Fin.prod_univ_four, ← h0, ← h1]
      ring
    have hsecond0 := heatQuarticXSecond_eq_zero_of_cube hcube
    rw [heatQuarticXSecond_eq_level U B t (y 0) (hmem 0), hlevel 0,
      heatLevelFirst_eq_zero_of_duplicate (show (0 : Fin 4) ≠ 1 by decide) h0 (hmem 0) hfacy] at hsecond0
    simp only [sub_self, mul_zero, zero_add] at hsecond0
    refine ⟨y 0, hmem 0, hlevel 0,
      heatLevelFirst_eq_zero_of_duplicate (show (0 : Fin 4) ≠ 1 by decide) h0 (hmem 0) hfacy, ?_⟩
    exact (mul_eq_zero.mp hsecond0).resolve_left
      (mul_ne_zero (ne_of_gt (hmem 0).1) (sub_ne_zero.mpr (Ne.symm (ne_of_lt (hmem 0).2))))
  have hD12 (h1 : y 1 = y 2) (h2 : y 2 = y 3) : HasDegenerateLevelPoint U B t := by
    have hcube : ∀ z, heatQuartic U B t z = (z - y 0) * (z - y 1) ^ 3 := by
      intro z
      rw [hfacy]
      simp only [Fin.prod_univ_four, ← h1, ← h2]
      ring
    have hsecond0 := heatQuarticXSecond_eq_zero_of_cube (d := y 1) (l := y 0) (fun z => by
      rw [hcube]
      ring)
    have hfirst := heatLevelFirst_eq_zero_of_duplicate
      (show (1 : Fin 4) ≠ 2 by decide) h1 (hmem 1) hfacy
    rw [heatQuarticXSecond_eq_level U B t (y 1) (hmem 1), hlevel 1, hfirst] at hsecond0
    simp only [sub_self, mul_zero, zero_add] at hsecond0
    refine ⟨y 1, hmem 1, hlevel 1, hfirst, ?_⟩
    exact (mul_eq_zero.mp hsecond0).resolve_left
      (mul_ne_zero (ne_of_gt (hmem 1).1) (sub_ne_zero.mpr (Ne.symm (ne_of_lt (hmem 1).2))))
  by_cases hA : y 0 = y 1 ∧ y 1 = y 2
  · exact Or.inr (hD01 hA.1 hA.2)
  by_cases hB : y 1 = y 2 ∧ y 2 = y 3
  · exact Or.inr (hD12 hB.1 hB.2)
  apply Or.inl
  obtain ⟨c0, hc0, hc0mem, hc0zero, hc0strict⟩ :=
    exists_critical_between_roots (show (0 : Fin 4) ≠ 1 by decide) hmem hlevel hfacy h01
  obtain ⟨c1, hc1, hc1mem, hc1zero, hc1strict⟩ :=
    exists_critical_between_roots (show (1 : Fin 4) ≠ 2 by decide) hmem hlevel hfacy h12
  obtain ⟨c2, hc2, hc2mem, hc2zero, hc2strict⟩ :=
    exists_critical_between_roots (show (2 : Fin 4) ≠ 3 by decide) hmem hlevel hfacy h23
  have hc01 : c0 < c1 := by
    rcases h01.eq_or_lt with heq | hlt
    · have hlt : y 1 < y 2 := lt_of_le_of_ne h12 (fun h => hA ⟨heq, h⟩)
      exact hc0.2.trans_lt ((hc1strict hlt).1)
    · exact (hc0strict hlt).2.trans_le hc1.1
  have hc12 : c1 < c2 := by
    rcases h12.eq_or_lt with heq | hlt
    · have hlt : y 2 < y 3 := lt_of_le_of_ne h23 (fun h => hB ⟨heq, h⟩)
      exact hc1.2.trans_lt ((hc2strict hlt).1)
    · exact (hc1strict hlt).2.trans_le hc2.1
  exact ⟨c0, c1, c2, hc0mem, hc1mem, hc2mem, hc01, hc12, hc0zero, hc1zero, hc2zero⟩

/-- Rolle's theorem supplies a zero of the heat level's second derivative
between two zeros of its first derivative. -/
theorem exists_heatLevelSecond_eq_zero_between {U B x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hxy : x < y)
    (hx0 : heatLevelFirst U B x = 0) (hy0 : heatLevelFirst U B y = 0) :
    ∃ c ∈ Set.Ioo x y, heatLevelSecond U B c = 0 := by
  have hmem : Set.Icc x y ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz =>
    ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  have hc : ContinuousOn (heatLevelFirst U B) (Set.Icc x y) := fun z hz =>
    (hasDerivAt_heatLevelSecond U B z (hmem hz)).continuousAt.continuousWithinAt
  exact exists_hasDerivAt_eq_zero hxy hc (hx0.trans hy0.symm)
    (fun z hz => hasDerivAt_heatLevelSecond U B z (hmem (Set.Ioo_subset_Icc_self hz)))

/-- Two points where the first two heat-level derivatives vanish coincide. -/
theorem degenerate_point_eq {U B d e : ℝ} (hU : 0 < U) (hB : 0 < B)
    (hd : d ∈ Set.Ioo (0 : ℝ) 1) (he : e ∈ Set.Ioo (0 : ℝ) 1)
    (hd1 : heatLevelFirst U B d = 0) (he1 : heatLevelFirst U B e = 0)
    (hd2 : heatLevelSecond U B d = 0) (he2 : heatLevelSecond U B e = 0) : d = e := by
  have key : ∀ {v w : ℝ}, v ∈ Set.Ioo (0 : ℝ) 1 → w ∈ Set.Ioo (0 : ℝ) 1 →
      v < w → heatLevelFirst U B v = 0 → heatLevelFirst U B w = 0 →
      heatLevelSecond U B v = 0 → heatLevelSecond U B w = 0 → False := by
    intro v w hv hw hvw hv1 hw1 hv2 hw2
    obtain ⟨c, hc, hc2⟩ := exists_heatLevelSecond_eq_zero_between hv hw hvw hv1 hw1
    exact not_three_eq_zero_of_strictConvexOn (strictConvexOn_heatLevelSecond U B hU hB)
      hv hw hc.1 hc.2 hv2 hc2 hw2
  rcases lt_trichotomy d e with h | h | h
  · exact (key hd he h hd1 he1 hd2 he2).elim
  · exact h
  · exact (key he hd h he1 hd1 he2 hd2).elim

/-- Three distinct heat-level critical points exclude a degenerate critical
point at any level. -/
theorem not_degenerate_of_threeCritical {U B t : ℝ} (hU : 0 < U) (hB : 0 < B)
    (h3 : HasThreeLevelCriticalPoints U B) (hd : HasDegenerateLevelPoint U B t) : False := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, hp1, hq1, hr1⟩ := h3
  obtain ⟨d, hd, -, hd1, hd2⟩ := hd
  obtain ⟨u, hu, hu2⟩ := exists_heatLevelSecond_eq_zero_between hp hq hpq hp1 hq1
  obtain ⟨v, hv, hv2⟩ := exists_heatLevelSecond_eq_zero_between hq hr hqr hq1 hr1
  have huM : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1.trans hu.1, hu.2.trans hq.2⟩
  have hvM : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq.1.trans hv.1, hv.2.trans hr.2⟩
  have hconv := strictConvexOn_heatLevelSecond U B hU hB
  have hp2 : heatLevelSecond U B p ≠ 0 := fun hp2 =>
    not_three_eq_zero_of_strictConvexOn hconv hp hvM hu.1 (hu.2.trans hv.1) hp2 hu2 hv2
  have hq2 : heatLevelSecond U B q ≠ 0 := fun hq2 =>
    not_three_eq_zero_of_strictConvexOn hconv huM hvM hu.2 hv.1 hu2 hq2 hv2
  have hr2 : heatLevelSecond U B r ≠ 0 := fun hr2 =>
    not_three_eq_zero_of_strictConvexOn hconv huM hr (hu.2.trans hv.1) hv.2 hu2 hv2 hr2
  rcases lt_trichotomy d p with hdp | hdp | hdp
  · obtain ⟨c, hc, hc2⟩ := exists_heatLevelSecond_eq_zero_between hd hp hdp hd1 hp1
    exact not_three_eq_zero_of_strictConvexOn hconv hd huM hc.1 (hc.2.trans hu.1) hd2 hc2 hu2
  · exact hp2 (hdp ▸ hd2)
  rcases lt_trichotomy d q with hdq | hdq | hdq
  · obtain ⟨c, hc, hc2⟩ := exists_heatLevelSecond_eq_zero_between hp hd hdp hp1 hd1
    obtain ⟨e, he, he2⟩ := exists_heatLevelSecond_eq_zero_between hd hq hdq hd1 hq1
    have hcM : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1.trans hc.1, hc.2.trans hd.2⟩
    have heM : e ∈ Set.Ioo (0 : ℝ) 1 := ⟨hd.1.trans he.1, he.2.trans hq.2⟩
    exact not_three_eq_zero_of_strictConvexOn hconv hcM heM hc.2 he.1 hc2 hd2 he2
  · exact hq2 (hdq ▸ hd2)
  rcases lt_trichotomy d r with hdr | hdr | hdr
  · obtain ⟨c, hc, hc2⟩ := exists_heatLevelSecond_eq_zero_between hq hd hdq hq1 hd1
    obtain ⟨e, he, he2⟩ := exists_heatLevelSecond_eq_zero_between hd hr hdr hd1 hr1
    have hcM : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq.1.trans hc.1, hc.2.trans hd.2⟩
    have heM : e ∈ Set.Ioo (0 : ℝ) 1 := ⟨hd.1.trans he.1, he.2.trans hr.2⟩
    exact not_three_eq_zero_of_strictConvexOn hconv hcM heM hc.2 he.1 hc2 hd2 he2
  · exact hr2 (hdr ▸ hd2)
  · obtain ⟨c, hc, hc2⟩ := exists_heatLevelSecond_eq_zero_between hr hd hdr hr1 hd1
    have hcM : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.trans hc.1, hc.2.trans hd.2⟩
    exact not_three_eq_zero_of_strictConvexOn hconv hvM hd (hv.2.trans hc.1) hc.2 hv2 hc2 hd2

/-- Degenerate critical data determine their heat level. -/
theorem degenerate_level_eq {U B t s : ℝ} (hU : 0 < U) (hB : 0 < B)
    (ht : HasDegenerateLevelPoint U B t) (hs : HasDegenerateLevelPoint U B s) : t = s := by
  obtain ⟨d, hd, hRd, hd1, hd2⟩ := ht
  obtain ⟨e, he, hRe, he1, he2⟩ := hs
  have hde := degenerate_point_eq hU hB hd he hd1 he1 hd2 he2
  rw [← hRd, ← hRe, hde]

/-- Two zeros of a strictly convex function force positive outer signs and a
negative inner sign. -/
theorem signs_of_two_zeros {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    {u v z : ℝ} (hu : u ∈ s) (hv : v ∈ s) (hz : z ∈ s) (huv : u < v)
    (hu0 : f u = 0) (hv0 : f v = 0) :
    (z < u → 0 < f z) ∧ (u < z → z < v → f z < 0) ∧ (v < z → 0 < f z) := by
  have hout : z < u → 0 < f z := by
    intro hzu
    have h := hf.slope_strict_mono_adjacent hz hv hzu huv
    rw [hu0, hv0] at h
    simp only [zero_sub, sub_self, zero_div] at h
    have hn := (div_lt_iff₀ (sub_pos.mpr hzu)).mp h
    nlinarith
  have hin : u < z → z < v → f z < 0 := by
    intro huz hzv
    have h := hf.slope_strict_mono_adjacent hu hv huz hzv
    rw [hu0, hv0] at h
    simp only [zero_sub, sub_zero] at h
    have hn := (div_lt_div_iff₀ (sub_pos.mpr huz) (sub_pos.mpr hzv)).mp h
    nlinarith [sub_pos.mpr huv]
  have hright : v < z → 0 < f z := by
    intro hvz
    have h := hf.slope_strict_mono_adjacent hu hz huv hvz
    rw [hu0, hv0] at h
    simp only [sub_zero, sub_self, zero_div] at h
    have hn := (lt_div_iff₀ (sub_pos.mpr hvz)).mp h
    nlinarith
  exact ⟨hout, hin, hright⟩

/-- Positive derivatives on an interval inside the unit interval give strict
monotonicity when a global derivative formula is available. -/
theorem strictMonoOn_of_pos_on_unit {s : Set ℝ} {f f' : ℝ → ℝ}
    (hs : Convex ℝ s) (hsub : s ⊆ Set.Ioo (0 : ℝ) 1)
    (hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ interior s, 0 < f' x) : StrictMonoOn f s := by
  apply strictMonoOn_of_deriv_pos hs (fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt)
  intro x hx
  rw [(hf x (hsub (interior_subset hx))).deriv]
  exact hpos x hx

/-- Negative derivatives on an interval inside the unit interval give strict
antitonicity when a global derivative formula is available. -/
theorem strictAntiOn_of_neg_on_unit {s : Set ℝ} {f f' : ℝ → ℝ}
    (hs : Convex ℝ s) (hsub : s ⊆ Set.Ioo (0 : ℝ) 1)
    (hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ interior s, f' x < 0) : StrictAntiOn f s := by
  apply strictAntiOn_of_deriv_neg hs (fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt)
  intro x hx
  rw [(hf x (hsub (interior_subset hx))).deriv]
  exact hneg x hx

/-- Three critical points give a minimum, a maximum, and a minimum through
their four derivative signs. -/
theorem exists_heatLevelFirst_signs {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (h3 : HasThreeLevelCriticalPoints U B) :
    ∃ p q r : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 ∧ q ∈ Set.Ioo (0 : ℝ) 1 ∧
      r ∈ Set.Ioo (0 : ℝ) 1 ∧ p < q ∧ q < r ∧
      heatLevelFirst U B p = 0 ∧ heatLevelFirst U B q = 0 ∧ heatLevelFirst U B r = 0 ∧
      (∀ x ∈ Set.Ioo 0 p, heatLevelFirst U B x < 0) ∧
      (∀ x ∈ Set.Ioo p q, 0 < heatLevelFirst U B x) ∧
      (∀ x ∈ Set.Ioo q r, heatLevelFirst U B x < 0) ∧
      (∀ x ∈ Set.Ioo r 1, 0 < heatLevelFirst U B x) := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, hp1, hq1, hr1⟩ := h3
  obtain ⟨u, hu, hu2⟩ := exists_heatLevelSecond_eq_zero_between hp hq hpq hp1 hq1
  obtain ⟨v, hv, hv2⟩ := exists_heatLevelSecond_eq_zero_between hq hr hqr hq1 hr1
  have hc := strictConvexOn_heatLevelSecond U B hU hB
  have huM : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1.trans hu.1, hu.2.trans hq.2⟩
  have hvM : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq.1.trans hv.1, hv.2.trans hr.2⟩
  have hs (z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1) := signs_of_two_zeros hc huM hvM hz
    (hu.2.trans hv.1) hu2 hv2
  have hm : StrictMonoOn (heatLevelFirst U B) (Set.Ioc 0 u) :=
    strictMonoOn_of_pos_on_unit (convex_Ioc 0 u)
      (fun x hx => ⟨hx.1, hx.2.trans_lt (hu.2.trans hq.2)⟩)
      (fun x hx => hasDerivAt_heatLevelSecond U B x hx) (fun x hx => by
        rw [interior_Ioc] at hx
        exact (hs x ⟨hx.1, hx.2.trans huM.2⟩).1 hx.2)
  have ha : StrictAntiOn (heatLevelFirst U B) (Set.Icc u v) :=
    strictAntiOn_of_neg_on_unit (convex_Icc u v)
      (fun x hx => ⟨huM.1.trans_le hx.1, hx.2.trans_lt hvM.2⟩)
      (fun x hx => hasDerivAt_heatLevelSecond U B x hx) (fun x hx => by
        rw [interior_Icc] at hx
        exact (hs x ⟨huM.1.trans_le hx.1.le, hx.2.le.trans_lt hvM.2⟩).2.1 hx.1 hx.2)
  have hn : StrictMonoOn (heatLevelFirst U B) (Set.Ico v 1) :=
    strictMonoOn_of_pos_on_unit (convex_Ico v 1)
      (fun x hx => ⟨hvM.1.trans_le hx.1, hx.2⟩)
      (fun x hx => hasDerivAt_heatLevelSecond U B x hx) (fun x hx => by
        rw [interior_Ico] at hx
        exact (hs x ⟨hvM.1.trans_le hx.1.le, hx.2⟩).2.2 hx.1)
  have hleft (x : ℝ) (hx : x ∈ Set.Ioo 0 p) : heatLevelFirst U B x < 0 := by
    have h := hm ⟨hx.1, (hx.2.trans hu.1).le⟩ ⟨hp.1, hu.1.le⟩ hx.2
    rwa [hp1] at h
  have hmidleft (x : ℝ) (hx : x ∈ Set.Ioo p q) : 0 < heatLevelFirst U B x := by
    by_cases hxu : x < u
    · have h := hm ⟨hp.1, hu.1.le⟩ ⟨hp.1.trans hx.1, hxu.le⟩ hx.1
      rwa [hp1] at h
    · have h := ha ⟨le_of_not_gt hxu, (hx.2.trans hv.1).le⟩ ⟨hu.2.le, hv.1.le⟩ hx.2
      rwa [hq1] at h
  have hmidright (x : ℝ) (hx : x ∈ Set.Ioo q r) : heatLevelFirst U B x < 0 := by
    by_cases hxv : x < v
    · have h := ha ⟨hu.2.le, hv.1.le⟩ ⟨(hu.2.trans hx.1).le, hxv.le⟩ hx.1
      rwa [hq1] at h
    · have h := hn ⟨le_of_not_gt hxv, hx.2.trans hr.2⟩ ⟨hv.2.le, hr.2⟩ hx.2
      rwa [hr1] at h
  have hright (x : ℝ) (hx : x ∈ Set.Ioo r 1) : 0 < heatLevelFirst U B x := by
    have h := hn ⟨hv.2.le, hr.2⟩ ⟨(hv.2.trans hx.1).le, hx.2⟩ hx.1
    rwa [hr1] at h
  exact ⟨p, q, r, hp, hq, hr, hpq, hqr, hp1, hq1, hr1, hleft, hmidleft, hmidright, hright⟩

/-- Three critical points split the heat level into its four strictly
monotone arcs, including the critical endpoints. -/
theorem exists_heatLevel_arcs {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (h3 : HasThreeLevelCriticalPoints U B) :
    ∃ p q r : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 ∧ q ∈ Set.Ioo (0 : ℝ) 1 ∧
      r ∈ Set.Ioo (0 : ℝ) 1 ∧ p < q ∧ q < r ∧
      heatLevelFirst U B p = 0 ∧ heatLevelFirst U B q = 0 ∧ heatLevelFirst U B r = 0 ∧
      StrictAntiOn (heatLevel U B) (Set.Ioc 0 p) ∧
      StrictMonoOn (heatLevel U B) (Set.Icc p q) ∧
      StrictAntiOn (heatLevel U B) (Set.Icc q r) ∧
      StrictMonoOn (heatLevel U B) (Set.Ico r 1) ∧
      (∀ x ∈ Set.Ioo 0 p, heatLevelFirst U B x < 0) ∧
      (∀ x ∈ Set.Ioo p q, 0 < heatLevelFirst U B x) ∧
      (∀ x ∈ Set.Ioo q r, heatLevelFirst U B x < 0) ∧
      (∀ x ∈ Set.Ioo r 1, 0 < heatLevelFirst U B x) := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, hp1, hq1, hr1, hl, hsl, hsr, hrgt⟩ :=
    exists_heatLevelFirst_signs hU hB h3
  have ha : StrictAntiOn (heatLevel U B) (Set.Ioc 0 p) :=
    strictAntiOn_of_neg_on_unit (convex_Ioc 0 p) (fun x hx => ⟨hx.1, hx.2.trans_lt hp.2⟩)
      (fun x hx => hasDerivAt_heatLevelFirst U B x hx) (fun x hx => hl x (by simpa only [interior_Ioc] using hx))
  have hml : StrictMonoOn (heatLevel U B) (Set.Icc p q) :=
    strictMonoOn_of_pos_on_unit (convex_Icc p q) (fun x hx => ⟨hp.1.trans_le hx.1, hx.2.trans_lt hq.2⟩)
      (fun x hx => hasDerivAt_heatLevelFirst U B x hx) (fun x hx => hsl x (by simpa only [interior_Icc] using hx))
  have hmr : StrictAntiOn (heatLevel U B) (Set.Icc q r) :=
    strictAntiOn_of_neg_on_unit (convex_Icc q r) (fun x hx => ⟨hq.1.trans_le hx.1, hx.2.trans_lt hr.2⟩)
      (fun x hx => hasDerivAt_heatLevelFirst U B x hx) (fun x hx => hsr x (by simpa only [interior_Icc] using hx))
  have hrr : StrictMonoOn (heatLevel U B) (Set.Ico r 1) :=
    strictMonoOn_of_pos_on_unit (convex_Ico r 1) (fun x hx => ⟨hr.1.trans_le hx.1, hx.2⟩)
      (fun x hx => hasDerivAt_heatLevelFirst U B x hx) (fun x hx => hrgt x (by simpa only [interior_Ico] using hx))
  exact ⟨p, q, r, hp, hq, hr, hpq, hqr, hp1, hq1, hr1, ha, hml, hmr, hrr, hl, hsl, hsr, hrgt⟩

/-- Arbitrarily high heat-level values occur before every positive point. -/
theorem exists_heatLevel_gt_left {U B p t : ℝ} (hU : 0 < U) (hB : 0 < B)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) : ∃ x ∈ Set.Ioo 0 p, t < heatLevel U B x := by
  let N := |t| + 2
  let x := min (p / 2) (U / N)
  have hN : 0 < N := by dsimp [N]; positivity
  have hx : 0 < x := lt_min (half_pos hp.1) (div_pos hU hN)
  have hxp : x < p := (min_le_left _ _).trans_lt (half_lt_self hp.1)
  have hxM : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx, hxp.trans hp.2⟩
  have hl : x ≤ U / N := min_le_right _ _
  have hnx : N ≤ U / x := by
    rw [le_div_iff₀ hx]
    calc N * x ≤ N * (U / N) := mul_le_mul_of_nonneg_left hl hN.le
      _ = U := mul_div_cancel₀ U hN.ne'
  refine ⟨x, ⟨hx, hxp⟩, ?_⟩
  have ht : t < N - 1 := by dsimp [N]; nlinarith [le_abs_self t]
  exact ht.trans_le (sub_le_sub_right hnx 1) |>.trans (sub_one_lt_heatLevel_left U B hB hxM)

/-- Arbitrarily high heat-level values occur after every point below one. -/
theorem exists_heatLevel_gt_right {U B r t : ℝ} (hU : 0 < U) (hB : 0 < B)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) : ∃ x ∈ Set.Ioo r 1, t < heatLevel U B x := by
  let N := |t| + 2
  let y := min ((1 - r) / 2) (B / N)
  have hN : 0 < N := by dsimp [N]; positivity
  have hy : 0 < y := lt_min (half_pos (sub_pos.mpr hr.2)) (div_pos hB hN)
  have hyr : y < 1 - r := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hr.2))
  have hy1 : y < 1 := hyr.trans (sub_lt_self 1 hr.1)
  have hxM : 1 - y ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hy1, sub_lt_self 1 hy⟩
  have hl : y ≤ B / N := min_le_right _ _
  have hny : N ≤ B / y := by
    rw [le_div_iff₀ hy]
    calc N * y ≤ N * (B / N) := mul_le_mul_of_nonneg_left hl hN.le
      _ = B := mul_div_cancel₀ B hN.ne'
  refine ⟨1 - y, ⟨by simpa only [sub_sub_cancel] using sub_lt_sub_left hyr 1,
    sub_lt_self 1 hy⟩, ?_⟩
  have ht : t < N - 1 := by dsimp [N]; nlinarith [le_abs_self t]
  have hlow : B / (1 - (1 - y)) - 1 < heatLevel U B (1 - y) :=
    sub_one_lt_heatLevel_right U B hU hxM
  simp only [sub_sub_cancel] at hlow
  exact ht.trans_le (sub_le_sub_right hny 1) |>.trans hlow

/-- The first decreasing heat-level arc attains every value above its
critical endpoint. -/
theorem surjOn_heatLevel_leftArc {U B p : ℝ} (hU : 0 < U) (hB : 0 < B)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Set.SurjOn (heatLevel U B) (Set.Ioc 0 p) (Set.Ici (heatLevel U B p)) := by
  intro t ht
  change heatLevel U B p ≤ t at ht
  rcases ht.eq_or_lt with heq | hlt
  · exact ⟨p, ⟨hp.1, le_rfl⟩, heq⟩
  obtain ⟨w, hw, htw⟩ := exists_heatLevel_gt_left hU hB hp (t := t)
  have hmem : Set.Icc w p ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz =>
    ⟨hw.1.trans_le hz.1, hz.2.trans_lt hp.2⟩
  obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc' hw.2.le
    (fun z hz => (hasDerivAt_heatLevelFirst U B z (hmem hz)).continuousAt.continuousWithinAt)
    ⟨hlt.le, htw.le⟩
  exact ⟨x, ⟨hw.1.trans_le hx.1, hx.2⟩, hxt⟩

/-- The last increasing heat-level arc attains every value above its critical
endpoint. -/
theorem surjOn_heatLevel_rightArc {U B r : ℝ} (hU : 0 < U) (hB : 0 < B)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Set.SurjOn (heatLevel U B) (Set.Ico r 1) (Set.Ici (heatLevel U B r)) := by
  intro t ht
  change heatLevel U B r ≤ t at ht
  rcases ht.eq_or_lt with heq | hlt
  · exact ⟨r, ⟨le_rfl, hr.2⟩, heq⟩
  obtain ⟨w, hw, htw⟩ := exists_heatLevel_gt_right hU hB hr (t := t)
  have hmem : Set.Icc r w ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz =>
    ⟨hr.1.trans_le hz.1, hz.2.trans_lt hw.2⟩
  obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc hw.1.le
    (fun z hz => (hasDerivAt_heatLevelFirst U B z (hmem hz)).continuousAt.continuousWithinAt)
    ⟨hlt.le, htw.le⟩
  exact ⟨x, ⟨hx.1, hx.2.trans_lt hw.2⟩, hxt⟩

namespace HeatRootCurve

/-- Every level carried by a root curve has the four roots prescribed by the
curve. -/
theorem hasFourHeatRoots {U B a b : ℝ} (C : HeatRootCurve U B a b)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : HasFourHeatRoots U B t :=
  ⟨fun i => C.root i t, C.root_mem t ht, C.factor t ht⟩

/-- Four roots at one level give a constant root curve on the corresponding
singleton interval. -/
def ofLevel {U B t : ℝ} {x : Fin 4 → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1)
    (hfactor : ∀ z, heatQuartic U B t z = ∏ j, (z - x j)) :
    HeatRootCurve U B t t where
  root i _ := x i
  root_cont _ := continuousOn_const
  root_mem _ _ i := hx i
  root_strict s hs := by
    exact (lt_irrefl t (hs.1.trans hs.2)).elim
  root_diff s hs := by
    exact (lt_irrefl t (hs.1.trans hs.2)).elim
  factor s hs z := by
    have hst : s = t := by
      simpa only [Set.Icc_self, Set.mem_singleton_iff] using hs
    subst s
    exact hfactor z

end HeatRootCurve

/-- Degenerate four-root data determine a complete singleton root curve. -/
def CompleteHeatRootCurve.ofDegenerate {U B t : ℝ} (hU : 0 < U) (hB : 0 < B)
    (h : HasFourHeatRoots U B t) (hd : HasDegenerateLevelPoint U B t) :
    CompleteHeatRootCurve U B t t := by
  let x := Classical.choose h
  have hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := (Classical.choose_spec h).1
  have hfactor : ∀ z, heatQuartic U B t z = ∏ j, (z - x j) := (Classical.choose_spec h).2
  refine { HeatRootCurve.ofLevel hx hfactor with level_iff := fun s => ?_ }
  constructor
  · intro hs
    have hst : s = t := by simpa only [Set.Icc_self, Set.mem_singleton_iff] using hs
    rwa [hst]
  · intro hs
    have hst : s = t := by
      rcases three_critical_or_degenerate hs with h3 | hd3
      · exact (not_degenerate_of_threeCritical hU hB h3 hd).elim
      · exact (degenerate_level_eq hU hB hd hd3).symm
    rw [hst]
    exact Set.left_mem_Icc.mpr le_rfl

end HearingTetrahedra.StrictTie
