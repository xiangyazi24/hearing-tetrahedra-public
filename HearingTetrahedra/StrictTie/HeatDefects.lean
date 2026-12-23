import HearingTetrahedra.CumulativeOrders.NormalsScale
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Heat defects and opposite-edge scale identities

The Crelle equation is written with the normalized area product, the squared area-vector
determinant, and the circumradius in the same units.
-/

noncomputable section

namespace HearingTetrahedra.StrictTie

open HearingTetrahedra CumulativeOrders TetraGram FourFacePaths
open scoped BigOperators

/-- The amount by which the normalized area-product square exceeds the
circumradius term in the Crelle equation. -/
def heatDefect (P D R : ℝ) : ℝ := P ^ 2 - 4 * D * R ^ 2

/-- The Crelle relation between a signed numerator and the heat quantities. -/
def CrelleEquation (P D R Z : ℝ) : Prop :=
  4 * D * R ^ 2 = P ^ 2 - Z ^ 2 / 4

/-- The heat relation forced by a vanishing group numerator. -/
theorem heatDefect_eq_zero_of_crelle_eq_zero {P D R : ℝ}
    (h : CrelleEquation P D R 0) : heatDefect P D R = 0 := by
  unfold heatDefect CrelleEquation at *
  linarith

/-- The quartic whose four unit-interval roots encode a strict-tie shape. -/
def heatQuartic (U B t x : ℝ) : ℝ :=
  x ^ 4 - x ^ 3 + t * x ^ 2 - (t + U - B) * x + U

/-- The derivative of the heat quartic in its root variable. -/
def heatQuarticXDeriv (U B t x : ℝ) : ℝ :=
  4 * x ^ 3 - 3 * x ^ 2 + 2 * t * x - (t + U - B)

/-- The square-root contribution of one normalized area. -/
def areaRadical (x : ℝ) : ℝ := √(x * (1 - x))

/-- The weighted slope of the area radical, equal to `x(1-x)` times its derivative. -/
def areaRadicalSlope (x : ℝ) : ℝ := (1 - 2 * x) * areaRadical x / 2

/-- The product of all differences between one node and the other three nodes. -/
def nodeProduct (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (x i - x j)

/-- The coefficient form of the third divided difference at four distinct nodes. -/
def fourthDividedDifference (g : ℝ → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, g (x i) / nodeProduct x i

/-- Differentiation of the heat quartic in the root variable. -/
theorem hasDerivAt_heatQuartic (U B t x : ℝ) :
    HasDerivAt (heatQuartic U B t) (heatQuarticXDeriv U B t x) x := by
  have h := (((((hasDerivAt_id x).pow 4).sub ((hasDerivAt_id x).pow 3)).add
    ((hasDerivAt_const x t).mul ((hasDerivAt_id x).pow 2))).sub
    (((hasDerivAt_const x t).add_const U).sub_const B |>.mul (hasDerivAt_id x))).add_const U
  have h' : HasDerivAt _ (heatQuarticXDeriv U B t x) x := h.congr_deriv (by
    simp only [heatQuarticXDeriv, id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub,
      zero_mul, mul_one, zero_add]
    ring)
  change HasDerivAt (fun y : ℝ => y ^ 4 - y ^ 3 + t * y ^ 2 - (t + U - B) * y + U)
    (heatQuarticXDeriv U B t x) x
  exact h'

/-- At a simple root, the quartic's derivative is the corresponding product
of node differences. -/
theorem heatQuarticXDeriv_eq_nodeProduct {U B t : ℝ} {x : Fin 4 → ℝ}
    (hfac : ∀ z, heatQuartic U B t z = ∏ j, (z - x j)) (i : Fin 4) :
    heatQuarticXDeriv U B t (x i) = nodeProduct x i := by
  have hp := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin 4)))
    (f := fun j (z : ℝ) => z - x j) (f' := fun _ => (1 : ℝ))
    (x := x i) (fun j _ => (hasDerivAt_id (x i)).sub_const (x j))
  have heq : heatQuartic U B t = fun z => ∏ j, (z - x j) := funext hfac
  have hp' : HasDerivAt _ (nodeProduct x i) (x i) := hp.congr_deriv (by
    simp only [smul_eq_mul, mul_one]
    apply Finset.sum_eq_single i
    · intro j hj hji
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩)
      exact sub_self (x i)
    · simp)
  have hfactor : HasDerivAt (heatQuartic U B t) (nodeProduct x i) (x i) := by
    rw [heq]
    exact hp'
  exact (hasDerivAt_heatQuartic U B t (x i)).unique hfactor

/-- A simple strictly ordered quadruple has nonzero node products. -/
theorem nodeProduct_ne_zero {x : Fin 4 → ℝ} (hx : StrictMono x) (i : Fin 4) :
    nodeProduct x i ≠ 0 := by
  unfold nodeProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (hx.injective.ne (Finset.mem_erase.mp hj).1.symm)

/-- The square-root area function on the open unit interval. -/
theorem hasDerivAt_areaRadical {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt areaRadical (areaRadicalSlope x / (x * (1 - x))) x := by
  have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hpoly : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * x) x :=
    ((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).congr_deriv (by
      simp only [Pi.sub_apply, id_eq]
      ring)
  have hs := hpoly.sqrt hp.ne'
  have hs' : HasDerivAt _ (areaRadicalSlope x / (x * (1 - x))) x := hs.congr_deriv (by
    simp only [areaRadical, areaRadicalSlope]
    field_simp [hp.ne', Real.sqrt_ne_zero'.mpr hp]
    rw [Real.sq_sqrt hp.le, mul_div_cancel_right₀ _ hp.ne'])
  change HasDerivAt (fun y : ℝ => √(y * (1 - y))) (areaRadicalSlope x / (x * (1 - x))) x
  exact hs'

/-- Derivatives of four differentiable simple roots of the heat quartic. -/
theorem root_derivative_of_hasDerivAt {U B t : ℝ} {χ : Fin 4 → ℝ → ℝ} {χ' : Fin 4 → ℝ}
    (hχ : ∀ i, HasDerivAt (χ i) (χ' i) t)
    (hfac : ∀ᶠ s in nhds t, ∀ z, heatQuartic U B s z = ∏ j, (z - χ j s))
    (hx : StrictMono fun i => χ i t) (i : Fin 4) :
    χ' i = χ i t * (1 - χ i t) / heatQuarticXDeriv U B t (χ i t) := by
  have hfac0 : ∀ z, heatQuartic U B t z = ∏ j, (z - χ j t) :=
    Filter.Eventually.self_of_nhds hfac
  have hcomp := ((((hχ i).pow 4).sub ((hχ i).pow 3)).add
    ((hasDerivAt_id t).mul ((hχ i).pow 2))).sub
    ((((hasDerivAt_id t).add_const U).sub_const B).mul (hχ i)) |>.add_const U
  have hcomp' : HasDerivAt (fun s => heatQuartic U B s (χ i s))
      (χ i t ^ 2 - χ i t + heatQuarticXDeriv U B t (χ i t) * χ' i) t := by
    have h' : HasDerivAt _ (χ i t ^ 2 - χ i t +
        heatQuarticXDeriv U B t (χ i t) * χ' i) t := hcomp.congr_deriv (by
      simp only [heatQuarticXDeriv, id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, one_mul]
      ring)
    change HasDerivAt (fun s => heatQuartic U B s (χ i s))
      (χ i t ^ 2 - χ i t + heatQuarticXDeriv U B t (χ i t) * χ' i) t
    exact h'
  have hconst : HasDerivAt (fun s => heatQuartic U B s (χ i s)) 0 t := by
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hfac] with s hs
    rw [hs]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact sub_self (χ i s)
  have heq := hcomp'.unique hconst
  have hne : heatQuarticXDeriv U B t (χ i t) ≠ 0 := by
    rw [heatQuarticXDeriv_eq_nodeProduct hfac0]
    exact nodeProduct_ne_zero hx i
  apply (eq_div_iff hne).mpr
  nlinarith

/-- Along four simple differentiable roots, the derivative of the sum of area
radicals is the third divided difference of the weighted slope. -/
theorem hasDerivAt_sum_areaRadical {U B t : ℝ} {χ : Fin 4 → ℝ → ℝ} {χ' : Fin 4 → ℝ}
    (hχ : ∀ i, HasDerivAt (χ i) (χ' i) t)
    (hfac : ∀ᶠ s in nhds t, ∀ z, heatQuartic U B s z = ∏ j, (z - χ j s))
    (hmem : ∀ i, χ i t ∈ Set.Ioo 0 1) (hx : StrictMono fun i => χ i t) :
    HasDerivAt (fun s => ∑ i, areaRadical (χ i s))
      (fourthDividedDifference areaRadicalSlope (fun i => χ i t)) t := by
  have hfac0 : ∀ z, heatQuartic U B t z = ∏ j, (z - χ j t) :=
    Filter.Eventually.self_of_nhds hfac
  have hd (i : Fin 4) : HasDerivAt (fun s => areaRadical (χ i s))
      (areaRadicalSlope (χ i t) / nodeProduct (fun i => χ i t) i) t := by
    have hi := (hasDerivAt_areaRadical (hmem i)).comp t (hχ i)
    apply hi.congr_deriv
    rw [root_derivative_of_hasDerivAt hχ hfac hx i,
      heatQuarticXDeriv_eq_nodeProduct hfac0]
    have hxi : χ i t * (1 - χ i t) ≠ 0 :=
      mul_ne_zero (hmem i).1.ne' (sub_ne_zero.mpr (hmem i).2.ne')
    have hn := nodeProduct_ne_zero hx i
    field_simp [hxi, hn]
    calc
      _ = areaRadicalSlope (χ i t) * ((χ i t * (1 - χ i t)) / (χ i t * (1 - χ i t))) := by ring
      _ = _ := by rw [div_self hxi, mul_one]
  simpa only [fourthDividedDifference] using
    HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) (fun i _ => hd i)

/-- The second elementary symmetric polynomial of four real weights. -/
def secondElementary (x : Fin 4 → ℝ) : ℝ :=
  x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3

/-- Four unit-sum weights factor the heat quartic with their normalized
products and second elementary symmetric polynomial. -/
theorem heatQuartic_factorization {U B t : ℝ} {x : Fin 4 → ℝ}
    (hsum : ∑ i, x i = 1) (hU : U = ∏ i, x i) (hB : B = ∏ i, (1 - x i))
    (ht : t = secondElementary x) (z : ℝ) :
    heatQuartic U B t z = ∏ i, (z - x i) := by
  rw [hU, hB, ht, Fin.sum_univ_four] at *
  simp only [heatQuartic, secondElementary, Fin.prod_univ_four]
  linear_combination z * (z ^ 2 - 1) * hsum

end HearingTetrahedra.StrictTie
