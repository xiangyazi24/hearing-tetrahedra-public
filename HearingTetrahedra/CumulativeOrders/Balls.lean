import HearingTetrahedra.TetraGram.Geometry
import Mathlib.Tactic.Module

/-!
# Enclosing balls for paired cumulative orders

The comparisons of a diameter and of a triangle with the leading sphere are explicit hypotheses
about minimum enclosing balls.
-/

noncomputable section

namespace HearingTetrahedra.CumulativeOrders

open TetraGram
open scoped RealInnerProductSpace BigOperators

/-- A closed ball contains all members of a finite vertex family. -/
def Encloses {ι : Type*} (P : ι → Point) (O : Point) (r : ℝ) : Prop :=
  ∀ i, ‖P i - O‖ ≤ r

/-- The finite vertex family has minimum enclosing radius `r`, attained
at some center. -/
def MinimumRadius {ι : Type*} (P : ι → Point) (r : ℝ) : Prop :=
  (∃ O, Encloses P O r) ∧ ∀ O s, Encloses P O s → r ≤ s

/-- A center is the weighted mean of the vertices with all weights positive,
and all vertices are on the enclosing sphere. -/
def PositiveBall {n : ℕ} (P : Fin n → Point) (O : Point) (r : ℝ) : Prop :=
  (∀ i, ‖P i - O‖ = r) ∧ ∃ w : Fin n → ℝ,
    (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ ∑ i, w i • P i = O

/-- The three unoriented orders of cumulative points for the balanced
normals `X, Z-X, -Y, Y-Z`. The first two share `0, X, Z`. -/
def cumulativeOrders (Z X Y : Point) : Fin 3 → Fin 4 → Point :=
  ![![0, X, Z, Y], ![0, X, Z, Z - Y], ![0, X, X - Y, Z - Y]]

/-- The comparison for a split diameter includes both intermediate vertices in the closed
midpoint ball. -/
def FourDiameterComparison : Prop :=
  ∀ (Z X Y : Point) (r : ℝ), ‖Z‖ = 1 →
    AffineIndependent ℝ (![0, X, Z, Y] : Fin 4 → Point) →
    ‖X - (1 / 2 : ℝ) • Z‖ ≤ 1 / 2 → ‖Y - (1 / 2 : ℝ) • Z‖ ≤ 1 / 2 →
    MinimumRadius (cumulativeOrders Z X Y 2) r → r < 1 / 2

/-- The comparison for a triangle of three positive center weights applies whenever both extra
vertices are in that triangle's minimum ball. -/
def FourTriangleComparison : Prop :=
  ∀ (Z X Y O : Point) (r R : ℝ),
    AffineIndependent ℝ (![0, X, Z, Y] : Fin 4 → Point) →
    PositiveBall (![0, X, Z] : Fin 3 → Point) O r →
    ‖Y - O‖ ≤ r → ‖(Z - Y) - O‖ ≤ r →
    MinimumRadius (cumulativeOrders Z X Y 2) R → R < r

/-- The radius of an attained minimum enclosing ball is unique. -/
theorem MinimumRadius.unique {ι : Type*} {P : ι → Point} {r s : ℝ}
    (hr : MinimumRadius P r) (hs : MinimumRadius P s) : r = s := by
  obtain ⟨O, hO⟩ := hr.1
  obtain ⟨C, hC⟩ := hs.1
  exact le_antisymm (hr.2 C s hC) (hs.2 O r hO)

/-- A nonnegative set of sphere weights certifies a minimum ball for
any family containing the weighted vertices. -/
theorem minimumRadius_of_sphere_weights {m n : ℕ} (P : Fin n → Point)
    (O : Point) {r : ℝ} (hf : Encloses P O r) (f : Fin m → Fin n)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1)
    (hO : ∑ i, w i • P (f i) = O) (hb : ∀ i, ‖P (f i) - O‖ = r) (hn : 0 < n) :
    MinimumRadius P r := by
  refine ⟨⟨O, hf⟩, fun C s hC => ?_⟩
  have hs₀ := (norm_nonneg _).trans (hC ⟨0, hn⟩)
  have hvar (A : Point) :
      ∑ i, w i * ‖P (f i) - A‖ ^ 2 = ∑ i, w i * ‖P (f i)‖ ^ 2 +
        ‖A‖ ^ 2 - 2 * ⟪O, A⟫ := by
    have ht (i : Fin m) : w i * ‖P (f i) - A‖ ^ 2 = w i * ‖P (f i)‖ ^ 2 +
        w i * ‖A‖ ^ 2 - 2 * ⟪w i • P (f i), A⟫ := by
      rw [norm_sub_sq_real, real_inner_smul_left]
      ring
    simp only [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← sum_inner, hO]
    rw [← Finset.sum_mul, hs, one_mul]
  have heO : ∑ i, w i * ‖P (f i) - O‖ ^ 2 = r ^ 2 := by
    simp only [hb, ← Finset.sum_mul, hs, one_mul]
  have heC : ∑ i, w i * ‖P (f i) - C‖ ^ 2 ≤ s ^ 2 := by
    calc
      _ ≤ ∑ i, w i * s ^ 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC (f i)) 2) (hw i)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  have hvarO := hvar O
  have hvarC := hvar C
  have hd := norm_sub_sq_real O C
  rw [real_inner_self_eq_norm_sq] at hvarO
  exact le_of_not_gt fun h =>
    (by nlinarith only [hvarO, hvarC, heO, heC, hd, sq_nonneg ‖O - C‖,
      mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hs₀ h) hs₀)] : False)

/-- A containing ball through the endpoints of a unit diameter is minimal. -/
theorem minimumRadius_diameter {Y X Z : Point} (hZ : ‖Z‖ = 1)
    (hX : ‖X - (1 / 2 : ℝ) • Z‖ ≤ 1 / 2) (hY : ‖Y - (1 / 2 : ℝ) • Z‖ ≤ 1 / 2) :
    MinimumRadius (![0, X, Z, Y] : Fin 4 → Point) (1 / 2) := by
  have hleft : ‖(0 : Point) - (1 / 2 : ℝ) • Z‖ = 1 / 2 := by
    rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hZ]
    norm_num
  have hright : ‖Z - (1 / 2 : ℝ) • Z‖ = 1 / 2 := by
    rw [show Z - (1 / 2 : ℝ) • Z = (1 / 2 : ℝ) • Z by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hZ]
    norm_num
  refine ⟨⟨(1 / 2 : ℝ) • Z, ?_⟩, fun C r hr => ?_⟩
  · intro i
    fin_cases i
    · exact hleft.le
    · exact hX
    · exact hright.le
    · exact hY
  · have h := norm_sub_le (Z - C) (0 - C)
    rw [sub_sub_sub_cancel_right, sub_zero, hZ] at h
    have h₀ : ‖(0 : Point) - C‖ ≤ r := hr 0
    have h₂ : ‖Z - C‖ ≤ r := hr 2
    linarith only [h, h₀, h₂]

/-- Having a common positive triangle as sphere support gives the minimum
radius of the four-point order. -/
theorem minimumRadius_positive_triangle {Z X Y O : Point} {r : ℝ}
    (h : PositiveBall (![0, X, Z] : Fin 3 → Point) O r) (hY : ‖Y - O‖ ≤ r) :
    MinimumRadius (![0, X, Z, Y] : Fin 4 → Point) r := by
  obtain ⟨hb, w, hw, hs, hO⟩ := h
  let f (i : Fin 3) : Fin 4 := i.castSucc
  have hf (i : Fin 3) : (![0, X, Z, Y] : Fin 4 → Point) (f i) = ![0, X, Z] i := by
    fin_cases i <;> rfl
  refine minimumRadius_of_sphere_weights _ O ?_ f w (fun i => (hw i).le) hs ?_ ?_ (by decide)
  · intro j
    fin_cases j
    · exact (hb 0).le
    · exact (hb 1).le
    · exact (hb 2).le
    · exact hY
  · simpa only [hf] using hO
  · simpa only [hf] using hb

end HearingTetrahedra.CumulativeOrders
