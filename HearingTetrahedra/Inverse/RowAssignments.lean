import HearingTetrahedra.Inverse.PhysicalAssignment
import HearingTetrahedra.Inverse.FrozenGeometry
import HearingTetrahedra.Inverse.SecondKeyGeometry
import HearingTetrahedra.Inverse.RowSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Assignments of rows with a common key

Two rows with a common key have the same assignment of paired area sums or the exchanged one.
For noncongruent tetrahedra the assignment is exchanged across the shapes, so all copies on one
side have the same assignment and the same frozen value.
-/

noncomputable section

namespace HearingTetrahedra.Inverse

open Matrix WithLp TetraGram AreaNormals ActiveRow GermReading Comparison
open Rigidity
open scoped BigOperators

/-- Mirror paired sum of a physical row. -/
def rowMirrorSum {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) : ℝ := rowArea P 2 + rowArea P 3
/-- Active paired sum of a physical row. -/
def rowActiveSum {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) : ℝ := rowArea P 0 + rowArea P 1

/-- A common key gives the same sum and product of the two paired sums. -/
theorem paired_sum_product {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (Q : PhysicalRow z hz L hL)
    (hkey : P.row.key = Q.row.key) (hP0 : normalizedAreaProduct v = normalizedAreaProduct z)
    (hV : volume v = volume z) (hS : surfaceArea v = surfaceArea z)
    (hP0γ : 0 < rowMirrorAngle P) (hPγ : rowMirrorAngle P ≤ Real.pi / 2)
    (hQ0γ : 0 < rowMirrorAngle Q) (hQγ : rowMirrorAngle Q ≤ Real.pi / 2) :
    rowMirrorSum P + rowActiveSum P = rowMirrorSum Q + rowActiveSum Q ∧
      rowMirrorSum P * rowActiveSum P = rowMirrorSum Q * rowActiveSum Q := by
  have hsurface := rowSurface_eq_of_common P Q rfl hV hS
  have hcos := row_mirror_cos_eq_of_common_key P Q hkey hP0γ hPγ hQ0γ hQγ
  have hprod := rowAreaProduct_eq_of_common P Q rfl hP0
  have hP := row_one_one_product_sum P
  have hQ := row_one_one_product_sum Q
  dsimp only at hP hQ
  rw [hprod, hcos, hkey] at hP
  dsimp [rowSurface] at hsurface
  have hsurface' : rowArea P 2 + rowArea P 3 + (rowArea P 0 + rowArea P 1) =
      rowArea Q 2 + rowArea Q 3 + (rowArea Q 0 + rowArea Q 1) := by
    linear_combination hsurface
  rw [hsurface'] at hP
  have hsquare := hP.trans hQ.symm
  have hmP : 0 < rowMirrorSum P := add_pos (rowArea_pos P 2) (rowArea_pos P 3)
  have haP : 0 < rowActiveSum P := add_pos (rowArea_pos P 0) (rowArea_pos P 1)
  have hmQ : 0 < rowMirrorSum Q := add_pos (rowArea_pos Q 2) (rowArea_pos Q 3)
  have haQ : 0 < rowActiveSum Q := add_pos (rowArea_pos Q 0) (rowArea_pos Q 1)
  have hpP : 0 < rowMirrorSum P * rowActiveSum P + P.row.key.Q ^ 2 := by
    have hp := mul_pos hmP haP
    have hq := P.row.key.Qpos
    nlinarith
  have hpQ : 0 < rowMirrorSum Q * rowActiveSum Q + Q.row.key.Q ^ 2 := by
    have hp := mul_pos hmQ haQ
    have hq := Q.row.key.Qpos
    nlinarith
  rw [hkey] at hpP
  have hsquare' : (rowMirrorSum P * rowActiveSum P + Q.row.key.Q ^ 2) ^ 2 =
      (rowMirrorSum Q * rowActiveSum Q + Q.row.key.Q ^ 2) ^ 2 := hsquare
  have hroot := PairedGram.positive_root_eq _ _ hpP hpQ hsquare'
  refine ⟨?_, ?_⟩
  · dsimp [rowSurface, rowMirrorSum, rowActiveSum] at hsurface ⊢
    linear_combination hsurface
  · exact add_right_cancel hroot

/-- Two rows with a common key have either the same assignment or the
exchanged assignment. -/
theorem paired_sum_product_direct_or_swap {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (Q : PhysicalRow z hz L hL)
    (hkey : P.row.key = Q.row.key) (hP0 : normalizedAreaProduct v = normalizedAreaProduct z)
    (hV : volume v = volume z) (hS : surfaceArea v = surfaceArea z)
    (hP0γ : 0 < rowMirrorAngle P) (hPγ : rowMirrorAngle P ≤ Real.pi / 2)
    (hQ0γ : 0 < rowMirrorAngle Q) (hQγ : rowMirrorAngle Q ≤ Real.pi / 2) :
    (rowMirrorSum P = rowMirrorSum Q ∧ rowActiveSum P = rowActiveSum Q) ∨
      (rowMirrorSum P = rowActiveSum Q ∧ rowActiveSum P = rowMirrorSum Q) := by
  obtain ⟨hs, hp⟩ := paired_sum_product P Q hkey hP0 hV hS hP0γ hPγ hQ0γ hQγ
  exact PairedGram.same_sum_product _ _ _ _ hs hp

/-- Under noncongruence, cross-shape assignments are exchanged. -/
theorem cross_assignment_swap {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (Q : PhysicalRow z hz L hL)
    (hnc : ¬∃ e : Point ≃ᵢ Point,
      e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range z))
    (hkey : P.row.key = Q.row.key) (hP0 : normalizedAreaProduct v = normalizedAreaProduct z)
    (hV : volume v = volume z) (hS : surfaceArea v = surfaceArea z)
    (hE : heatEdge v = heatEdge z)
    (hP0γ : 0 < rowMirrorAngle P) (hPγ : rowMirrorAngle P ≤ Real.pi / 2)
    (hQ0γ : 0 < rowMirrorAngle Q) (hQγ : rowMirrorAngle Q ≤ Real.pi / 2) :
    rowMirrorSum P = rowActiveSum Q ∧ rowActiveSum P = rowMirrorSum Q := by
  rcases paired_sum_product_direct_or_swap P Q hkey hP0 hV hS hP0γ hPγ hQ0γ hQγ with h | h
  · exfalso
    apply hnc
    exact physical_assignment_congruent_any_order P Q hkey rfl hV hS hE hP0γ hPγ hQ0γ hQγ h.2 h.1
  · exact h

/-- If one shape has two assignments, the other shape supplies a matching
one.  Hence noncongruence makes all copies on one side agree. -/
theorem same_side_assignment {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z}
    {L : ℝ} {hL : 0 < L} (P R : PhysicalRow v hv L hL) (Q : PhysicalRow z hz L hL)
    (hnc : ¬∃ e : Point ≃ᵢ Point,
      e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range z))
    (hkey : P.row.key = R.row.key) (hkeyQ : P.row.key = Q.row.key)
    (hP0 : normalizedAreaProduct v = normalizedAreaProduct z)
    (hV : volume v = volume z) (hS : surfaceArea v = surfaceArea z)
    (hE : heatEdge v = heatEdge z)
    (hP0γ : 0 < rowMirrorAngle P) (hPγ : rowMirrorAngle P ≤ Real.pi / 2)
    (hR0γ : 0 < rowMirrorAngle R) (hRγ : rowMirrorAngle R ≤ Real.pi / 2)
    (hQ0γ : 0 < rowMirrorAngle Q) (hQγ : rowMirrorAngle Q ≤ Real.pi / 2) :
    rowMirrorSum P = rowMirrorSum R ∧ rowActiveSum P = rowActiveSum R := by
  have hkeyR : R.row.key = Q.row.key := hkey.symm.trans hkeyQ
  have hPQ := cross_assignment_swap P Q hnc hkeyQ hP0 hV hS hE hP0γ hPγ hQ0γ hQγ
  have hRQ := cross_assignment_swap R Q hnc hkeyR hP0 hV hS hE hR0γ hRγ hQ0γ hQγ
  have hself : normalizedAreaProduct v = normalizedAreaProduct v := rfl
  have hVV : volume v = volume v := rfl
  have hSS : surfaceArea v = surfaceArea v := rfl
  rcases paired_sum_product_direct_or_swap P R hkey hself hVV hSS hP0γ hPγ hR0γ hRγ with h | h
  · exact h
  · exfalso
    apply hnc
    apply physical_assignment_congruent_any_order R Q hkeyR rfl hV hS hE hR0γ hRγ hQ0γ hQγ
    · dsimp [rowActiveSum, rowMirrorSum] at h hPQ ⊢
      linarith
    · dsimp [rowActiveSum, rowMirrorSum] at h hPQ ⊢
      linarith

/-- All copies on one side have the same four paired areas and frozen value. -/
theorem same_side_frozen {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z}
    {L : ℝ} {hL : 0 < L} (P R : PhysicalRow v hv L hL) (Q : PhysicalRow z hz L hL)
    (hnc : ¬∃ e : Point ≃ᵢ Point,
      e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range z))
    (hkey : P.row.key = R.row.key) (hkeyQ : P.row.key = Q.row.key)
    (hP0 : normalizedAreaProduct v = normalizedAreaProduct z)
    (hV : volume v = volume z) (hS : surfaceArea v = surfaceArea z)
    (hE : heatEdge v = heatEdge z)
    (hP0γ : 0 < rowMirrorAngle P) (hPγ : rowMirrorAngle P ≤ Real.pi / 2)
    (hR0γ : 0 < rowMirrorAngle R) (hRγ : rowMirrorAngle R ≤ Real.pi / 2)
    (hQ0γ : 0 < rowMirrorAngle Q) (hQγ : rowMirrorAngle Q ≤ Real.pi / 2)
    (hPφ : 0 ≤ areaFrozenAngle v L hL P.ρ P.row.key)
    (hRφ : 0 ≤ areaFrozenAngle v L hL R.ρ R.row.key) :
    P.row.fixed.value = R.row.fixed.value := by
  have h := same_side_assignment P R Q hnc hkey hkeyQ hP0 hV hS hE
    hP0γ hPγ hR0γ hRγ hQ0γ hQγ
  have hactive : rowArea P 0 + rowArea P 1 = rowArea R 0 + rowArea R 1 := h.2
  have hA := row_active_pair_product P
  have hA' := row_active_pair_product R
  rw [hkey, hactive] at hA
  have hpA : rowArea P 0 * rowArea P 1 = rowArea R 0 * rowArea R 1 := by
    have hc : 1 + Real.cos R.row.key.angle ≠ 0 := by
      have hp := active_factor_pos R.row.key
      nlinarith only [hp]
    have hp := mul_right_cancel₀ hc (hA.symm.trans hA')
    nlinarith only [hp]
  have ha := Comparison.ordered_pair (row_active_sorted P) (row_active_sorted R) hactive hpA
  exact row_frozen_value_eq_of_areas P R hkey ha.1 ha.2 hPφ hRφ

/-- Congruence of convex hulls is symmetric. -/
theorem congruent_convexHull_symm {v z : Face → Point}
    (h : ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range z)) :
    ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (Set.range z) = convexHull ℝ (Set.range v) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [← he, Set.image_image]
  simp

end HearingTetrahedra.Inverse
