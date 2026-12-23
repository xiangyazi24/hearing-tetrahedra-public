import HearingTetrahedra.BridgeLaw.Loops
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Starting points of a loop that stays in a simplex

For a simplex with barycentric coordinates `λ_i` and slopes `a_i = -∇ λ_i`, a
translated finite loop stays in the interior exactly when each coordinate of its
starting point exceeds the maximum of the projection of the loop to `a_i`.  These
starting points form a homothetic simplex.  Its volume is a power of one minus
the sum of the projected maxima.
-/

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal Pointwise

namespace HearingTetrahedra.BridgeLaw

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The open simplex spanned by an affine basis. -/
def openSimplex (b : AffineBasis ι ℝ V) : Set V := interior (convexHull ℝ (range b))

/-- The negative gradient of a barycentric coordinate, as a functional. -/
def slope (b : AffineBasis ι ℝ V) (i : ι) : V →ₗ[ℝ] ℝ := -(b.coord i).linear

/-- The largest projection of a finite family of points to one slope. -/
def faceMax (b : AffineBasis ι ℝ V) {n : ℕ} (z : Fin n → V) (i : ι) : ℝ :=
  ⨆ j, slope b i (z j)

/-- The sum of the projected maxima over all faces. -/
def totalMax (b : AffineBasis ι ℝ V) {n : ℕ} (z : Fin n → V) : ℝ := ∑ i, faceMax b z i

omit [Fintype ι] in
/-- A barycentric coordinate decreases along its slope. -/
theorem coord_add (b : AffineBasis ι ℝ V) (i : ι) (x z : V) :
    b.coord i (x + z) = b.coord i x - slope b i z := by
  rw [add_comm x z, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, slope,
    LinearMap.neg_apply, sub_neg_eq_add, add_comm]

/-- The open simplex consists of the points with positive coordinates. -/
theorem mem_openSimplex (b : AffineBasis ι ℝ V) (x : V) :
    x ∈ openSimplex b ↔ ∀ i, 0 < b.coord i x := by
  rw [openSimplex, b.interior_convexHull, mem_ofPred_eq]

/-- A translated finite family stays in the open simplex exactly when every
coordinate exceeds the corresponding projected maximum. -/
theorem survivors_openSimplex (b : AffineBasis ι ℝ V) {n : ℕ} (hn : n ≠ 0) (z : Fin n → V) :
    survivors (openSimplex b) z = {x | ∀ i, faceMax b z i < b.coord i x} := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  ext x
  simp only [survivors, mem_openSimplex, mem_ofPred_eq, coord_add, sub_pos]
  rw [forall_comm]
  refine forall_congr' fun i => ⟨fun h => ?_, fun h j => ?_⟩
  · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => slope b i (z j))
    rw [faceMax, ← hj]
    exact h j
  · exact (le_ciSup (finite_range fun j => slope b i (z j)).bddAbove j).trans_lt h

/-- Coordinates under a homothety composed with a weighted translation. -/
theorem coord_weighted (b : AffineBasis ι ℝ V) (c : ι → ℝ) (y : V) (i : ι) :
    b.coord i (∑ k, c k • b k + (1 - ∑ k, c k) • y) =
      c i + (1 - ∑ k, c k) * b.coord i y := by
  have hw : ∑ k, (c k + (1 - ∑ l, c l) * b.coord k y) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_coord_apply_eq_one]
    ring
  have hy : ∑ k, c k • b k + (1 - ∑ k, c k) • y =
      ∑ k, (c k + (1 - ∑ l, c l) * b.coord k y) • b k := by
    conv_lhs => rw [← b.linear_combination_coord_eq_self y]
    simp_rw [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
  rw [hy, ← Finset.univ.affineCombination_eq_linear_combination b _ hw,
    b.coord_apply_combination_of_mem (Finset.mem_univ i) hw]

/-- The projected maxima scale with a nonnegative dilation of the loop. -/
theorem totalMax_smul (b : AffineBasis ι ℝ V) {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (z : Fin n → V) :
    totalMax b (fun j => r • z j) = r * totalMax b z := by
  simp_rw [totalMax, faceMax, map_smul, smul_eq_mul, ← Real.mul_iSup_of_nonneg hr,
    Finset.mul_sum]

/-- If the family contains the origin then every projected maximum is nonnegative. -/
theorem totalMax_nonneg (b : AffineBasis ι ℝ V) {n : ℕ} {z : Fin n → V} {j : Fin n}
    (hj : z j = 0) : 0 ≤ totalMax b z := by
  refine Finset.sum_nonneg fun i _ => ?_
  have h := le_ciSup (finite_range fun j => slope b i (z j)).bddAbove j
  rwa [hj, map_zero] at h

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The points whose coordinates exceed prescribed levels form a simplex scaled
by one minus the sum of the levels. -/
theorem volume_coord_gt [Nontrivial V] (b : AffineBasis ι ℝ V) (c : ι → ℝ) :
    volume {x | ∀ i, c i < b.coord i x} =
      ENNReal.ofReal (max (1 - ∑ i, c i) 0 ^ finrank ℝ V) * volume (openSimplex b) := by
  have hd : finrank ℝ V ≠ 0 := finrank_pos.ne'
  have : Nonempty ι := b.nonempty
  rcases le_or_gt (1 - ∑ i, c i) 0 with h | h
  · have he : {x | ∀ i, c i < b.coord i x} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hx i
      rw [b.sum_coord_apply_eq_one] at this
      linarith
    rw [he, measure_empty, max_eq_right h, zero_pow hd, ENNReal.ofReal_zero, zero_mul]
  · have hs : {x | ∀ i, c i < b.coord i x} =
        (fun x => -(∑ k, c k • b k) + x) ⁻¹' ((1 - ∑ i, c i) • openSimplex b) := by
      ext x
      rw [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ h.ne', mem_openSimplex, mem_ofPred_eq]
      refine forall_congr' fun i => ?_
      have hx : x = ∑ k, c k • b k + (1 - ∑ k, c k) •
          ((1 - ∑ k, c k)⁻¹ • (-(∑ k, c k • b k) + x)) := by
        rw [smul_inv_smul₀ h.ne', add_neg_cancel_left]
      conv_lhs => rw [hx, coord_weighted]
      rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left h]
    rw [hs, measure_preimage_add, Measure.addHaar_smul, max_eq_left h.le,
      abs_of_nonneg (by positivity)]

/-- The volume of starting points for which a translated finite loop stays in
an open simplex. -/
theorem volume_survivors_openSimplex [Nontrivial V] (b : AffineBasis ι ℝ V) {n : ℕ}
    (hn : n ≠ 0) (z : Fin n → V) :
    volume (survivors (openSimplex b) z) =
      ENNReal.ofReal (max (1 - totalMax b z) 0 ^ finrank ℝ V) * volume (openSimplex b) := by
  rw [survivors_openSimplex b hn, volume_coord_gt, totalMax]

/-- The sum of projected maxima is a measurable function of the family. -/
@[fun_prop]
theorem measurable_totalMax (b : AffineBasis ι ℝ V) {n : ℕ} :
    Measurable (totalMax b (n := n)) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.iSup fun j => ?_
  exact (slope b i).continuous_of_finiteDimensional.measurable.comp (measurable_pi_apply j)

omit [Fintype ι] [FiniteDimensional ℝ V] in
/-- The open simplex is measurable. -/
theorem measurableSet_openSimplex (b : AffineBasis ι ℝ V) : MeasurableSet (openSimplex b) :=
  isOpen_interior.measurableSet

end HearingTetrahedra.BridgeLaw
