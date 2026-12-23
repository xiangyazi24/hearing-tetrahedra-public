import HearingTetrahedra.BridgeLaw.PiSlices
import HearingTetrahedra.BridgeLaw.SimplexCut
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The volume of a Euclidean simplex

Slicing gives the volume of the standard corner simplex.  A nondegenerate simplex
in Euclidean space is its image under an affine map, so its volume is the absolute
determinant of the edge vectors at one vertex divided by a factorial.
-/

noncomputable section

open MeasureTheory Module Set WithLp
open scoped ENNReal

namespace HearingTetrahedra.BridgeLaw

/-- Points with positive coordinates of total size less than `s`. -/
def corner (n : ℕ) (s : ℝ) : Set (Fin n → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < s}

/-- The corner simplex is measurable. -/
theorem measurableSet_corner (n : ℕ) (s : ℝ) : MeasurableSet (corner n s) := by
  have h : corner n s = (⋂ i, {x | 0 < x i}) ∩ {x | ∑ i, x i < s} := by
    ext x
    simp [corner]
  rw [h]
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (measurableSet_lt (by fun_prop) measurable_const)

/-- A corner simplex of nonpositive size is empty. -/
theorem corner_eq_empty (n : ℕ) {s : ℝ} (hs : s ≤ 0) : corner n s = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  exact (hs.trans (Finset.sum_nonneg fun i _ => (hx.1 i).le)).not_gt hx.2

/-- The slice of a corner simplex over its first coordinate. -/
theorem cons_mem_corner {n : ℕ} (s y : ℝ) (x : Fin n → ℝ) :
    (Fin.cons y x : Fin (n + 1) → ℝ) ∈ corner (n + 1) s ↔ 0 < y ∧ x ∈ corner n (s - y) := by
  simp only [corner, mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ, lt_sub_iff_add_lt']
  tauto

/-- The volume of the corner simplex. -/
theorem volume_corner : ∀ (n : ℕ) {s : ℝ}, 0 < s →
    volume (corner n s) = ENNReal.ofReal (s ^ n / n.factorial) := by
  intro n
  induction n with
  | zero =>
      intro s hs
      have h : corner 0 s = univ := by
        ext x
        simp [corner, hs]
      rw [h, volume_pi, Measure.pi_univ]
      simp
  | succ n ih =>
      intro s hs
      have hS := measurableSet_corner (n + 1) s
      rw [← lintegral_indicator_one hS, volume_pi,
        lintegral_pi_cons (volume : Measure ℝ) (measurable_one.indicator hS)]
      have hin (y : ℝ) : ∫⁻ x : Fin n → ℝ, (corner (n + 1) s).indicator 1 (Fin.cons y x)
            ∂Measure.pi (fun _ => volume) =
          (Ioo 0 s).indicator (fun y => ENNReal.ofReal ((s - y) ^ n / n.factorial)) y := by
        have he (x : Fin n → ℝ) : (corner (n + 1) s).indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞)
            (Fin.cons y x) = {x | 0 < y ∧ x ∈ corner n (s - y)}.indicator 1 x := by
          by_cases h : 0 < y ∧ x ∈ corner n (s - y)
          · rw [indicator_of_mem ((cons_mem_corner s y x).mpr h),
              indicator_of_mem (show x ∈ {x | 0 < y ∧ x ∈ corner n (s - y)} from h)]
            rfl
          · rw [indicator_of_notMem (mt (cons_mem_corner s y x).mp h),
              indicator_of_notMem (show x ∉ {x | 0 < y ∧ x ∈ corner n (s - y)} from h)]
        rw [lintegral_congr he]
        rcases le_or_gt y 0 with hy | hy
        · have h0 : {x | 0 < y ∧ x ∈ corner n (s - y)} = ∅ := by
            ext x
            simp [hy.not_gt]
          rw [h0, indicator_of_notMem (by simp [hy.not_gt])]
          simp
        · have h0 : {x | 0 < y ∧ x ∈ corner n (s - y)} = corner n (s - y) := by
            ext x
            simp [hy]
          rw [h0, lintegral_indicator_one (measurableSet_corner n _), ← volume_pi]
          rcases lt_or_ge y s with h | h
          · rw [ih (sub_pos.mpr h), indicator_of_mem (show y ∈ Ioo 0 s from ⟨hy, h⟩)]
          · rw [corner_eq_empty n (by linarith), measure_empty,
              indicator_of_notMem (show y ∉ Ioo 0 s from fun hh => h.not_gt hh.2)]
      have hint : ∫ y in (0 : ℝ)..s, (s - y) ^ n / n.factorial =
          s ^ (n + 1) / (n + 1).factorial := by
        rw [intervalIntegral.integral_div,
          intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ n) s, integral_pow, sub_self,
          sub_zero, zero_pow (Nat.succ_ne_zero n), sub_zero, div_div, Nat.factorial_succ]
        push_cast
        rfl
      simp_rw [hin]
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le hs.le, hint]
      · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun y hy => ?_)
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr hy.2) n) (Nat.cast_nonneg _)

/-- The matrix whose columns are the edge vectors at the first vertex. -/
def edgeMatrix {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => v j.succ i - v 0 i

/-- The open simplex is the affine image of the corner simplex of size one. -/
theorem mem_openSimplex_iff_edge {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d))) (y : Fin d → ℝ) :
    toLp 2 y ∈ openSimplex b ↔
      ∃ x ∈ corner d 1, ofLp (b 0) + (edgeMatrix b).toLin' x = y := by
  have hmul (x : Fin d → ℝ) : toLp 2 (ofLp (b 0) + (edgeMatrix b).toLin' x) =
      ∑ k, (Fin.cons (1 - ∑ i, x i) x : Fin (d + 1) → ℝ) k • b k := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ext i
    simp only [PiLp.add_apply, Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      edgeMatrix, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, one_mul, Finset.sum_mul]
    simp_rw [mul_comm]
    ring
  have hone (x : Fin d → ℝ) :
      ∑ k, (Fin.cons (1 - ∑ i, x i) x : Fin (d + 1) → ℝ) k = 1 := by
    rw [Fin.sum_univ_succ]
    simp
  have hcoord (x : Fin d → ℝ) (k : Fin (d + 1)) :
      b.coord k (toLp 2 (ofLp (b 0) + (edgeMatrix b).toLin' x)) =
        (Fin.cons (1 - ∑ i, x i) x : Fin (d + 1) → ℝ) k := by
    rw [hmul, ← Finset.univ.affineCombination_eq_linear_combination b _ (hone x),
      b.coord_apply_combination_of_mem (Finset.mem_univ k) (hone x)]
  rw [mem_openSimplex]
  constructor
  · intro h
    let x : Fin d → ℝ := fun i => b.coord i.succ (toLp 2 y)
    have hs : b.coord 0 (toLp 2 y) = 1 - ∑ i, x i := by
      have := b.sum_coord_apply_eq_one (toLp 2 y)
      rw [Fin.sum_univ_succ] at this
      linarith
    refine ⟨x, ⟨fun i => h i.succ, ?_⟩, ?_⟩
    · have := h 0
      rw [hs] at this
      linarith
    · have he : toLp 2 (ofLp (b 0) + (edgeMatrix b).toLin' x) = toLp 2 y := by
        refine b.ext_elem fun k => ?_
        rw [hcoord]
        refine Fin.cases ?_ (fun i => ?_) k
        · rw [Fin.cons_zero, hs]
        · rw [Fin.cons_succ]
      exact congrArg ofLp he
  · rintro ⟨x, hx, rfl⟩ k
    rw [hcoord]
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [Fin.cons_zero]
      linarith [hx.2]
    · rw [Fin.cons_succ]
      exact hx.1 i

/-- The volume of a nondegenerate Euclidean simplex. -/
theorem volume_openSimplex {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d))) :
    volume.real (openSimplex b) = |(edgeMatrix b).det| / d.factorial := by
  have h1 := (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_openSimplex b).nullMeasurableSet
  have h2 : toLp 2 ⁻¹' openSimplex b =
      (fun y => -ofLp (b 0) + y) ⁻¹' ((edgeMatrix b).toLin' '' corner d 1) := by
    ext y
    rw [mem_preimage, mem_openSimplex_iff_edge, mem_preimage, mem_image]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    rw [eq_neg_add_iff_add_eq]
  rw [h2, measure_preimage_add, Measure.addHaar_image_linearMap, LinearMap.det_toLin',
    volume_corner d one_pos, one_pow, ← ENNReal.ofReal_mul (abs_nonneg _)] at h1
  rw [measureReal_def, ← h1, ENNReal.toReal_ofReal (by positivity), mul_one_div]

end HearingTetrahedra.BridgeLaw
