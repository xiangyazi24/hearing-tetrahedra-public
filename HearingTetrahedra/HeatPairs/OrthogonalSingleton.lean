import HearingTetrahedra.HeatPairs.Radius
import HearingTetrahedra.AreaNormals.CrelleRelation
import HearingTetrahedra.StrictTie.OutwardGram
import HearingTetrahedra.ContactTypes.FaceDiameters
import HearingTetrahedra.ActiveRow.Geometry
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inversion on the all-zero singleton sector

For an all-zero singleton diameter, the three complementary area vectors are pairwise
orthogonal.  Their lengths are the positive roots of the cubic whose coefficients are determined
by volume, surface area, and the cumulative radius. This reconstructs the Gram matrix.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram CumulativeOrders ContactTypes WithLp
open scoped BigOperators RealInnerProductSpace

/-- The second elementary symmetric function of three real numbers. -/
def triplePairSum (a : Fin 3 → ℝ) : ℝ :=
  a 0 * a 1 + a 0 * a 2 + a 1 * a 2

/-- Three numbers are determined as a multiset by their three elementary
symmetric functions. -/
theorem triple_multiset_eq_of_symmetric {a b : Fin 3 → ℝ}
    (hs : ∑ i, a i = ∑ i, b i) (hp : triplePairSum a = triplePairSum b)
    (hprod : ∏ i, a i = ∏ i, b i) :
    (List.ofFn a : Multiset ℝ) = (List.ofFn b : Multiset ℝ) := by
  have cubic (x : Fin 3 → ℝ) :
      (((List.ofFn x : List ℝ) : Multiset ℝ).map (fun y => Polynomial.X - Polynomial.C y)).prod =
        Polynomial.X ^ 3 - Polynomial.C (∑ i, x i) * Polynomial.X ^ 2 +
          Polynomial.C (triplePairSum x) * Polynomial.X - Polynomial.C (∏ i, x i) := by
    change ((x 0 ::ₘ x 1 ::ₘ x 2 ::ₘ 0).map
      (fun y => Polynomial.X - Polynomial.C y)).prod = _
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
      Multiset.prod_zero, Fin.sum_univ_three, Fin.prod_univ_three, triplePairSum,
      map_add, map_mul]
    ring
  rw [← Polynomial.roots_multiset_prod_X_sub_C (List.ofFn a : Multiset ℝ),
    ← Polynomial.roots_multiset_prod_X_sub_C (List.ofFn b : Multiset ℝ),
    cubic, cubic, hs, hp, hprod]

/-- Sorting equal triple multisets gives pointwise equal ordered triples. -/
theorem sorted_triple_eq {a b : Fin 3 → ℝ}
    (h : (List.ofFn a : Multiset ℝ) = (List.ofFn b : Multiset ℝ)) :
    a ∘ Tuple.sort a = b ∘ Tuple.sort b := by
  have hp := ((Tuple.sort a).ofFn_comp_perm a).trans
    ((Multiset.coe_eq_coe.mp h).trans ((Tuple.sort b).ofFn_comp_perm b).symm)
  exact List.ofFn_injective (hp.eq_of_pairwise'
    (Tuple.monotone_sort a).sortedLE_ofFn.pairwise
    (Tuple.monotone_sort b).sortedLE_ofFn.pairwise)

/-- Equal elementary symmetric data give a permutation of three entries. -/
theorem triple_perm_of_symmetric {a b : Fin 3 → ℝ}
    (hs : ∑ i, a i = ∑ i, b i) (hp : triplePairSum a = triplePairSum b)
    (hprod : ∏ i, a i = ∏ i, b i) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ i, a i = b (τ i) := by
  have h := sorted_triple_eq (triple_multiset_eq_of_symmetric hs hp hprod)
  let τ := (Tuple.sort a).symm.trans (Tuple.sort b)
  refine ⟨τ, fun i => ?_⟩
  have hi := congrFun h ((Tuple.sort a).symm i)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, τ, Equiv.trans_apply] using hi

/-- The positive face numerals are successors of the three small indices. -/
theorem face_one_eq : (1 : Face) = (0 : Fin 3).succ := by decide
/-- The positive face numerals are successors of the three small indices. -/
theorem face_two_eq : (2 : Face) = (1 : Fin 3).succ := by decide
/-- The positive face numerals are successors of the three small indices. -/
theorem face_three_eq : (3 : Face) = (2 : Fin 3).succ := by decide

/-- Extend a permutation of the three nonzero faces while fixing face zero. -/
def extendFace (τ : Equiv.Perm (Fin 3)) : Equiv.Perm Face :=
  (finSuccEquiv 3).trans ((Equiv.optionCongr τ).trans (finSuccEquiv 3).symm)

/-- The extended face permutation fixes zero. -/
@[simp] theorem extendFace_zero (τ : Equiv.Perm (Fin 3)) : extendFace τ 0 = 0 := by
  simp [extendFace]

/-- The extended face permutation acts as the given permutation on successors. -/
@[simp] theorem extendFace_succ (τ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    extendFace τ i.succ = (τ i).succ := by
  simp [extendFace]

/-- The Gram matrix of one long vector and three pairwise orthogonal short
vectors.  The long-to-short entries are minus the squared short lengths. -/
def orthogonalGram (d : ℝ) (a : Fin 3 → ℝ) : Face → Face → ℝ :=
  ![![d ^ 2, -a 0 ^ 2, -a 1 ^ 2, -a 2 ^ 2],
    ![-a 0 ^ 2, a 0 ^ 2, 0, 0],
    ![-a 1 ^ 2, 0, a 1 ^ 2, 0],
    ![-a 2 ^ 2, 0, 0, a 2 ^ 2]]

/-- Evaluation of the extended permutation at face one. -/
@[simp] theorem extendFace_one (τ : Equiv.Perm (Fin 3)) : extendFace τ 1 = (τ 0).succ := by
  rw [face_one_eq, extendFace_succ]

/-- Evaluation of the extended permutation at face two. -/
@[simp] theorem extendFace_two (τ : Equiv.Perm (Fin 3)) : extendFace τ 2 = (τ 1).succ := by
  rw [face_two_eq, extendFace_succ]

/-- Evaluation of the extended permutation at face three. -/
@[simp] theorem extendFace_three (τ : Equiv.Perm (Fin 3)) : extendFace τ 3 = (τ 2).succ := by
  rw [face_three_eq, extendFace_succ]

/-- The long diagonal entry of the orthogonal scalar Gram. -/
@[simp] theorem orthogonalGram_zero_zero (d : ℝ) (a : Fin 3 → ℝ) :
    orthogonalGram d a 0 0 = d ^ 2 := rfl

/-- A long-to-short entry of the orthogonal scalar Gram. -/
@[simp] theorem orthogonalGram_zero_succ (d : ℝ) (a : Fin 3 → ℝ) (j : Fin 3) :
    orthogonalGram d a 0 j.succ = -a j ^ 2 := by
  fin_cases j
  · simp [orthogonalGram]
  · simp [orthogonalGram]
  · simp [orthogonalGram]

/-- A short-to-long entry of the orthogonal scalar Gram. -/
@[simp] theorem orthogonalGram_succ_zero (d : ℝ) (a : Fin 3 → ℝ) (i : Fin 3) :
    orthogonalGram d a i.succ 0 = -a i ^ 2 := by
  fin_cases i
  · simp [orthogonalGram]
  · simp [orthogonalGram]
  · simp [orthogonalGram]

/-- The small block of the orthogonal scalar Gram is diagonal. -/
@[simp] theorem orthogonalGram_succ_succ (d : ℝ) (a : Fin 3 → ℝ) (i j : Fin 3) :
    orthogonalGram d a i.succ j.succ = if i = j then a i ^ 2 else 0 := by
  fin_cases i <;> fin_cases j
  · simp [orthogonalGram]
  · simp [orthogonalGram]
  · simp [orthogonalGram]
  · simp [orthogonalGram]
  · simp [orthogonalGram]
  · simp [orthogonalGram]
  · simp [orthogonalGram]
  · simp [orthogonalGram]
  · simp [orthogonalGram]

/-- The scalar orthogonal Gram matrices agree after the corresponding face
permutation. -/
theorem orthogonalGram_match {d e : ℝ} {a b : Fin 3 → ℝ}
    (τ : Equiv.Perm (Fin 3)) (hd : d = e) (ha : ∀ i, a i = b (τ i)) (k l : Face) :
    orthogonalGram d a k l = orthogonalGram e b (extendFace τ k) (extendFace τ l) := by
  refine Fin.cases ?_ (fun i => ?_) k
  · refine Fin.cases ?_ (fun j => ?_) l
    · simp [hd]
    · simp [ha]
  · refine Fin.cases ?_ (fun j => ?_) l
    · simp [ha]
    · by_cases hij : i = j
      · subst j
        simp [ha]
      · have hτ : τ i ≠ τ j := τ.injective.ne hij
        simp [hij, hτ]

/-- The identities for the area vectors of a tetrahedron of type `single true`. -/
structure OrthogonalChart (v : Face → Point) (σ : Equiv.Perm Face) : Prop where
  /-- The singleton diameter is twice the common cumulative radius. -/
  radius : rawMaximum v = faceArea v (σ 0) / 2
  /-- The singleton excesses give the long-to-short inner products. -/
  long_small : ∀ i : Fin 3,
    inner ℝ (steps v (σ 0)) (steps v (σ i.succ)) = -(faceArea v (σ i.succ)) ^ 2
  /-- The three complementary area vectors are pairwise orthogonal. -/
  small_orthogonal : ∀ i j : Fin 3, i ≠ j →
    inner ℝ (steps v (σ i.succ)) (steps v (σ j.succ)) = 0
  /-- The long squared length is the sum of the three short squared lengths. -/
  long_sq : faceArea v (σ 0) ^ 2 = ∑ i : Fin 3, faceArea v (σ i.succ) ^ 2
  /-- The determinant gives the product of the three short lengths. -/
  small_prod : ∏ i : Fin 3, faceArea v (σ i.succ) = 9 * volume v ^ 2 / 2

/-- A row equal to an adjacent singleton row has the midpoint radius under the
two closed midpoint guards. -/
theorem adjacent_radius_of_row {p : Face → Point} {a b c : Point} (g : Row p)
    (hp : p = adjacentRow a b c) (hb : excess a b ≤ 0) (hc : excess a c ≤ 0) :
    g.radius = ‖a‖ / 2 := by
  subst p
  exact (adjacent_fields g hb hc).1

/-- If every chart-local row has radius `R`, every stored cumulative certificate
has radius `R`. -/
theorem chart_radii_eq {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ σ) k))
    {R : ℝ} (hg : ∀ k, (g k).radius = R) (j : Fin 3) : (certificate v j).radius = R := by
  classical
  obtain ⟨π, H⟩ := chart_fields v hv σ g
  obtain ⟨k, rfl⟩ := π.surjective j
  exact (H k).choose_spec.1.symm.trans (hg k)

/-- Equal radii on a transported chart give the physical cumulative radius. -/
theorem cumulativeRadius_of_chart {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ σ) k))
    {R : ℝ} (hg : ∀ k, (g k).radius = R) :
    rawMaximum v = R := by
  have hc := chart_radii_eq hv σ g hg
  unfold rawMaximum
  rw [hc 0, hc 1, hc 2]
  simp only [max_self]

/-- Every row of the singleton incidence array has the singleton midpoint
radius when all three midpoint excesses are nonpositive. -/
theorem incident_radius {u : Face → Point} (g : ∀ k, Row (cumulativeOrdersOfSteps u k))
    (hu : u 0 + u 1 + u 2 + u 3 = 0)
    (h₁ : excess (u 0) (u 1) ≤ 0) (h₂ : excess (u 0) (u 2) ≤ 0)
    (h₃ : excess (u 0) (u 3) ≤ 0) (k : Fin 3) : (g k).radius = ‖u 0‖ / 2 := by
  have hlast : u 3 = -(u 0 + u 1 + u 2) := eq_neg_of_add_eq_zero_right hu
  fin_cases k
  · exact adjacent_radius_of_row (g 0) rfl h₁ h₂
  · apply adjacent_radius_of_row (g 1) _ h₁ h₃
    funext j
    fin_cases j <;>
      simp [cumulativeOrdersOfSteps, cumulativeOrders, adjacentRow, Matrix.cons_val, hlast]
  · apply adjacent_radius_of_row (g 2) _ h₂ h₃
    funext j
    fin_cases j <;>
      simp [cumulativeOrdersOfSteps, cumulativeOrders, adjacentRow, Matrix.cons_val, hlast]

/-- All three independently optimized singleton rows have the singleton
midpoint radius, so the stored maximum has that same value. -/
theorem cumulativeRadius_of_singleton {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face)
    (hn : ∀ i : Fin 3, excess (steps v (σ 0)) (steps v (σ i.succ)) ≤ 0) :
    rawMaximum v = ‖steps v (σ 0)‖ / 2 := by
  classical
  let u := steps v ∘ σ
  let g : ∀ k, Row (cumulativeOrdersOfSteps u k) :=
    fun k => Classical.choice (row_exists _)
  have hu : u 0 + u 1 + u 2 + u 3 = 0 := relabel_balance v σ
  have hn' (i : Fin 3) : excess (u 0) (u i.succ) ≤ 0 := hn i
  have gr := incident_radius g hu (hn' 0) (hn' 1) (hn' 2)
  exact cumulativeRadius_of_chart hv σ g gr

/-- The all-zero singleton type supplies its orthogonal area chart. -/
theorem orthogonalChart_of_singleton {v : Face → Point} (hv : AffineIndependent ℝ v)
    (h : Single v true) : ∃ σ : Equiv.Perm Face, OrthogonalChart v σ := by
  obtain ⟨σ, hn, h₁, h₂, h₃all⟩ := h
  have h₃ : excess (steps v (σ 0)) (steps v (σ 3)) = 0 := h₃all.mpr rfl
  let a := steps v (σ 0)
  let b := steps v (σ 1)
  let c := steps v (σ 2)
  let d := steps v (σ 3)
  have hb : a + b + c + d = 0 := relabel_balance v σ
  have hd : d = -(a + b + c) := eq_neg_of_add_eq_zero_right hb
  have hab : inner ℝ a b = -‖b‖ ^ 2 := by
    change ‖b‖ ^ 2 + inner ℝ a b = 0 at h₁
    linarith
  have hac : inner ℝ a c = -‖c‖ ^ 2 := by
    change ‖c‖ ^ 2 + inner ℝ a c = 0 at h₂
    linarith
  have hbc : inner ℝ b c = 0 := by
    change ‖d‖ ^ 2 + inner ℝ a d = 0 at h₃
    rw [hd, norm_neg, norm_add_sq_real, norm_add_sq_real, inner_add_left] at h₃
    simp only [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq] at h₃
    nlinarith
  have hD : ‖d‖ ^ 2 = ‖a‖ ^ 2 - ‖b‖ ^ 2 - ‖c‖ ^ 2 := by
    rw [hd, norm_neg, norm_add_sq_real, norm_add_sq_real, inner_add_left]
    nlinarith
  have hbd : inner ℝ b d = 0 := by
    rw [hd]
    simp only [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq]
    rw [← real_inner_comm b a]
    nlinarith
  have hcd : inner ℝ c d = 0 := by
    rw [hd]
    simp only [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq]
    rw [← real_inner_comm c a, ← real_inner_comm c b]
    nlinarith
  have hr : rawMaximum v = ‖a‖ / 2 :=
    cumulativeRadius_of_singleton hv σ hn
  have hnorm : ‖a‖ ^ 2 = ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 := by linarith
  have hdet := ActiveRow.Geometry.outward_det_abs v (i := σ 1) (j := σ 2) (k := σ 3)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  have hminor := AreaNormals.CrelleRelation.point_minors b c d
  rw [hbc, hbd, hcd] at hminor
  have hm : AreaNormals.CrelleRelation.minors (‖b‖ ^ 2) (‖c‖ ^ 2) (‖d‖ ^ 2) 0 0 0 =
      (‖b‖ * ‖c‖ * ‖d‖) ^ 2 := by
    unfold AreaNormals.CrelleRelation.minors
    ring
  rw [hm] at hminor
  have hprod_sq : (9 * volume v ^ 2 / 2) ^ 2 = (‖b‖ * ‖c‖ * ‖d‖) ^ 2 := by
    rw [← hdet, sq_abs]
    exact hminor.symm
  have hprod : ‖b‖ * ‖c‖ * ‖d‖ = 9 * volume v ^ 2 / 2 :=
    (pow_left_inj₀ (by positivity) (by positivity) (show 2 ≠ 0 by decide)).mp hprod_sq.symm
  refine ⟨σ, ?_⟩
  have harea (i : Face) : ‖steps v (σ i)‖ = faceArea v (σ i) :=
    StrictTie.Outward.outward_norm v (σ i)
  have hnorm' : faceArea v (σ 0) ^ 2 = faceArea v (σ 1) ^ 2 +
      faceArea v (σ 2) ^ 2 + faceArea v (σ 3) ^ 2 := by
    simpa only [a, b, c, d, harea] using hnorm
  rw [harea] at hr
  rw [harea, harea, harea] at hprod
  have had : inner ℝ a d = -‖d‖ ^ 2 := by
    change ‖d‖ ^ 2 + inner ℝ a d = 0 at h₃
    linarith
  have hbc' : inner ℝ c b = 0 := (real_inner_comm c b).symm.trans hbc
  have hbd' : inner ℝ d b = 0 := (real_inner_comm d b).symm.trans hbd
  have hcd' : inner ℝ d c = 0 := (real_inner_comm d c).symm.trans hcd
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [a, b, harea] using hab
    · simpa [a, c, harea] using hac
    · simpa [a, d, harea] using had
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | simpa [b, c, d] using hbc
      | simpa [b, c, d] using hbd
      | simpa [b, c, d] using hcd
      | simpa [b, c, d] using hbc'
      | simpa [b, c, d] using hbd'
      | simpa [b, c, d] using hcd'
  · simpa only [Fin.sum_univ_three, ← face_one_eq, ← face_two_eq, ← face_three_eq] using hnorm'
  · simpa only [Fin.prod_univ_three, ← face_one_eq, ← face_two_eq, ← face_three_eq] using hprod

/-- In the orthogonal chart, every outward Gram entry has the scalar formula
 determined by the four face areas. -/
theorem OrthogonalChart.gram {v : Face → Point} {σ : Equiv.Perm Face}
    (C : OrthogonalChart v σ) (k l : Face) :
    inner ℝ (steps v (σ k)) (steps v (σ l)) =
      orthogonalGram (faceArea v (σ 0)) (fun i => faceArea v (σ i.succ)) k l := by
  have hn (i : Face) : inner ℝ (steps v (σ i)) (steps v (σ i)) = faceArea v (σ i) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, steps, StrictTie.Outward.outward_norm]
  have h01 : inner ℝ (steps v (σ 0)) (steps v (σ 1)) = -faceArea v (σ 1) ^ 2 := by
    simpa only [← face_one_eq] using C.long_small 0
  have h02 : inner ℝ (steps v (σ 0)) (steps v (σ 2)) = -faceArea v (σ 2) ^ 2 := by
    simpa only [← face_two_eq] using C.long_small 1
  have h03 : inner ℝ (steps v (σ 0)) (steps v (σ 3)) = -faceArea v (σ 3) ^ 2 := by
    simpa only [← face_three_eq] using C.long_small 2
  have h10 : inner ℝ (steps v (σ 1)) (steps v (σ 0)) = -faceArea v (σ 1) ^ 2 := by
    rw [← real_inner_comm (steps v (σ 1)) (steps v (σ 0))]
    exact h01
  have h20 : inner ℝ (steps v (σ 2)) (steps v (σ 0)) = -faceArea v (σ 2) ^ 2 := by
    rw [← real_inner_comm (steps v (σ 2)) (steps v (σ 0))]
    exact h02
  have h30 : inner ℝ (steps v (σ 3)) (steps v (σ 0)) = -faceArea v (σ 3) ^ 2 := by
    rw [← real_inner_comm (steps v (σ 3)) (steps v (σ 0))]
    exact h03
  have h12 : inner ℝ (steps v (σ 1)) (steps v (σ 2)) = 0 := by
    simpa only [← face_one_eq, ← face_two_eq] using C.small_orthogonal 0 1 (by decide)
  have h13 : inner ℝ (steps v (σ 1)) (steps v (σ 3)) = 0 := by
    simpa only [← face_one_eq, ← face_three_eq] using C.small_orthogonal 0 2 (by decide)
  have h23 : inner ℝ (steps v (σ 2)) (steps v (σ 3)) = 0 := by
    simpa only [← face_two_eq, ← face_three_eq] using C.small_orthogonal 1 2 (by decide)
  have h21 : inner ℝ (steps v (σ 2)) (steps v (σ 1)) = 0 := by
    rw [← real_inner_comm (steps v (σ 2)) (steps v (σ 1))]
    exact h12
  have h31 : inner ℝ (steps v (σ 3)) (steps v (σ 1)) = 0 := by
    rw [← real_inner_comm (steps v (σ 3)) (steps v (σ 1))]
    exact h13
  have h32 : inner ℝ (steps v (σ 3)) (steps v (σ 2)) = 0 := by
    rw [← real_inner_comm (steps v (σ 3)) (steps v (σ 2))]
    exact h23
  fin_cases k <;> fin_cases l <;> simp only [orthogonalGram] <;>
    first
    | apply hn
    | exact h01 | exact h02 | exact h03 | exact h10 | exact h20 | exact h30
    | exact h12 | exact h13 | exact h23 | exact h21 | exact h31 | exact h32

/-- The three small areas are the total area minus the singleton diameter. -/
theorem small_area_sum (v : Face → Point) (σ : Equiv.Perm Face) :
    (∑ i : Fin 3, faceArea v (σ i.succ)) = surfaceArea v - faceArea v (σ 0) := by
  have h := Equiv.sum_comp σ (faceArea v)
  rw [surfaceArea, ← h]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, face_one_eq, face_two_eq, face_three_eq]
  ring

/-- Common volume, surface area, and cumulative radius recover the outward area Gram of two
all-zero singleton tetrahedra. -/
theorem orthogonalSingleton_gram {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) (hvO : Single v true) (hwO : Single w true)
    (hV : volume v = volume w) (hS : surfaceArea v = surfaceArea w)
    (hR : rawMaximum v = rawMaximum w) :
    ∃ ρ : Equiv.Perm Face, ∀ i j,
      inner ℝ (steps v i) (steps v j) = inner ℝ (steps w (ρ i)) (steps w (ρ j)) := by
  obtain ⟨σ, C⟩ := orthogonalChart_of_singleton hv hvO
  obtain ⟨τ, D⟩ := orthogonalChart_of_singleton hw hwO
  have hd : faceArea v (σ 0) = faceArea w (τ 0) := by
    have h₁ := C.radius
    have h₂ := D.radius
    rw [hR] at h₁
    have hp₁ := faceArea_pos v hv (σ 0)
    have hp₂ := faceArea_pos w hw (τ 0)
    nlinarith
  have hsum : (∑ i : Fin 3, faceArea v (σ i.succ)) =
      ∑ i : Fin 3, faceArea w (τ i.succ) := by
    rw [small_area_sum, small_area_sum, hS, hd]
  have hpair : triplePairSum (fun i => faceArea v (σ i.succ)) =
      triplePairSum (fun i => faceArea w (τ i.succ)) := by
    have h₁ := C.long_sq
    have h₂ := D.long_sq
    rw [hd] at h₁
    have hsq : (∑ i : Fin 3, faceArea v (σ i.succ)) ^ 2 =
        (∑ i : Fin 3, faceArea w (τ i.succ)) ^ 2 := by rw [hsum]
    simp only [Fin.sum_univ_three, triplePairSum] at h₁ h₂ hsq ⊢
    nlinarith
  have hprod : (∏ i : Fin 3, faceArea v (σ i.succ)) =
      ∏ i : Fin 3, faceArea w (τ i.succ) := by rw [C.small_prod, D.small_prod, hV]
  obtain ⟨ρ, hρ⟩ := triple_perm_of_symmetric hsum hpair hprod
  refine ⟨σ.symm.trans ((extendFace ρ).trans τ), fun i j => ?_⟩
  change inner ℝ (steps v i) (steps v j) =
    inner ℝ (steps w (τ (extendFace ρ (σ.symm i))))
      (steps w (τ (extendFace ρ (σ.symm j))))
  calc
    inner ℝ (steps v i) (steps v j) =
        orthogonalGram (faceArea v (σ 0)) (fun k => faceArea v (σ k.succ))
          (σ.symm i) (σ.symm j) := by
      simpa using C.gram (σ.symm i) (σ.symm j)
    _ = orthogonalGram (faceArea w (τ 0)) (fun k => faceArea w (τ k.succ))
        (extendFace ρ (σ.symm i)) (extendFace ρ (σ.symm j)) :=
      orthogonalGram_match ρ hd hρ (σ.symm i) (σ.symm j)
    _ = inner ℝ (steps w (τ (extendFace ρ (σ.symm i))))
        (steps w (τ (extendFace ρ (σ.symm j)))) := (D.gram _ _).symm

end HearingTetrahedra.HeatPairs
