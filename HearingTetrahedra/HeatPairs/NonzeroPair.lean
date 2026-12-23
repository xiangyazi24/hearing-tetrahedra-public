import HearingTetrahedra.PairedAreas.PairedGram
import HearingTetrahedra.HeatPairs.HullGram
import HearingTetrahedra.HeatPairs.ZeroPair

/-!
# Inversion on the nonzero-defect partition sector

A saturated complementary partition splits the four outward area vectors into two orthogonal
pairs whose common resultant is the diameter.  The diameter, the surface area, and the product
of the four face areas determine the two unordered pairs of areas.  The heat edge coefficient
then excludes the remaining transverse reflection.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram CumulativeOrders ContactTypes WithLp
open scoped BigOperators RealInnerProductSpace

/-- The area identities common to both kinds of saturated partition. -/
structure PairData (v : Face → Point) (σ : Equiv.Perm Face) : Prop where
  /-- The diameter is twice the raw cumulative radius. -/
  radius : rawMaximum v = ‖steps v (σ 0) + steps v (σ 1)‖ / 2
  /-- The first complementary pair is orthogonal. -/
  within_first : ⟪steps v (σ 0), steps v (σ 1)⟫ = 0
  /-- The second complementary pair is orthogonal. -/
  within_second : ⟪steps v (σ 2), steps v (σ 3)⟫ = 0
  /-- The diameter is the hypotenuse of the first pair. -/
  diameter_first : ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 =
    faceArea v (σ 0) ^ 2 + faceArea v (σ 1) ^ 2
  /-- The diameter is the hypotenuse of the second pair. -/
  diameter_second : ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 =
    faceArea v (σ 2) ^ 2 + faceArea v (σ 3) ^ 2

/-- Every saturated complementary partition supplies its two orthogonal pairs. -/
theorem pairData_of_pair {v : Face → Point} (hv : AffineIndependent ℝ v)
    {zero : Bool} (h : Pair v zero) : ∃ σ : Equiv.Perm Face, PairData v σ := by
  obtain ⟨σ, hx, hy, _⟩ := h
  have hb : steps v (σ 0) + steps v (σ 1) + steps v (σ 2) + steps v (σ 3) = 0 :=
    relabel_balance v σ
  obtain ⟨hab, hcd, _⟩ := saturated_pair_formula _ _ _ _ hb hx hy
  have harea (i : Face) : ‖steps v (σ i)‖ = faceArea v (σ i) := StrictTie.Outward.outward_norm v (σ i)
  refine ⟨σ, cumulativeRadius_of_pair hv σ hx hy, hab, hcd, ?_, ?_⟩
  · rw [norm_add_sq_real, hab, harea, harea]
    ring
  · have hZ : steps v (σ 0) + steps v (σ 1) = -(steps v (σ 2) + steps v (σ 3)) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← hb]
      abel
    rw [hZ, norm_neg, norm_add_sq_real, hcd, harea, harea]
    ring

/-- The diameter of a nondegenerate partition is positive. -/
theorem PairData.diameter_pos {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (C : PairData v σ) : 0 < ‖steps v (σ 0) + steps v (σ 1)‖ := by
  have hp := pow_pos (faceArea_pos v hv (σ 0)) 2
  have hq := pow_pos (faceArea_pos v hv (σ 1)) 2
  have h := C.diameter_first
  rw [norm_pos_iff]
  intro h0
  rw [h0, norm_zero] at h
  linarith

/-- Common diameter, area sum, and area product match the four areas so that
the first pair is carried to one of the two pairs. -/
theorem paired_areas_match {t : ℝ} {A B : Face → ℝ} (ht : 0 < t)
    (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
    (h₁ : t ^ 2 = A 0 ^ 2 + A 1 ^ 2) (h₂ : t ^ 2 = A 2 ^ 2 + A 3 ^ 2)
    (h₃ : t ^ 2 = B 0 ^ 2 + B 1 ^ 2) (h₄ : t ^ 2 = B 2 ^ 2 + B 3 ^ 2)
    (hprod : A 0 * A 1 * A 2 * A 3 = B 0 * B 1 * B 2 * B 3)
    (hsum : A 0 + A 1 + A 2 + A 3 = B 0 + B 1 + B 2 + B 3)
    {G : Face → Face → ℝ} (h01 : G 0 1 = 0) (h10 : G 1 0 = 0) (h23 : G 2 3 = 0)
    (h32 : G 3 2 = 0) :
    ∃ κ : Equiv.Perm Face, (∀ i, A i = B (κ i)) ∧ G (κ 0) (κ 1) = 0 := by
  rcases pair_products_match ht (hA 0) (hA 1) (hA 2) (hA 3) (hB 0) (hB 1) (hB 2) (hB 3)
    h₁ h₂ h₃ h₄ hprod hsum with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · have hs : A 0 + A 1 = B 0 + B 1 := by
      rw [pair_sum_sqrt (hA 0) (hA 1) h₁, pair_sum_sqrt (hB 0) (hB 1) h₃, hp]
    have hr : A 2 + A 3 = B 2 + B 3 := by
      rw [pair_sum_sqrt (hA 2) (hA 3) h₂, pair_sum_sqrt (hB 2) (hB 3) h₄, hq]
    rcases AreaNormals.PairedGram.same_sum_product _ _ _ _ hs hp with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      rcases AreaNormals.PairedGram.same_sum_product _ _ _ _ hr hq with ⟨e2, e3⟩ | ⟨e2, e3⟩
    · refine ⟨Equiv.refl _, fun i => ?_, h01⟩
      fin_cases i <;> simp [e0, e1, e2, e3]
    · refine ⟨Equiv.swap 2 3, fun i => ?_, by simpa [Equiv.swap_apply_def] using h01⟩
      fin_cases i <;> simp [Equiv.swap_apply_def, e0, e1, e2, e3]
    · refine ⟨Equiv.swap 0 1, fun i => ?_, by simpa [Equiv.swap_apply_def] using h10⟩
      fin_cases i <;> simp [Equiv.swap_apply_def, e0, e1, e2, e3]
    · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), fun i => ?_,
        by simpa [Equiv.swap_apply_def] using h10⟩
      fin_cases i <;> simp [Equiv.swap_apply_def, e0, e1, e2, e3]
  · have hs : A 0 + A 1 = B 2 + B 3 := by
      rw [pair_sum_sqrt (hA 0) (hA 1) h₁, pair_sum_sqrt (hB 2) (hB 3) h₄, hp]
    have hr : A 2 + A 3 = B 0 + B 1 := by
      rw [pair_sum_sqrt (hA 2) (hA 3) h₂, pair_sum_sqrt (hB 0) (hB 1) h₃, hq]
    rcases AreaNormals.PairedGram.same_sum_product _ _ _ _ hs hp with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      rcases AreaNormals.PairedGram.same_sum_product _ _ _ _ hr hq with ⟨e2, e3⟩ | ⟨e2, e3⟩
    · refine ⟨exchangePairs, fun i => ?_,
        by simpa [exchangePairs, Equiv.swap_apply_def] using h23⟩
      fin_cases i <;> simp [exchangePairs, Equiv.swap_apply_def, e0, e1, e2, e3]
    · refine ⟨(Equiv.swap 2 3).trans exchangePairs, fun i => ?_,
        by simpa [exchangePairs, Equiv.swap_apply_def] using h23⟩
      fin_cases i <;> simp [exchangePairs, Equiv.swap_apply_def, e0, e1, e2, e3]
    · refine ⟨(Equiv.swap 0 1).trans exchangePairs, fun i => ?_,
        by simpa [exchangePairs, Equiv.swap_apply_def] using h32⟩
      fin_cases i <;> simp [exchangePairs, Equiv.swap_apply_def, e0, e1, e2, e3]
    · refine ⟨(Equiv.swap 0 1).trans ((Equiv.swap 2 3).trans exchangePairs), fun i => ?_,
        by simpa [exchangePairs, Equiv.swap_apply_def] using h32⟩
      fin_cases i <;> simp [exchangePairs, Equiv.swap_apply_def, e0, e1, e2, e3]

/-- The sum of the face areas in any labelling is the surface area. -/
theorem relabelled_area_sum (v : Face → Point) (σ : Equiv.Perm Face) :
    faceArea v (σ 0) + faceArea v (σ 1) + faceArea v (σ 2) + faceArea v (σ 3) =
      surfaceArea v := by
  simpa only [surfaceArea, Fin.sum_univ_four] using Equiv.sum_comp σ (faceArea v)

/-- The product of the face areas in any labelling is the face-area product. -/
theorem relabelled_area_product (v : Face → Point) (σ : Equiv.Perm Face) :
    faceArea v (σ 0) * faceArea v (σ 1) * faceArea v (σ 2) * faceArea v (σ 3) =
      faceAreaProduct v := by
  simpa only [faceAreaProduct, Fin.prod_univ_four] using Equiv.prod_comp σ (faceArea v)

/-- Two saturated partitions with common volume, surface area, area product, radius, and heat
edge coefficient have the same outward area Gram up to a face permutation. -/
theorem pair_gram_of_heatEdge {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) {a b : Bool} (hvP : Pair v a) (hwP : Pair w b)
    (hP : faceAreaProduct v = faceAreaProduct w) (hV : volume v = volume w)
    (hS : surfaceArea v = surfaceArea w) (hR : rawMaximum v = rawMaximum w)
    (hE : heatEdge v = heatEdge w) :
    ∃ ρ : Equiv.Perm Face, ∀ i j,
      ⟪steps v i, steps v j⟫ = ⟪steps w (ρ i), steps w (ρ j)⟫ := by
  obtain ⟨σ, C⟩ := pairData_of_pair hv hvP
  obtain ⟨τ, D⟩ := pairData_of_pair hw hwP
  have ht : ‖steps v (σ 0) + steps v (σ 1)‖ = ‖steps w (τ 0) + steps w (τ 1)‖ := by
    have h₁ := C.radius
    have h₂ := D.radius
    linarith
  obtain ⟨κ, hκ, hg⟩ := paired_areas_match (C.diameter_pos hv)
    (A := fun i => faceArea v (σ i)) (B := fun i => faceArea w (τ i))
    (G := fun i j => ⟪steps w (τ i), steps w (τ j)⟫)
    (fun i => faceArea_pos v hv _) (fun i => faceArea_pos w hw _)
    C.diameter_first C.diameter_second (by rw [ht]; exact D.diameter_first)
    (by rw [ht]; exact D.diameter_second)
    ((relabelled_area_product v σ).trans (hP.trans (relabelled_area_product w τ).symm))
    ((relabelled_area_sum v σ).trans (hS.trans (relabelled_area_sum w τ).symm))
    D.within_first ((real_inner_comm _ _).trans D.within_first)
    D.within_second ((real_inner_comm _ _).trans D.within_second)
  have hentry {z : Face → Point} (hz : AffineIndependent ℝ z) (i j : Face) :
      (areaGram z hz).gram i j = ⟪steps z i, steps z j⟫ :=
    (StrictTie.Outward.outward_inner z i j).symm
  apply outward_gram_of_hull hv hw hV
  apply PairedAreas.congruent_of_paired_areas hv hw hV hE σ (κ.trans τ) hκ
  rw [hentry, hentry, C.within_first]
  exact hg.symm

end HearingTetrahedra.HeatPairs
