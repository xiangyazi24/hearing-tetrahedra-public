import HearingTetrahedra.InsertionGerm.ReflectedLattice

/-!
# Sums over regions of a box

A half-line is half of the full line plus half of the difference of the two half-lines.  So a sum
over a region with one or two half-lines is a combination of sums with fewer half-lines and of a sum
over a region and its reflection.
-/

noncomputable section

open Finset

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm

variable {d : ℕ}

/-- The scaled sum of a function over the lattice points of a box in a region. -/
def regionSum (H : Finset (Fin d)) (x : ℝ) (r : Fin d → ℝ) (L : ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  x ^ d * ∑ g ∈ boxPoints x r L H, f fun i => x * (g i + r i)

/-- A region of a box as a part of the box. -/
theorem sum_region {x : ℝ} (hx : 0 < x) (r : Fin d → ℝ) (L : ℝ) (H : Finset (Fin d))
    (f : (Fin d → ℤ) → ℝ) : ∑ g ∈ boxPoints x r L H, f g =
      ∑ g ∈ boxPoints x r L ∅, if ∀ i ∈ H, 0 ≤ g i then f g else 0 := by
  classical
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext g
  rw [mem_filter, mem_boxPoints hx, mem_boxPoints hx]
  exact ⟨fun h => ⟨⟨h.1, fun i hi => absurd hi (notMem_empty i)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- The reflected region as a part of the box. -/
theorem sum_reflected {x : ℝ} (hx : 0 < x) (r : Fin d → ℝ) (L : ℝ) (H : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) :
    ∑ g ∈ boxPoints x (1 - r) L H, f (fun i => -(x * (g i + (1 - r) i))) =
      ∑ g ∈ boxPoints x r L ∅,
        if ∀ i ∈ H, g i < 0 then f (fun i => x * (g i + r i)) else 0 := by
  classical
  rw [← sum_filter]
  have h1 (g : Fin d → ℤ) (i : Fin d) :
      x * (((-1 - g i : ℤ) : ℝ) + r i) = -(x * (g i + (1 - r) i)) := by
    push_cast
    simp only [Pi.sub_apply, Pi.one_apply]
    ring
  have h2 (g : Fin d → ℤ) (i : Fin d) :
      x * (((-1 - g i : ℤ) : ℝ) + (1 - r) i) = -(x * (g i + r i)) := by
    push_cast
    simp only [Pi.sub_apply, Pi.one_apply]
    ring
  refine sum_bij' (fun g _ i => -1 - g i) (fun g _ i => -1 - g i) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨h3, h4⟩ := (mem_boxPoints hx _ _ _ _).mp hg
    refine mem_filter.mpr ⟨(mem_boxPoints hx _ _ _ _).mpr ⟨fun i => ?_, fun i hi =>
      absurd hi (notMem_empty i)⟩, fun i hi => ?_⟩
    · rw [h1, abs_neg]
      exact h3 i
    · have := h4 i hi
      beta_reduce
      omega
  · intro g hg
    obtain ⟨h3, h4⟩ := mem_filter.mp hg
    refine (mem_boxPoints hx _ _ _ _).mpr ⟨fun i => ?_, fun i hi => ?_⟩
    · rw [h2, abs_neg]
      exact ((mem_boxPoints hx _ _ _ _).mp h3).1 i
    · have := h4 i hi
      beta_reduce
      omega
  · intro g _
    funext i
    ring
  · intro g _
    funext i
    ring
  · intro g _
    simp only [h1]

/-- The sum over a region and its reflection as a sum over the box. -/
theorem boxPair_eq {x : ℝ} (hx : 0 < x) (δ : ℕ) (r : Fin d → ℝ) (L : ℝ) (H : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) : boxPair δ H x r L f = x ^ d * ∑ g ∈ boxPoints x r L ∅,
      ((if ∀ i ∈ H, 0 ≤ g i then f (fun i => x * (g i + r i)) else 0) +
        (-1) ^ δ * if ∀ i ∈ H, g i < 0 then f (fun i => x * (g i + r i)) else 0) := by
  rw [boxPair, sum_region hx r L H fun g => f fun i => x * (g i + r i), sum_reflected hx,
    mul_sum _ _ ((-1 : ℝ) ^ δ), ← sum_add_distrib]

/-- **Full lines.** -/
theorem regionSum_empty {x : ℝ} (hx : 0 < x) (r : Fin d → ℝ) (L : ℝ) (f : (Fin d → ℝ) → ℝ) :
    regionSum ∅ x r L f = 1 / 2 * boxPair 0 ∅ x r L f := by
  rw [boxPair_eq hx, regionSum, mul_left_comm, mul_sum _ _ (1 / 2 : ℝ)]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [if_pos fun i hi => absurd hi (notMem_empty i), if_pos fun i hi => absurd hi (notMem_empty i)]
  ring

/-- **One half-line.** -/
theorem regionSum_single {x : ℝ} (hx : 0 < x) (r : Fin d → ℝ) (L : ℝ) (f : (Fin d → ℝ) → ℝ)
    (i : Fin d) :
    regionSum {i} x r L f = 1 / 2 * regionSum ∅ x r L f + 1 / 2 * boxPair 1 {i} x r L f := by
  rw [boxPair_eq hx, regionSum, regionSum, sum_region hx r L {i}, mul_left_comm (1 / 2 : ℝ),
    mul_left_comm (1 / 2 : ℝ), ← mul_add, mul_sum _ _ (1 / 2 : ℝ), mul_sum _ _ (1 / 2 : ℝ),
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  simp only [mem_singleton, forall_eq]
  rcases le_or_gt 0 (g i) with h | h
  · rw [if_pos h, if_neg (not_lt.mpr h)]
    ring
  · rw [if_neg (not_le.mpr h), if_pos h]
    ring

/-- **Two half-lines.** -/
theorem regionSum_pair {x : ℝ} (hx : 0 < x) (r : Fin d → ℝ) (L : ℝ) (f : (Fin d → ℝ) → ℝ)
    (i j : Fin d) : regionSum {i, j} x r L f =
      1 / 2 * regionSum {i} x r L f + 1 / 2 * regionSum {j} x r L f - 1 / 2 * regionSum ∅ x r L f +
        1 / 2 * boxPair 0 {i, j} x r L f := by
  rw [boxPair_eq hx, regionSum, regionSum, regionSum, regionSum, sum_region hx r L {i, j},
    sum_region hx r L {i}, sum_region hx r L {j}, mul_left_comm (1 / 2 : ℝ),
    mul_left_comm (1 / 2 : ℝ), mul_left_comm (1 / 2 : ℝ), mul_left_comm (1 / 2 : ℝ), ← mul_add,
    ← mul_sub, ← mul_add, mul_sum _ _ (1 / 2 : ℝ), mul_sum _ _ (1 / 2 : ℝ),
    mul_sum _ _ (1 / 2 : ℝ), mul_sum _ _ (1 / 2 : ℝ), ← sum_add_distrib, ← sum_sub_distrib,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  rcases le_or_gt 0 (g i) with h | h <;> rcases le_or_gt 0 (g j) with h' | h' <;>
    simp only [h, h', not_lt.mpr, not_le.mpr, and_self, and_true, and_false, if_true, if_false] <;>
      ring

/-- Permutation of the coordinates. -/
theorem regionSum_perm {x : ℝ} (hx : 0 < x) (e : Equiv.Perm (Fin d)) (H H' : Finset (Fin d))
    (hH : ∀ i, i ∈ H' ↔ e i ∈ H) (r : Fin d → ℝ) (L : ℝ) (f f' : (Fin d → ℝ) → ℝ)
    (hf : ∀ y, f' (fun i => y (e i)) = f y) :
    regionSum H x r L f = regionSum H' x (fun i => r (e i)) L f' := by
  rw [regionSum, regionSum]
  congr 1
  refine sum_bij' (fun g _ i => g (e i)) (fun g _ i => g (e.symm i)) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨h1, h2⟩ := (mem_boxPoints hx _ _ _ _).mp hg
    exact (mem_boxPoints hx _ _ _ _).mpr ⟨fun i => h1 (e i), fun i hi => h2 (e i) ((hH i).mp hi)⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := (mem_boxPoints hx _ _ _ _).mp hg
    refine (mem_boxPoints hx _ _ _ _).mpr ⟨fun i => ?_, fun i hi => h2 _ ((hH _).mpr ?_)⟩
    · have := h1 (e.symm i)
      rwa [e.apply_symm_apply] at this
    · rwa [e.apply_symm_apply]
  · intro g _
    simp
  · intro g _
    simp
  · intro g _
    exact (hf fun i => x * (g i + r i)).symm

end HearingTetrahedra.InsertionGerm
