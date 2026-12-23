import HearingTetrahedra.FirstActive.Length
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Contact triangles and their convex hulls

The first-active census counts contacts by the convex hull of the three corners.  For a triangle this set determines the corners, hence the contact cycle up to rotation and reversal.
For a retraced perpendicular it is the segment between the two feet, wherever the third corner
is placed on that segment.
-/

noncomputable section

open HearingTetrahedra
open TetraGram
open FirstActive

namespace HearingTetrahedra.Rigidity

/-- The convex hull of the three corners of a contact triangle. -/
def contactSet (q : Triple) : Set Point := convexHull ℝ {q.1, q.2.1, q.2.2}

/-- A contact set of a feasible triangle of perimeter `L` which is least among
all feasible triangles. -/
def MinimizingContactSet (v : Fin 4 → Point) (L : ℝ) (S : Set Point) : Prop :=
  ∃ q : Triple, contactSet q = S ∧ FeasibleTriangle v q ∧ trianglePerimeter q = L ∧
    ∀ u : Triple, FeasibleTriangle v u → trianglePerimeter q ≤ trianglePerimeter u

/-- Rotate a contact triangle to put its second contact first. -/
def rotateContact12 (q : Triple) : Triple := (q.2.1, q.2.2, q.1)

/-- Rotate a contact triangle to put its third contact first. -/
def rotateContact23 (q : Triple) : Triple := (q.2.2, q.1, q.2.1)

/-- Exchange the last two contacts, reversing a contact cycle. -/
def flipContact (q : Triple) : Triple := (q.1, q.2.2, q.2.1)

/-- Rotations and reversal generate the unoriented contact-cycle relation. -/
inductive SameContactCycle : Triple → Triple → Prop
  | refl (q : Triple) : SameContactCycle q q
  | rotate12 (q : Triple) : SameContactCycle q (rotateContact12 q)
  | rotate23 (q : Triple) : SameContactCycle q (rotateContact23 q)
  | flip (q : Triple) : SameContactCycle q (flipContact q)
  | symm {q u : Triple} : SameContactCycle q u → SameContactCycle u q
  | trans {q u z : Triple} : SameContactCycle q u → SameContactCycle u z → SameContactCycle q z

/-- The contact set does not depend on the starting corner or the orientation. -/
theorem SameContactCycle.contactSet_eq {q u : Triple} (h : SameContactCycle q u) :
    contactSet q = contactSet u := by
  induction h with
  | refl q => rfl
  | rotate12 q =>
    unfold contactSet rotateContact12
    congr 1
    ext P
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  | rotate23 q =>
    unfold contactSet rotateContact23
    congr 1
    ext P
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  | flip q =>
    unfold contactSet flipContact
    congr 1
    ext P
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Barycentric form of membership in the hull of three points. -/
private theorem exists_weights {A B C U : Point} (h : U ∈ contactSet (A, B, C)) :
    ∃ t x : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
      U = (1 - t) • A + t • ((1 - x) • B + x • C) := by
  unfold contactSet at h
  rw [convexHull_insert (Set.insert_nonempty B {C}), convexHull_pair] at h
  obtain ⟨A', hA', s, ⟨p, x, hp, hx, hpx, rfl⟩, r, t, hr, ht, hrt, rfl⟩ := mem_convexJoin.mp h
  rw [Set.mem_singleton_iff] at hA'
  subst A'
  refine ⟨t, x, ht, by linarith, hx, by linarith, ?_⟩
  rw [show r = 1 - t by linarith, show p = 1 - x by linarith]

/-- A corner outside the opposite side is a corner of every triangle with the
same convex hull. -/
private theorem corner_mem {A B C U V W : Point} (hA : A ∉ segment ℝ B C)
    (h : contactSet (A, B, C) = contactSet (U, V, W)) : A = U ∨ A = V ∨ A = W := by
  by_contra! hne
  obtain ⟨hAU, hAV, hAW⟩ := hne
  have mem (P : Point) (hP : P ∈ ({U, V, W} : Set Point)) : P ∈ contactSet (A, B, C) := by
    rw [h]
    exact subset_convexHull ℝ _ hP
  obtain ⟨t₁, x₁, ht₁, -, hx₁, hx₁', hU⟩ := exists_weights (mem U (by simp))
  obtain ⟨t₂, x₂, ht₂, -, hx₂, hx₂', hV⟩ := exists_weights (mem V (by simp))
  obtain ⟨t₃, x₃, ht₃, -, hx₃, hx₃', hW⟩ := exists_weights (mem W (by simp))
  have hAm : A ∈ contactSet (U, V, W) := by
    rw [← h]
    exact subset_convexHull ℝ _ (by simp)
  obtain ⟨b, d, hb, hb', hd, hd', hAe⟩ := exists_weights hAm
  have pos {t x : ℝ} {P : Point} (ht : 0 ≤ t) (hP : P = (1 - t) • A + t • ((1 - x) • B + x • C))
      (hn : A ≠ P) : 0 < t := by
    refine lt_of_le_of_ne ht fun h0 => hn ?_
    rw [hP, ← h0]
    module
  have p₁ := pos ht₁ hU hAU
  have p₂ := pos ht₂ hV hAV
  have p₃ := pos ht₃ hW hAW
  have q₁ : 0 < (1 - d) * t₂ + d * t₃ :=
    convex_Ioi (0 : ℝ) p₂ p₃ (sub_nonneg.mpr hd') hd (by ring)
  have q₂ : 0 < (1 - b) * t₁ + b * ((1 - d) * t₂ + d * t₃) :=
    convex_Ioi (0 : ℝ) p₁ q₁ (sub_nonneg.mpr hb') hb (by ring)
  let T : ℝ := (1 - b) * t₁ + b * ((1 - d) * t₂ + d * t₃)
  let X : ℝ := (1 - b) * t₁ * (1 - x₁) + b * ((1 - d) * t₂ * (1 - x₂) + d * t₃ * (1 - x₃))
  let Y : ℝ := (1 - b) * t₁ * x₁ + b * ((1 - d) * t₂ * x₂ + d * t₃ * x₃)
  have hT : 0 < T := q₂
  have b₀ := sub_nonneg.mpr hb'
  have d₀ := sub_nonneg.mpr hd'
  have y₁ := sub_nonneg.mpr hx₁'
  have y₂ := sub_nonneg.mpr hx₂'
  have y₃ := sub_nonneg.mpr hx₃'
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hXY : X + Y = T := by dsimp only [X, Y, T]; ring
  have hcomb : T • A = X • B + Y • C := by
    rw [hU, hV, hW] at hAe
    dsimp only [T, X, Y]
    linear_combination (norm := module) (1 : ℝ) • hAe
  apply hA
  refine ⟨X / T, Y / T, div_nonneg hX hT.le, div_nonneg hY hT.le, ?_, ?_⟩
  · rw [← add_div, hXY, div_self hT.ne']
  · rw [div_eq_inv_mul, div_eq_inv_mul, ← smul_smul, ← smul_smul, ← smul_add, ← hcomb,
      smul_smul, inv_mul_cancel₀ hT.ne', one_smul]

/-- In a triangle no corner lies on the opposite side. -/
private theorem corner_not_mem {A B C : Point} (h : AffineIndependent ℝ ![A, B, C]) :
    A ∉ segment ℝ B C := by
  intro hm
  apply affineIndependent_iff_not_collinear_set.mp h
  rw [Set.insert_comm]
  exact (mem_segment_iff_wbtw.mp hm).collinear

/-- The convex hull of a contact triangle determines its contact cycle
up to rotation and reversal. -/
theorem contactSet_eq_iff_of_nondegenerate {q u : Triple}
    (hq : AffineIndependent ℝ ![q.1, q.2.1, q.2.2]) :
    contactSet q = contactSet u ↔ SameContactCycle q u := by
  refine ⟨fun h => ?_, SameContactCycle.contactSet_eq⟩
  obtain ⟨A, B, C⟩ := q
  obtain ⟨U, V, W⟩ := u
  change AffineIndependent ℝ ![A, B, C] at hq
  have hAB : A ≠ B := hq.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have hAC : A ≠ C := hq.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have hBC : B ≠ C := hq.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have hn := affineIndependent_iff_not_collinear_set.mp hq
  have hB' : AffineIndependent ℝ ![B, C, A] := by
    apply affineIndependent_iff_not_collinear_set.mpr
    rwa [show ({B, C, A} : Set Point) = {A, B, C} by
      ext P; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
  have hC' : AffineIndependent ℝ ![C, A, B] := by
    apply affineIndependent_iff_not_collinear_set.mpr
    rwa [show ({C, A, B} : Set Point) = {A, B, C} by
      ext P; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
  have hA := corner_mem (corner_not_mem hq) h
  have hB := corner_mem (corner_not_mem hB') ((SameContactCycle.rotate12 (A, B, C)).symm.contactSet_eq.trans h)
  have hC := corner_mem (corner_not_mem hC') ((SameContactCycle.rotate23 (A, B, C)).symm.contactSet_eq.trans h)
  rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB <;>
    rcases hC with hC | hC | hC <;>
    first
    | exact absurd (hA.trans hB.symm) hAB
    | exact absurd (hA.trans hC.symm) hAC
    | exact absurd (hB.trans hC.symm) hBC
    | (rw [hA, hB, hC]
       first
       | exact .refl _
       | exact .rotate12 _
       | exact .rotate23 _
       | exact .flip _
       | exact (SameContactCycle.flip _).trans (.rotate12 _)
       | exact (SameContactCycle.flip _).trans (.rotate23 _))

/-- A retraced contact has the segment between its feet as its set, whichever
point of the segment serves as the remaining corner. -/
theorem contactSet_retraced {X P M : Point} (hM : M ∈ segment ℝ X P) :
    contactSet (X, P, M) = segment ℝ X P ∧ contactSet (X, M, P) = segment ℝ X P := by
  have h : contactSet (X, P, M) = segment ℝ X P := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (convex_segment X P)
      intro Q hQ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQ
      rcases hQ with h | h | h
      · rw [h]
        exact left_mem_segment ℝ X P
      · rw [h]
        exact right_mem_segment ℝ X P
      · rw [h]
        exact hM
    · exact segment_subset_convexHull (by simp) (by simp)
  exact ⟨h, (SameContactCycle.flip (X, P, M)).symm.contactSet_eq.trans h⟩

end HearingTetrahedra.Rigidity
