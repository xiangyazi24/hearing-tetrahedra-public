import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements

/-!
# Finite carriers from a finite component cover

A finite cover by the connected components of one periodic ray space, closed under path
reversal, gives exactly the finite disjoint compact carriers required by `FiniteCarriers`.  The
proof does not discard edge or vertex contacts.
-/

noncomputable section

namespace HearingTetrahedra.Wave.PeriodicTrace

open Filter Set
open scoped Topology
open TetraGram

/-- Reversing a path twice returns the original path. -/
@[simp] theorem reversePath_reverse (y : Path) : reversePath (reversePath y) = y := by
  ext u
  simp [reversePath]

/-- Reversing the image of a set twice returns the set. -/
@[simp] theorem reversePath_image_reverse (K : Set Path) :
    reversePath '' (reversePath '' K) = K := by
  rw [Set.image_image]
  simp only [reversePath_reverse]
  exact Set.image_id' K

/-- A finite cover by the components of one periodic ray space, with
the reverse of every component again in the cover. -/
structure ReversedComponentCover (v : Fin 4 → Point) (T : ℝ) where
  /-- The finite list of components. -/
  members : Finset (Set Path)
  /-- The components cover all rays of the period. -/
  cover : rays v T = ⋃ C ∈ members, C
  /-- Every component is compact. -/
  compact : ∀ C ∈ members, IsCompact C
  /-- Every member is the component of each of its points. -/
  component : ∀ C ∈ members, ∀ y ∈ C, C = connectedComponentIn (rays v T) y
  /-- The reverse of every component is a component in the list. -/
  reverse : ∀ C ∈ members, reversePath '' C ∈ members

namespace ReversedComponentCover

variable {v : Fin 4 → Point} {T : ℝ} (C : ReversedComponentCover v T)

/-- Every ray lies in some member of the cover. -/
theorem exists_mem {y : Path} (hy : y ∈ rays v T) :
    ∃ A ∈ C.members, y ∈ A := by
  have hy' : y ∈ ⋃ A ∈ C.members, A := by rw [← C.cover]; exact hy
  obtain ⟨A, hyA⟩ := Set.mem_iUnion.mp hy'
  obtain ⟨hA, hy⟩ := Set.mem_iUnion.mp hyA
  exact ⟨A, hA, hy⟩

/-- Two members with a common point coincide. -/
theorem eq_of_mem {A B : Set Path} (hA : A ∈ C.members) (hB : B ∈ C.members)
    {z : Path} (hzA : z ∈ A) (hzB : z ∈ B) : A = B :=
  (C.component A hA z hzA).trans (C.component B hB z hzB).symm

/-- A point of the reverse component reverses into the original component. -/
theorem mem_of_mem_reverse {A : Set Path} {z : Path} (hz : z ∈ reversePath '' A) :
    reversePath z ∈ A := by
  obtain ⟨y, hy, rfl⟩ := hz
  simpa using hy

/-- The carrier of a ray is the union of its component and the reverse
component. -/
theorem carrierOf_eq_union_reverse {y : Path} {A : Set Path}
    (_hy : y ∈ rays v T) (hA : A ∈ C.members) (hyA : y ∈ A) :
    carrierOf v T y = A ∪ reversePath '' A := by
  unfold carrierOf
  have h₁ : connectedComponentIn (rays v T) y = A := (C.component A hA y hyA).symm
  have h₂ : connectedComponentIn (rays v T) (reversePath y) = reversePath '' A :=
    (C.component (reversePath '' A) (C.reverse A hA) (reversePath y) ⟨y, hyA, rfl⟩).symm
  rw [h₁, h₂]

/-- Two component/reverse-component unions with a common point are equal. -/
theorem union_reverse_eq_of_common {A B : Set Path}
    (hA : A ∈ C.members) (hB : B ∈ C.members) {z : Path}
    (hzA : z ∈ A ∪ reversePath '' A) (hzB : z ∈ B ∪ reversePath '' B) :
    A ∪ reversePath '' A = B ∪ reversePath '' B := by
  rcases hzA with hzA | hzA <;> rcases hzB with hzB | hzB
  · have hAB : A = B := C.eq_of_mem hA hB hzA hzB
    simp only [hAB]
  · have hAB : A = reversePath '' B := C.eq_of_mem hA (C.reverse B hB) hzA hzB
    simp only [hAB, reversePath_image_reverse, union_comm]
  · have hAB : A = reversePath '' B :=
      C.eq_of_mem hA (C.reverse B hB) (mem_of_mem_reverse hzA) ⟨z, hzB, rfl⟩
    simp only [hAB, reversePath_image_reverse, union_comm]
  · have hAB : A = B := C.eq_of_mem hA hB (mem_of_mem_reverse hzA) (mem_of_mem_reverse hzB)
    simp only [hAB]

end ReversedComponentCover

end HearingTetrahedra.Wave.PeriodicTrace
