import HearingTetrahedra.Wave.PeriodicTrace.FiniteCarriers
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedTopology

/-!
# Components of a ray space with a finite connected cover

If the periodic rays of one period lie in finitely many compact connected subsets of the ray
space, then the ray space has finitely many connected components, each of them compact.  When
the ray space is closed under reversal, the components form a reversed component cover, so the
carriers are finitely many disjoint compact sets.
-/

noncomputable section

namespace HearingTetrahedra.Wave.PeriodicTrace

open Set
open TetraGram

variable {v : Fin 4 → Point} {T : ℝ}

/-- A finite cover of a reversal closed ray space by compact connected sets of
rays gives a finite cover by its connected components, closed under reversal. -/
theorem nonempty_reversedComponentCover (F : Finset (Set Path)) (compact : ∀ C ∈ F, IsCompact C)
    (connected : ∀ C ∈ F, IsConnected C) (subset : ∀ C ∈ F, C ⊆ rays v T)
    (cover : ∀ y ∈ rays v T, ∃ C ∈ F, y ∈ C)
    (rev : ∀ y ∈ rays v T, reversePath y ∈ rays v T) :
    Nonempty (ReversedComponentCover v T) := by
  classical
  let center : F → Path := fun C => (connected C.val C.property).nonempty.some
  have center_mem : ∀ C : F, center C ∈ C.val := fun C =>
    (connected C.val C.property).nonempty.some_mem
  have key : ∀ y ∈ rays v T, ∃ C : F, y ∈ C.val ∧ C.val ⊆ connectedComponentIn (rays v T) y ∧
      connectedComponentIn (rays v T) y = connectedComponentIn (rays v T) (center C) := by
    intro y hy
    obtain ⟨C, hC, hyC⟩ := cover y hy
    have h : C ⊆ connectedComponentIn (rays v T) y :=
      (connected C hC).isPreconnected.subset_connectedComponentIn hyC (subset C hC)
    exact ⟨⟨C, hC⟩, hyC, h, connectedComponentIn_eq (h (center_mem ⟨C, hC⟩))⟩
  let members : Finset (Set Path) :=
    F.attach.image fun C => connectedComponentIn (rays v T) (center C)
  have mem : ∀ y ∈ rays v T, connectedComponentIn (rays v T) y ∈ members := by
    intro y hy
    obtain ⟨C, _, _, e⟩ := key y hy
    exact Finset.mem_image.mpr ⟨C, Finset.mem_attach _ _, e.symm⟩
  have form : ∀ A ∈ members, ∃ y ∈ rays v T, A = connectedComponentIn (rays v T) y := by
    intro A hA
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨center C, subset C.val C.property (center_mem C), rfl⟩
  refine ⟨{ members := members, cover := ?_, compact := ?_, component := ?_, reverse := ?_ }⟩
  · apply Subset.antisymm
    · exact fun y hy => mem_iUnion₂.mpr ⟨_, mem y hy, mem_connectedComponentIn hy⟩
    · refine iUnion₂_subset fun A hA => ?_
      obtain ⟨y, _, rfl⟩ := form A hA
      exact connectedComponentIn_subset _ _
  · intro A hA
    obtain ⟨y, _, rfl⟩ := form A hA
    have e : connectedComponentIn (rays v T) y =
        ⋃ C ∈ F.filter (fun C => C ⊆ connectedComponentIn (rays v T) y), C := by
      apply Subset.antisymm
      · intro z hz
        obtain ⟨C, hzC, h, _⟩ := key z (connectedComponentIn_subset _ _ hz)
        rw [← connectedComponentIn_eq hz] at h
        exact mem_iUnion₂.mpr ⟨C.val, Finset.mem_filter.mpr ⟨C.property, h⟩, hzC⟩
      · exact iUnion₂_subset fun C hC => (Finset.mem_filter.mp hC).2
    rw [e]
    exact Finset.isCompact_biUnion _ fun C hC => compact C (Finset.mem_filter.mp hC).1
  · intro A hA z hz
    obtain ⟨y, _, rfl⟩ := form A hA
    exact connectedComponentIn_eq hz
  · intro A hA
    obtain ⟨y, hy, rfl⟩ := form A hA
    have e : reversePath '' connectedComponentIn (rays v T) y =
        connectedComponentIn (rays v T) (reversePath y) := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact reverse_mem_connectedComponentIn hy rev hz
      · intro z hz
        have h := reverse_mem_connectedComponentIn (rev y hy) rev hz
        rw [reversePath_reverse] at h
        exact ⟨reversePath z, h, reversePath_reverse z⟩
    rw [e]
    exact mem _ (rev y hy)

/-- A reversed component cover of one periodic ray space gives finitely many
disjoint compact carriers. -/
theorem carriers_finite_of_reversedComponentCover (C : ReversedComponentCover v T) :
    (carriers v T).Finite ∧ (carriers v T).PairwiseDisjoint id ∧
      ∀ K ∈ carriers v T, IsCompact K := by
  have hsub : carriers v T ⊆ (fun A => A ∪ reversePath '' A) '' C.members := by
    rintro K ⟨y, hy, rfl⟩
    obtain ⟨A, hA, hyA⟩ := C.exists_mem hy
    exact ⟨A, hA, (C.carrierOf_eq_union_reverse hy hA hyA).symm⟩
  refine ⟨(C.members.finite_toSet.image _).subset hsub, ?_, ?_⟩
  · intro K hK K' hK' hne
    obtain ⟨y, hy, rfl⟩ := hK
    obtain ⟨y', hy', rfl⟩ := hK'
    obtain ⟨A, hA, hyA⟩ := C.exists_mem hy
    obtain ⟨B, hB, hyB⟩ := C.exists_mem hy'
    refine disjoint_left.mpr fun z hz hz' => hne ?_
    simp only [id, C.carrierOf_eq_union_reverse hy hA hyA,
      C.carrierOf_eq_union_reverse hy' hB hyB] at hz hz' ⊢
    exact C.union_reverse_eq_of_common hA hB hz hz'
  · rintro K ⟨y, hy, rfl⟩
    obtain ⟨A, hA, hyA⟩ := C.exists_mem hy
    rw [C.carrierOf_eq_union_reverse hy hA hyA]
    exact (C.compact A hA).union (C.compact _ (C.reverse A hA))

end HearingTetrahedra.Wave.PeriodicTrace
