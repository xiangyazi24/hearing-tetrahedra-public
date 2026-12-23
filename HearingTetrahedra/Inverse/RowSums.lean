import HearingTetrahedra.Inverse.Frozen

/-!
# Comparisons of finite physical row sums

Positive-key the separation of keys recovers every key multiplicity and the aggregate frozen
number.  On a one-key census, multiplicity is exactly the total integer row weight.
-/

noncomputable section

namespace HearingTetrahedra.Inverse

open ActiveRow GermReading Comparison
open scoped BigOperators

/-- On a one-key census, physical-key multiplicity is exactly total row
weight. -/
theorem mult_eq_totalWeight {ι : Type*} [DecidableEq Key]
    (I : Finset ι) (r : ι → Row) (k : Key) (hkey : ∀ i ∈ I, (r i).key = k) :
    mult I r k = totalWeight I r := by
  unfold mult totalWeight
  apply Finset.sum_congr rfl
  intro i hi
  simp [hkey i hi]

/-- Every nonempty finite census has positive total integer row weight. -/
theorem totalWeight_pos {ι : Type*} (I : Finset ι) (r : ι → Row)
    (hI : I.Nonempty) : 0 < totalWeight I r := by
  obtain ⟨i, hi⟩ := hI
  unfold totalWeight
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨i, hi, ?_⟩
  cases (r i).owner <;> norm_num [Slot.weight]

end HearingTetrahedra.Inverse
