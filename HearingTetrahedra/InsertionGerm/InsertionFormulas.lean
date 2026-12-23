import HearingTetrahedra.InsertionGerm.AcuteSingletonGerm
import HearingTetrahedra.InsertionGerm.PairRates
import HearingTetrahedra.InsertionGerm.PairValueOfPlanar
import HearingTetrahedra.InsertionGerm.SingleInsertionGerm

/-!
# The two explicit insertion germs

The germ formulas of a single insertion and of a diameter with two neighbours on the sphere, from
the two limits of the planar two-label block.
-/

noncomputable section

namespace HearingTetrahedra.InsertionGerm

open GermFormula.BlockAmplitude HeatPairs TetraGram

/-- Two vectors which span a plane are nonzero. -/
theorem ne_zero_of_gram_pos {x y : Point} (h : 0 < gram x y) : x ≠ 0 ∧ y ≠ 0 := by
  constructor <;> rintro rfl <;> simp [gram] at h

/-- **The germ formula of a single insertion.** -/
theorem singleInsertionGermFormula (hr : PlanarRecordLimit) (hk : PlanarKernelLimit) :
    SingleInsertionGermFormula :=
  singleInsertionGermFormula_of_pair (fun _ h => singleRate h)
    (fun _ _ h => pairSumRate (ne_zero_of_gram_pos h).1 (ne_zero_of_gram_pos h).2)
    fun _ _ h => pairMomentValue_of_planar hr hk h

/-- **The germ formula of a diameter with two neighbours on the sphere.** -/
theorem acuteSingletonGermFormula (hr : PlanarRecordLimit) (hk : PlanarKernelLimit) :
    AcuteSingletonGermFormula :=
  acuteSingletonGermFormula_of_pair (fun _ h => singleRate h)
    (fun _ _ h => pairSumRate (ne_zero_of_gram_pos h).1 (ne_zero_of_gram_pos h).2)
    fun _ _ h => pairMomentValue_of_planar hr hk h

end HearingTetrahedra.InsertionGerm
