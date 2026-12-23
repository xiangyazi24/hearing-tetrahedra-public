import HearingTetrahedra.HeatPairs.OrthogonalSingleton
import HearingTetrahedra.HeatPairs.PairEdge
import HearingTetrahedra.HeatPairs.NonzeroPair
import HearingTetrahedra.HeatPairs.ZeroPair
import HearingTetrahedra.HeatPairs.ThreeOrders
import HearingTetrahedra.Rigidity.Statements

/-!
# The inverse theorems for the other types with four contacts

The greatest certificate radius is `3V` times the cumulative radius. With this relation the inverse
theorems for a single type take the form in which `Rigidity.Statements` states them.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram CumulativeOrders

/-- The raw certificate maximum is `3V` times the normalized cumulative radius. -/
private theorem rawMaximum_eq {v : Face → Point} (hv : AffineIndependent ℝ v) :
    rawMaximum v = 3 * volume v * Rigidity.cumulativeRadius v := by
  have hvol : 3 * volume v ≠ 0 := (mul_pos (by norm_num) (volume_pos v hv)).ne'
  unfold Rigidity.cumulativeRadius rawMaximum
  rw [mul_div_cancel₀ _ hvol]

/-- Equal volumes and normalized radii give equal raw maxima. -/
private theorem rawMaximum_congr {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) (hV : volume v = volume w)
    (hR : Rigidity.cumulativeRadius v = Rigidity.cumulativeRadius w) : rawMaximum v = rawMaximum w := by
  rw [rawMaximum_eq hv, rawMaximum_eq hw, hV, hR]

/-- A tetrahedron with three strict maximizing orders is given by the weights of a strict tie. -/
theorem threeOrdersPresentation : Rigidity.ThreeOrdersPresentation := by
  intro v hv hstrict
  obtain ⟨S, hS, hD, hC⟩ := threeOrders_presentation v hv hstrict
  exact ⟨S, hS, hD, by rwa [← rawMaximum_eq hv]⟩

/-- Volume, surface area, and radius recover the zero-defect partition Gram. -/
theorem zeroPairGramInverse : Rigidity.ZeroPairGramInverse := by
  intro v w hv hw hvP hwP hV hS hR
  exact zeroPair_gram hv hw hvP hwP hV hS (rawMaximum_congr hv hw hV hR)

/-- Volume, surface area, and radius recover the all-zero singleton Gram. -/
theorem orthogonalSingletonGramInverse : Rigidity.OrthogonalSingletonGramInverse := by
  intro v w hv hw hvO hwO hV hS hR
  exact orthogonalSingleton_gram hv hw hvO hwO hV hS (rawMaximum_congr hv hw hV hR)

/-- The area product, volume, surface area, radius, and heat edge coefficient recover the
nonzero-defect partition Gram. -/
theorem nonzeroPairGramInverse : Rigidity.NonzeroPairGramInverse := by
  intro v w hv hw hvP hwP hP hV hS hR hE
  have hprod : faceAreaProduct v = faceAreaProduct w := by
    have hs : (3 * volume w) ^ 4 ≠ 0 :=
      pow_ne_zero 4 (mul_pos (by norm_num) (volume_pos w hw)).ne'
    unfold Rigidity.normalizedAreaProduct at hP
    rw [hV] at hP
    exact (div_left_inj' hs).mp hP
  exact pair_gram_of_heatEdge hv hw hvP hwP hprod hV hS (rawMaximum_congr hv hw hV hR) hE

/-- A zero-defect partition and an all-zero singleton with the common readings have different
heat edge coefficients. -/
theorem pairSingletonEdgeSeparation : Rigidity.PairSingletonEdgeSeparation := by
  intro v w hv hw hvP hwO _ hV hS hR hE
  exact (singleton_heatEdge_lt_pair hv hw hvP hwO hV hS
    (rawMaximum_congr hv hw hV hR)).ne hE.symm

end HearingTetrahedra.HeatPairs
