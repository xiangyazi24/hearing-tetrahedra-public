import HearingTetrahedra.FirstActive.Uniform
import HearingTetrahedra.Wave.FirstArrival.NonzeroPairTransport

/-! # The minimum-altitude product alternative

The normalization uses only a positive change of length and a face
permutation. In particular, no congruence choice or translation of the
distinguished vertex is needed: the product coordinates are based
differences in the original Euclidean vector space.
-/

noncomputable section

open HearingTetrahedra.FourFacePaths HearingTetrahedra.TetraGram
open HearingTetrahedra.FirstActive.ProductEndpoint
open scoped RealInnerProductSpace

namespace HearingTetrahedra.FirstActive

/-- A least-altitude label and the similarity taking its height to one. -/
structure MinimumAltitudeChart (v : Face → Point) where
  perm : Equiv.Perm Face
  scale : ℝ
  scale_pos : 0 < scale
  scale_eq : scale = (minAltitude v)⁻¹
  at_zero : altitude v (perm 0) = minAltitude v

/-- The normalized vertices, in the chart labeling. -/
def MinimumAltitudeChart.vertices {v : Face → Point}
    (A : MinimumAltitudeChart v) : Face → Point := (A.scale • v) ∘ A.perm

/-- Every nondegenerate tetrahedron has a least-altitude chart. -/
theorem exists_minimumAltitudeChart {v : Face → Point}
    (hv : AffineIndependent ℝ v) : Nonempty (MinimumAltitudeChart v) := by
  obtain ⟨i, hi⟩ := exists_altitude_eq_minAltitude v
  have hm : 0 < minAltitude v := by
    rw [← hi, altitude]
    exact inv_pos.mpr (norm_pos_iff.mpr (grad_ne_zero hv i))
  exact ⟨⟨Equiv.swap 0 i, (minAltitude v)⁻¹, inv_pos.mpr hm, rfl,
    by simpa only [Equiv.swap_apply_left] using hi⟩⟩

/-- Independence is preserved by the chart. -/
theorem MinimumAltitudeChart.independent {v : Face → Point}
    (A : MinimumAltitudeChart v) (hv : AffineIndependent ℝ v) :
    AffineIndependent ℝ A.vertices :=
  (affineIndependent_smul v hv A.scale_pos).comp_embedding A.perm.toEmbedding

/-- The chart scale multiplied by the physical minimum altitude is one. -/
theorem MinimumAltitudeChart.mul_minAltitude {v : Face → Point}
    (A : MinimumAltitudeChart v) : A.scale * minAltitude v = 1 := by
  have hn : minAltitude v ≠ 0 := by
    intro h
    have hz : A.scale = 0 := by rw [A.scale_eq, h, inv_zero]
    exact A.scale_pos.ne' hz
  rw [A.scale_eq, inv_mul_cancel₀ hn]

/-- The distinguished altitude is exactly one on the chart. -/
theorem MinimumAltitudeChart.height {v : Face → Point}
    (A : MinimumAltitudeChart v) (hv : AffineIndependent ℝ v) :
    altitude A.vertices 0 = 1 := by
  rw [MinimumAltitudeChart.vertices, altitude_permute _ (affineIndependent_smul v hv A.scale_pos),
    altitude_smul v hv A.scale_pos, A.at_zero, A.mul_minAltitude]

/-- The width scales by the same factor as the altitude. -/
theorem MinimumAltitudeChart.width_eq {v : Face → Point}
    (A : MinimumAltitudeChart v) (hv : AffineIndependent ℝ v) :
    width A.vertices = A.scale * width v := by
  rw [MinimumAltitudeChart.vertices, width_permute _ (affineIndependent_smul v hv A.scale_pos),
    width_smul v hv A.scale_pos]

/-- The nondiametral condition does not depend on the chart. -/
theorem MinimumAltitudeChart.nonDiametral {v : Face → Point}
    (A : MinimumAltitudeChart v) (hv : AffineIndependent ℝ v) (hn : NonDiametral v) :
    NonDiametral A.vertices :=
  (nonDiametral_permute _ (affineIndependent_smul v hv A.scale_pos) A.perm).mpr
    ((nonDiametral_smul v hv A.scale_pos).mpr hn)

/-- Transport a finite geometric clock to the chart. -/
theorem MinimumAltitudeChart.clock {v : Face → Point}
    (A : MinimumAltitudeChart v) (hv : AffineIndependent ℝ v)
    {L : ℝ} (hclock : firstActive v = (L : WithTop ℝ)) :
    firstActive A.vertices = ((A.scale * L : ℝ) : WithTop ℝ) := by
  have hne : {t | FeasibleTriangle v t}.Nonempty := by
    by_contra hn
    have h := hclock
    rw [firstActive, if_neg hn] at h
    exact WithTop.coe_ne_top h.symm
  unfold MinimumAltitudeChart.vertices
  rw [firstActive_relabel_smul v hv A.scale_pos A.perm hne, hclock, WithTop.coe_mul]

/-- Either the clock is strictly below every doubled altitude, or a
least-altitude normalization produces a product chart. The right branch
does not assume that the normalized clock is two. -/
theorem belowAltitude_or_normalizedProduct {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hn : NonDiametral v)
    {L : ℝ} (hclock : firstActive v = (L : WithTop ℝ)) :
    L < 2 * minAltitude v ∨ ∃ A : MinimumAltitudeChart v,
      Nonempty (ProductGeometry A.vertices) := by
  by_cases hw : minAltitude v ≤ width v
  · obtain ⟨A⟩ := exists_minimumAltitudeChart hv
    have hnu := A.nonDiametral hv hn
    have hwu : 1 ≤ width A.vertices := by
      rw [A.width_eq hv, ← A.mul_minAltitude]
      exact mul_le_mul_of_nonneg_left hw A.scale_pos.le
    have hpos :
        ∃ l, 0 < normalSlack (altitudeNormals A.vertices) (altitudeBaseNormal A.vertices) l := by
      simpa only [normalSlack, HearingTetrahedra.CumulativeOrders.AltitudeOrders.normalSlack, altitudeNormals,
        altitudeBaseNormal, Equiv.refl_apply] using hnu.pos_slack (Equiv.refl Face)
    rcases firstActive_lt_two_or_twoRightDots (A.independent hv) (A.height hv) hwu hpos with h | h
    · left
      rw [A.clock hv hclock] at h
      have h' : A.scale * L < (2 : ℝ) := WithTop.coe_lt_coe.mp h
      apply (mul_lt_mul_iff_of_pos_left A.scale_pos).mp
      calc
        A.scale * L < 2 := h'
        _ = A.scale * (2 * minAltitude v) := by
          rw [mul_comm 2, ← mul_assoc, A.mul_minAltitude, one_mul]
    · exact Or.inr ⟨A, exists_productGeometry_of_nonDiametral (A.independent hv)
        hnu (A.height hv) hwu h⟩
  · left
    have hw' : width v < minAltitude v := lt_of_not_ge hw
    have hb := firstActive_le_two_mul_min_of_nonDiametral hv hn
    rw [hclock, min_eq_right hw'.le] at hb
    exact (WithTop.coe_le_coe.mp hb).trans_lt (mul_lt_mul_of_pos_left hw' (by norm_num))

end HearingTetrahedra.FirstActive
