import HearingTetrahedra.HeatPairs.TypeData
import HearingTetrahedra.BridgeGerm.CompleteGerm
import HearingTetrahedra.BridgeGerm.HeatLeading

/-!
# Geometric and analytic readings at four contacts

The physical four-contact rows determine the Crelle numerator and the positive radius.  The
Gaussian multiplicity from the bridge-moment limit is used for the leading heat coefficient, and
the complete bridge expansion supplies the germ. The exact multiplicity and first integer
coefficient are treated separately by geometric type.
-/

noncomputable section

namespace HearingTetrahedra.FourContactData

open Filter HeatPairs CumulativeOrders ContactTypes TetraGram
open scoped ENNReal Topology

/-- A four-contact row of a nondegenerate tetrahedron has positive radius. -/
theorem fourContactRow_radius_pos {v : Face → Point} (hv : AffineIndependent ℝ v)
    (r : FourContactRow v) : 0 < r.radius := by
  have hs : steps v (r.order 0) ≠ 0 := by
    rw [← norm_pos_iff]
    change 0 < ‖WithLp.toLp 2 (AreaNormals.outwardAreaVector v (r.order 0))‖
    rw [StrictTie.Outward.outward_norm]
    exact faceArea_pos v hv (r.order 0)
  have hr : 0 ≤ r.radius := by
    rw [← r.center_norm]
    exact norm_nonneg _
  rcases hr.eq_or_lt with hz | hp
  · exfalso
    apply hs
    have hc : r.center = 0 := norm_eq_zero.mp (r.center_norm.trans hz.symm)
    have hs0 := norm_eq_zero.mp (r.first_contact.trans hz.symm)
    rw [hc, sub_zero] at hs0
    exact hs0
  · exact hp

/-- A realized geometric label proves the intrinsic four-contact condition. -/
theorem fourOn_of_holds {v : Face → Point} (hv : AffineIndependent ℝ v)
    {l : SupportLabel} (h : l.Holds v) : FourOn v :=
  (four_on_iff_unique_geometric_label v hv).mpr
    ⟨l, h, fun _ hb => geometric_label_unique v hv hb h⟩

/-- Every realized geometric type has its Crelle numerator, with the zero or
nonzero sign assigned to that type, at the physical cumulative radius. -/
theorem exists_crelle_data {v : Face → Point} (hv : AffineIndependent ℝ v)
    {l : SupportLabel} (h : l.Holds v) :
    ∃ Z : ℝ, HearingTetrahedra.StrictTie.CrelleEquation (faceAreaProduct v) ((9 * volume v ^ 2 / 2) ^ 2)
      (3 * volume v * Rigidity.cumulativeRadius v) Z ∧ Rigidity.DefectSpec l Z ∧
      0 < 3 * volume v * Rigidity.cumulativeRadius v := by
  cases l with
  | interior k =>
      obtain ⟨r, hr⟩ := strict_row hv h (Nat.succ_pos k.val)
      refine ⟨signedCrelleNumerator v r.order, ?_, trivial, ?_⟩
      · rw [← hr]
        exact r.crelle
      · rw [← hr]
        exact fourContactRow_radius_pos hv r
  | triangle b =>
      obtain ⟨r, hr, hp, hZ⟩ := triangle_row_numerator hv h
      refine ⟨signedCrelleNumerator v r.order, ?_, ?_, ?_⟩
      · rw [← hr]
        exact r.crelle
      · cases b
        · simp only [Rigidity.DefectSpec]
          intro hz
          exact Bool.false_ne_true (hZ.mp hz)
        · exact hZ.mpr rfl
      · rw [← hr]
        exact hp
  | pair b =>
      obtain ⟨r, hr, hp, hZ⟩ := pair_row_numerator hv h
      refine ⟨signedCrelleNumerator v r.order, ?_, ?_, ?_⟩
      · rw [← hr]
        exact r.crelle
      · cases b
        · simp only [Rigidity.DefectSpec]
          intro hz
          exact Bool.false_ne_true (hZ.mp hz)
        · exact hZ.mpr rfl
      · rw [← hr]
        exact hp
  | single b =>
      obtain ⟨r, hr, hp, hZ⟩ := singleton_row_numerator hv h
      refine ⟨signedCrelleNumerator v r.order, ?_, ?_, ?_⟩
      · rw [← hr]
        exact r.crelle
      · cases b
        · trivial
        · exact hZ.mpr rfl
      · rw [← hr]
        exact hp

/-- A tetrahedron with four contacts has the heat invariants of its type, provided that its Gaussian
multiplicity and its first integer coefficient have the values that belong to the type. -/
theorem exists_fourContactHeatData_of_specs {v : Face → Point} (hv : AffineIndependent ℝ v)
    {l : SupportLabel} (h : l.Holds v)
    (hq : Rigidity.MultiplicitySpec l (BridgeGerm.coneMultiplicity v hv).toReal)
    (hi : ∀ c : ℕ → ℝ, Rigidity.CompleteGermReading v c →
      Rigidity.IntegerCoefficientSpec l (c 1)) :
    Nonempty (Rigidity.FourContactHeatData v l) := by
  obtain ⟨Z, hZ, hspec, hr⟩ := exists_crelle_data hv h
  obtain ⟨c, hc⟩ := BridgeGerm.exists_completeGermReading v hv
  have h4 := fourOn_of_holds hv h
  refine ⟨{
    q := (BridgeGerm.coneMultiplicity v hv).toReal
    q_pos := ENNReal.toReal_pos (BridgeGerm.coneMultiplicity_pos v hv h4).ne'
      (BridgeGerm.coneMultiplicity_ne_top v hv)
    q_spec := hq
    defect := Z
    crelle := hZ
    defect_spec := hspec
    radius_pos := pos_of_mul_pos_right hr (mul_pos (by norm_num) (volume_pos v hv)).le
    leading := (BridgeGerm.readFourCoeff_heat v hv h4).2
    germ := c
    germ_one := fun j _ => hc j
    germ_complete := fun _ j => hc j
    integer_spec := hi c hc }⟩

end HearingTetrahedra.FourContactData
