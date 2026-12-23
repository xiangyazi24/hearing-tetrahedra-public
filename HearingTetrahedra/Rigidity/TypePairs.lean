import HearingTetrahedra.Rigidity.Statements
import HearingTetrahedra.ContactRate.SpectralRadius
import HearingTetrahedra.CrossMoment.BridgeCrossMoment
import HearingTetrahedra.HeatPairs.GramInverses
import HearingTetrahedra.HeatPairs.GermInverses
import HearingTetrahedra.Inverse.EqualMultiplicity
import HearingTetrahedra.Wave.GlideSeparation
import HearingTetrahedra.Wave.KeySeparation
import HearingTetrahedra.AreaNormals.WeightedProducts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Congruence at contact number four

Each tetrahedron with four contacts has exactly one of nine types. Of the 45 unordered pairs of types,
34 are settled by the heat trace: the pair is impossible, or the heat invariants determine the Gram
matrix of the face normals. The other eleven pairs are compared by their wave traces.
-/

noncomputable section

open Filter MeasureTheory
open OpenProblems.QEDM009
open HearingTetrahedra
open TetraGram
open CumulativeOrders
open ContactTypes
open StrictTie
open ActiveRow
open GermReading
open Comparison
open scoped BigOperators Topology
open Classical

namespace HearingTetrahedra.Rigidity

/-- The nine types of tetrahedra with four contacts. -/
theorem supportLabel_cases (l : SupportLabel) :
    l = .interior 0 ∨ l = .interior 1 ∨ l = .interior 2 ∨
      l = .triangle false ∨ l = .triangle true ∨
      l = .pair true ∨ l = .pair false ∨
      l = .single true ∨ l = .single false := by
  cases l with
  | interior k => fin_cases k <;> simp
  | triangle b => cases b <;> simp
  | pair b => cases b <;> simp
  | single b => cases b <;> simp

/-- Each of the 45 unordered pairs of types belongs to one of the six lists: equal types settled by
the heat trace, a zero against a positive first integer coefficient, Crelle's identity, the two
single pairs, and the wave pairs. -/
theorem pair_cases_exhaustive (a b : SupportLabel) :
    SameHeatPair a b ∨ IntegerGermPair a b ∨ CrellePair a b ∨
      PairAgainstSingleton a b ∨ SingleInsertionAcutePair a b ∨ WavePair a b := by
  rcases supportLabel_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases supportLabel_cases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [SameHeatPair, IntegerGermPair, ZeroIntegerType, PositiveIntegerType,
      CrellePair, CrelleBasePair, PairAgainstSingleton, SingleInsertionAcutePair,
      WavePair, WaveBasePair]

/-- The relation of common heat invariants is symmetric. -/
theorem CommonHeatData.symm {v w : Fin 4 → E3} (H : CommonHeatData v w) : CommonHeatData w v :=
  ⟨H.volume.symm, H.surfaceArea.symm, H.heatEdge.symm, H.radius.symm, H.fourContact.symm⟩

/-- The area product of a nondegenerate tetrahedron is positive. -/
theorem areaProduct_pos {v : Fin 4 → E3} (hv : AffineIndependent ℝ v) : 0 < faceAreaProduct v := by
  unfold faceAreaProduct
  exact Finset.prod_pos fun i _ => faceArea_pos v hv i

/-- The normalized area product is positive. -/
theorem normalizedAreaProduct_pos {v : Fin 4 → E3} (hv : AffineIndependent ℝ v) :
    0 < normalizedAreaProduct v := by
  unfold normalizedAreaProduct
  exact div_pos (areaProduct_pos hv) (pow_pos (mul_pos (by norm_num) (volume_pos v hv)) 4)

/-- Two tetrahedra with the same heat trace and volume have the same product `q P²`, where `q` is
the Gaussian multiplicity and `P` the product of the face areas. -/
theorem weighted_physical_product {v w : Fin 4 → E3} {a b : SupportLabel}
    (hv : AffineIndependent ℝ v) (H : CommonHeatData v w)
    (heatEq : HeatReadings.heat v = HeatReadings.heat w)
    (Gv : FourContactHeatData v a) (Gw : FourContactHeatData w b) :
    Gv.q * faceAreaProduct v ^ 2 = Gw.q * faceAreaProduct w ^ 2 := by
  have hc : HeatReadings.fourCoeff (volume v) Gv.q (faceAreaProduct v) =
      HeatReadings.fourCoeff (volume v) Gw.q (faceAreaProduct w) := by
    rw [← Gv.leading, heatEq, Gw.leading, H.volume]
  exact HeatReadings.fourCoeff_injective_weighted (volume_pos v hv) hc

/-- The same holds for the area products divided by `(3V)⁴`. -/
theorem weighted_normalized_product {v w : Fin 4 → E3} {a b : SupportLabel}
    (hv : AffineIndependent ℝ v) (H : CommonHeatData v w)
    (heatEq : HeatReadings.heat v = HeatReadings.heat w)
    (Gv : FourContactHeatData v a) (Gw : FourContactHeatData w b) :
    Gv.q * normalizedAreaProduct v ^ 2 = Gw.q * normalizedAreaProduct w ^ 2 := by
  have hq := weighted_physical_product hv H heatEq Gv Gw
  unfold normalizedAreaProduct
  rw [← H.volume, div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, hq]

/-- The coefficient sequence of the bridge moments is determined by the heat trace and the
cumulative radius. -/
theorem complete_germ_eq {v w : Fin 4 → E3} {a b : SupportLabel}
    (H : CommonHeatData v w) (heatEq : HeatReadings.heat v = HeatReadings.heat w)
    (Gv : FourContactHeatData v a) (Gw : FourContactHeatData w b)
    (ha : NeedsCompleteGerm a) (hb : NeedsCompleteGerm b) : Gv.germ = Gw.germ := by
  have hM : HeatReadings.readMoment (HeatReadings.heat v) =
      HeatReadings.readMoment (HeatReadings.heat w) := congrArg HeatReadings.readMoment heatEq
  funext j
  apply BridgeCoefficient.reading_unique (m := j) (j := j)
      (fun i _ => Gv.germ_complete ha i) ?_ (le_refl j)
  intro i hi
  rw [H.radius, hM]
  exact Gw.germ_complete hb i

/-- The coefficient sequence of the first tetrahedron is also the one of the second. -/
theorem complete_germ_reading_second {v w : Fin 4 → E3} {a b : SupportLabel}
    (H : CommonHeatData v w) (heatEq : HeatReadings.heat v = HeatReadings.heat w)
    (Gv : FourContactHeatData v a) (Gw : FourContactHeatData w b)
    (ha : NeedsCompleteGerm a) (hb : NeedsCompleteGerm b) : CompleteGermReading w Gv.germ := by
  rw [complete_germ_eq H heatEq Gv Gw ha hb]
  exact Gw.germ_complete hb

/-- If the Gaussian multiplicities are equal, then the normalized area products are equal. -/
theorem normalized_product_of_weighted {v w : Fin 4 → E3} {a b : SupportLabel}
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (Gv : FourContactHeatData v a) (Gw : FourContactHeatData w b)
    (hq : Gv.q = Gw.q)
    (hprod : Gv.q * normalizedAreaProduct v ^ 2 = Gw.q * normalizedAreaProduct w ^ 2) :
    normalizedAreaProduct v = normalizedAreaProduct w := by
  rw [← hq] at hprod
  have hsq := mul_left_cancel₀ Gv.q_pos.ne' hprod
  exact (pow_left_inj₀ (normalizedAreaProduct_pos hv).le (normalizedAreaProduct_pos hw).le
    (show 2 ≠ 0 by decide)).mp hsq

/-- For seven of the nine types the first integer coefficient after the leading one is zero. -/
theorem integer_coefficient_zero {l : SupportLabel} {c : ℝ}
    (hl : ZeroIntegerType l) (hc : IntegerCoefficientSpec l c) : c = 0 := by
  rcases supportLabel_cases l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [ZeroIntegerType, IntegerCoefficientSpec]

/-- For the types `triangle false` and `single false` the first integer coefficient after the
leading one is positive. -/
theorem integer_coefficient_pos {l : SupportLabel} {c : ℝ}
    (hl : PositiveIntegerType l) (hc : IntegerCoefficientSpec l c) : 0 < c := by
  rcases supportLabel_cases l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [PositiveIntegerType, IntegerCoefficientSpec]

/-- A type with zero and a type with positive first integer coefficient cannot occur at equal heat
traces. -/
theorem integer_germ_excluded {v w : Fin 4 → E3} {a b : SupportLabel}
    (H : CommonHeatData v w) (heatEq : HeatReadings.heat v = HeatReadings.heat w)
    (Gv : FourContactHeatData v a) (Gw : FourContactHeatData w b)
    (hab : IntegerGermPair a b) : False := by
  have hM : HeatReadings.readMoment (HeatReadings.heat v) =
      HeatReadings.readMoment (HeatReadings.heat w) := congrArg HeatReadings.readMoment heatEq
  have hgw : BridgeCoefficient.Through
      (BridgeCoefficient.scaledBridge (cumulativeRadius v)
        (HeatReadings.readMoment (HeatReadings.heat v))) Gw.germ 1 := by
    rw [H.radius, hM]
    exact Gw.germ_one
  have hc : Gv.germ 1 = Gw.germ 1 :=
    BridgeCoefficient.reading_unique Gv.germ_one hgw (by decide)
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hz := integer_coefficient_zero ha Gv.integer_spec
    have hp := integer_coefficient_pos hb Gw.integer_spec
    linarith
  · have hp := integer_coefficient_pos ha Gv.integer_spec
    have hz := integer_coefficient_zero hb Gw.integer_spec
    linarith

/-- For the thirteen pairs settled by Crelle's identity the multiplicities and the Crelle numerators
have different patterns. -/
theorem crelle_base_spec {a b : SupportLabel} {qa qb Za Zb : ℝ}
    (hab : CrelleBasePair a b) (hqa : MultiplicitySpec a qa) (hqb : MultiplicitySpec b qb)
    (hZa : DefectSpec a Za) (hZb : DefectSpec b Zb) :
    (qb < qa ∧ Zb = 0) ∨ (qa = qb ∧ Za ≠ 0 ∧ Zb = 0) := by
  rcases supportLabel_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases supportLabel_cases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [CrelleBasePair, MultiplicitySpec, DefectSpec] <;> norm_num at *

/-- For the thirteen pairs settled by Crelle's identity the products `q P²` are different. -/
theorem crelle_base_products_ne {v w : Fin 4 → E3} {a b : SupportLabel}
    (hv : AffineIndependent ℝ v) (H : CommonHeatData v w)
    (Gv : FourContactHeatData v a) (Gw : FourContactHeatData w b)
    (hab : CrelleBasePair a b) : Gv.q * faceAreaProduct v ^ 2 ≠ Gw.q * faceAreaProduct w ^ 2 := by
  have hGw : CrelleEquation (faceAreaProduct w) ((9 * volume v ^ 2 / 2) ^ 2)
      (3 * volume v * cumulativeRadius v) Gw.defect := by
    simpa only [← H.volume, ← H.radius] using Gw.crelle
  have hD : 0 < (9 * volume v ^ 2 / 2) ^ 2 :=
    pow_pos (div_pos (mul_pos (by norm_num) (pow_pos (volume_pos v hv) 2)) (by norm_num)) 2
  have hr : 0 < 3 * volume v * cumulativeRadius v :=
    mul_pos (mul_pos (by norm_num) (volume_pos v hv)) Gv.radius_pos
  rcases crelle_base_spec hab Gv.q_spec Gw.q_spec Gv.defect_spec Gw.defect_spec with
    ⟨hq, hZ⟩ | ⟨hq, hZa, hZ⟩
  · rw [hZ] at hGw
    exact AreaNormals.WeightedProducts.unequal_fraction hD hr Gw.q_pos.le hq Gv.crelle hGw
  · rw [hZ] at hGw
    rw [← hq]
    exact AreaNormals.WeightedProducts.equal_fraction Gv.q_pos hZa Gv.crelle hGw

/-- None of the thirteen pairs settled by Crelle's identity occurs at equal heat invariants. -/
theorem crelle_pair_excluded {v w : Fin 4 → E3} {a b : SupportLabel}
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (H : CommonHeatData v w) (heatEq : HeatReadings.heat v = HeatReadings.heat w)
    (Gv : FourContactHeatData v a) (Gw : FourContactHeatData w b)
    (hab : CrellePair a b) : False := by
  have hp := weighted_physical_product hv H heatEq Gv Gw
  rcases hab with h | h
  · exact crelle_base_products_ne hv H Gv Gw h hp
  · exact (crelle_base_products_ne hw H.symm Gw Gv h) hp.symm

/-- Two tetrahedra of type `interior 2` with the same heat invariants are congruent. -/
theorem threeOrders_congruent {v w : Fin 4 → E3}
    (producer : ThreeOrdersPresentation) (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (ha : Interior v 3) (hb : Interior w 3) (H : CommonHeatData v w)
    (heatEq : HeatReadings.heat v = HeatReadings.heat w)
    (Gv : FourContactHeatData v (.interior 2)) (Gw : FourContactHeatData w (.interior 2)) :
    Congruent v w := by
  have hqa := Gv.q_spec
  have hqb := Gw.q_spec
  norm_num [MultiplicitySpec] at hqa hqb
  have hp := weighted_physical_product hv H heatEq Gv Gw
  obtain ⟨S, hS, hSD, hSC⟩ := producer v hv ha
  obtain ⟨T, hT, hTD, hTC⟩ := producer w hw hb
  apply Outward.hull_of_physical_rows hv hw H.volume H.surfaceArea
    (cumulativeRadius v) S T hS hT (by simpa [hqa, hqb] using hp) hSD hTD hSC
  simpa only [← H.radius] using hTC

/-- A tetrahedron of type `triangle false` and one of type `single false` cannot have the same heat
invariants: they would have the same normalized area product, but their Gaussian multiplicities
differ. -/
theorem single_insertion_acute_excluded {v w : Fin 4 → E3}
    (producer : SingleInsertionAcuteProduct)
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (ha : Triangle v false) (hb : Single w false)
    (H : CommonHeatData v w) (heatEq : HeatReadings.heat v = HeatReadings.heat w)
    (Gv : FourContactHeatData v (.triangle false)) (Gw : FourContactHeatData w (.single false)) :
    False := by
  have hread := complete_germ_reading_second H heatEq Gv Gw (Or.inl rfl) (Or.inr rfl)
  have hP := producer v w Gv.germ hv hw ha hb (Gv.germ_complete (Or.inl rfl)) hread H.volume H.radius
  have hprod := weighted_normalized_product hv H heatEq Gv Gw
  rw [hP] at hprod
  have hs : normalizedAreaProduct w ^ 2 ≠ 0 := pow_ne_zero _ (normalizedAreaProduct_pos hw).ne'
  have hq : Gv.q = Gw.q := mul_right_cancel₀ hs hprod
  have hqa := Gv.q_spec
  have hqb := Gw.q_spec
  norm_num [MultiplicitySpec] at hqa hqb
  linarith

/-- The square of twice the cumulative radius times the key scale, in terms of the volume, the area
product and the cumulative radius. -/
theorem normalizedKeyRatio_eq {v : Fin 4 → E3} (hv : AffineIndependent ℝ v) :
    (2 * cumulativeRadius v * normalizedKeyScale v) ^ 2 =
      4 * (9 * volume v ^ 2 / 2) ^ 2 * (3 * volume v * cumulativeRadius v) ^ 2 /
        faceAreaProduct v ^ 2 := by
  unfold normalizedKeyScale normalizedAreaProduct
  have hV := (volume_pos v hv).ne'
  have hP := (areaProduct_pos hv).ne'
  field_simp [hV, hP]
  ring

/-- If a tetrahedron of type `pair false` occurs in a wave pair with equal heat invariants, then it
satisfies the condition `NonzeroPairComparisonDomain`. -/
theorem nonzeroPair_comparison_domain {v w : Fin 4 → E3} {a b : SupportLabel}
    (hv : AffineIndependent ℝ v)
    (H : CommonHeatData v w) (heatEq : HeatReadings.heat v = HeatReadings.heat w)
    (Gv : FourContactHeatData v a) (Gw : FourContactHeatData w b)
    (ha : a = .pair false) (hqB : 1 ≤ Gw.q) : NonzeroPairComparisonDomain v := by
  subst a
  have hqa := Gv.q_spec
  norm_num [MultiplicitySpec] at hqa
  have hprod := weighted_physical_product hv H heatEq Gv Gw
  have hB : CrelleEquation (faceAreaProduct w) ((9 * volume v ^ 2 / 2) ^ 2)
      (3 * volume v * cumulativeRadius v) Gw.defect := by
    simpa only [← H.volume, ← H.radius] using Gw.crelle
  unfold NonzeroPairComparisonDomain
  rw [normalizedKeyRatio_eq hv]
  apply (div_le_iff₀ (pow_pos (areaProduct_pos hv) 2)).2
  have hnon : 0 ≤ (Gw.q - 1) * faceAreaProduct w ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hqB) (sq_nonneg _)
  unfold CrelleEquation at hB
  nlinarith [sq_nonneg Gw.defect]

/-- Every type in a wave pair other than `pair false` has Gaussian multiplicity at least one. -/
theorem wave_q_ge_one_of_not_nonzeroPair {a b : SupportLabel} {q : ℝ}
    (hab : WavePair a b) (ha : a ≠ .pair false) (hqa : MultiplicitySpec a q) : 1 ≤ q := by
  rcases supportLabel_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases supportLabel_cases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [WavePair, WaveBasePair, MultiplicitySpec]

/-- A key with positive multiplicity is the key of some row. -/
theorem exists_row_of_mult_pos {n : ℕ} (rows : Fin n → ActiveRow.Row) {k : Key}
    (h : 0 < mult Finset.univ rows k) : ∃ i, (rows i).key = k := by
  by_contra! hn
  have hz : mult Finset.univ rows k = 0 := by
    unfold mult
    apply Finset.sum_eq_zero
    intro i _
    simp [hn i]
  omega

/-- A relation between key scales in units of the period also holds in the original units. -/
theorem key_scale_period {c V P x : ℝ} (hc : c ≠ 0) (hV : V ≠ 0) (hP : P ≠ 0)
    (h : x = c * ((1 / (6 * V)) / P)) : x = (1 / (6 * (V / c))) / P := by
  rw [h]
  field_simp [hc, hV, hP]

/-- If two tetrahedra of a wave pair have a common key at the same first active length, then they
have the same normalized area product and the same Gaussian multiplicity. -/
theorem common_key_multiplicity {v w : Fin 4 → E3} {a b : SupportLabel}    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (H : CommonHeatData v w) (heatEq : HeatReadings.heat v = HeatReadings.heat w)
    (Gv : FourContactHeatData v a) (Gw : FourContactHeatData w b)
    (D : WavePairData v w hv hw)
    (hclock : D.first.clock = D.second.clock)
    (hcnt : ∀ k, mult Finset.univ (fun i => (D.first.rows i).row) k =
      mult Finset.univ (fun j => (D.second.rows j).row) k) :
    normalizedAreaProduct v = normalizedAreaProduct w ∧ Gv.q = Gw.q := by
  let i : Fin D.first.rowCount := ⟨0, D.first.rowCount_pos⟩
  let k : Key := (D.first.rows i).row.key
  have hi : 0 < (D.first.rows i).row.owner.weight := by
    cases (D.first.rows i).row.owner <;> norm_num [Slot.weight]
  have hpA : 0 < mult Finset.univ (fun i => (D.first.rows i).row) k := by
    unfold mult
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨i, Finset.mem_univ _, by simpa [k] using hi⟩
  have hpB : 0 < mult Finset.univ (fun j => (D.second.rows j).row) k := (hcnt k) ▸ hpA
  obtain ⟨j, hj⟩ := exists_row_of_mult_pos (fun j => (D.second.rows j).row) hpB
  let c : ℝ := 2 / D.first.clock
  let U : ℝ := volume v / c
  have hc : 0 < c := div_pos (by norm_num) D.first.clock_pos
  have hU : 0 < U := div_pos (volume_pos v hv) hc
  have hkA0 := (D.first.rows i).key_law
  change k.skew * Real.sin k.angle = c * normalizedKeyScale v at hkA0
  have hkB0 := (D.second.rows j).key_law
  rw [hj] at hkB0
  rw [← hclock] at hkB0
  change k.skew * Real.sin k.angle = c * normalizedKeyScale w at hkB0
  simp only [normalizedKeyScale] at hkA0 hkB0
  rw [← H.volume] at hkB0
  have hkA : k.skew * Real.sin k.angle = (1 / (6 * U)) / normalizedAreaProduct v :=
    key_scale_period hc.ne' (volume_pos v hv).ne' (normalizedAreaProduct_pos hv).ne' hkA0
  have hkB : k.skew * Real.sin k.angle = (1 / (6 * U)) / normalizedAreaProduct w :=
    key_scale_period hc.ne' (volume_pos v hv).ne' (normalizedAreaProduct_pos hw).ne' hkB0
  have hprod := weighted_normalized_product hv H heatEq Gv Gw
  have hscaled := congrArg (fun x : ℝ => (3 * U) ^ 8 * x) hprod
  have hheat : (3 * U) ^ 8 * Gv.q * normalizedAreaProduct v ^ 2 =
      (3 * U) ^ 8 * Gw.q * normalizedAreaProduct w ^ 2 := by
    simpa only [mul_assoc] using hscaled
  exact Geometry.common_heat_count hU (normalizedAreaProduct_pos hv)
    (normalizedAreaProduct_pos hw) hkA hkB hheat

/-- A wave pair with equal Gaussian multiplicities is one of the four pairs in
`EqualMultiplicityWavePair`. -/
theorem wave_equal_multiplicity_cases {a b : SupportLabel} {qa qb : ℝ}
    (hab : WavePair a b) (hqa : MultiplicitySpec a qa) (hqb : MultiplicitySpec b qb)
    (hq : qa = qb) : EqualMultiplicityWavePair a b := by
  rcases supportLabel_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases supportLabel_cases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [WavePair, WaveBasePair, MultiplicitySpec, EqualMultiplicityWavePair,
      EqualMultiplicityBasePair] <;> norm_num at *

/-- Both types of a wave pair are among the five types whose wave trace is evaluated. -/
theorem wave_pair_census {a b : SupportLabel} (hab : WavePair a b) :
    WaveCensusType a ∧ WaveCensusType b := by
  rcases supportLabel_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases supportLabel_cases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [WavePair, WaveBasePair, WaveCensusType]

/-- Two tetrahedra of a wave pair with the same eigenvalues and heat invariants are congruent. The
half-integer powers of the wave trace determine the multiplicities of the keys and the sum of the
constant terms. -/
theorem wave_pair_congruent {v w : Fin 4 → E3} {a b : SupportLabel}
    (peeling : WaveKernelSeparation) (glide : GlideProfileSeparation) (inverse : EqualMultiplicityInverse)
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (ha : a.Holds v) (hb : b.Holds w) (hab : WavePair a b) (hs : SpectrumEqual v w)
    (H : CommonHeatData v w) (heatEq : HeatReadings.heat v = HeatReadings.heat w)
    (Gv : FourContactHeatData v a) (Gw : FourContactHeatData w b)
    (D : WavePairData v w hv hw) : Congruent v w := by
  let i : Fin D.first.rowCount := ⟨0, D.first.rowCount_pos⟩
  let j : Fin D.second.rowCount := ⟨0, D.second.rowCount_pos⟩
  obtain ⟨a₀, c₀, hA, hrowA⟩ := D.first.atFirst
  obtain ⟨a₁, c₁, hB, hrowB⟩ := D.second.atFirst
  have he : eigenvalueSequence v = eigenvalueSequence w := by
    funext n
    exact hs (n + 1) (Nat.succ_pos n)
  have hsignal : halfSignal (eigenvalueSequence v) = halfSignal (eigenvalueSequence w) := by rw [he]
  have atA : halfSignal (eigenvalueSequence v) D.first.clock =
      ∑ i, (D.first.rows i).row.term (fun k => (waveVarying k : WaveGerm)) waveOne :=
    halfSignal_of_row D.first.clock_pos glide hA hrowA
  have atB : halfSignal (eigenvalueSequence w) D.second.clock =
      ∑ j, (D.second.rows j).row.term (fun k => (waveVarying k : WaveGerm)) waveOne :=
    halfSignal_of_row D.second.clock_pos glide hB hrowB
  obtain ⟨hclock, hcnt, hfrozen⟩ := Comparison.compare
    (V := fun k => (waveVarying k : WaveGerm)) (oneG := waveOne) waveOne_ne peeling
    (halfSignal (eigenvalueSequence v)) (halfSignal (eigenvalueSequence w))
    D.first.clock D.second.clock (congrFun hsignal D.first.clock) (congrFun hsignal D.second.clock)
    (fun h => by
      by_cases ht : 0 < D.second.clock
      · obtain ⟨_, hz⟩ := D.first.silent _ ht h
        exact halfSignal_eq_zero_of_halfSeries ht glide hz
      · simp [halfSignal, ht])
    (fun h => by
      by_cases ht : 0 < D.first.clock
      · obtain ⟨_, hz⟩ := D.second.silent _ ht h
        exact halfSignal_eq_zero_of_halfSeries ht glide hz
      · simp [halfSignal, ht])
    Finset.univ Finset.univ (fun i => (D.first.rows i).row) (fun j => (D.second.rows j).row)
    ⟨i, Finset.mem_univ _⟩ ⟨j, Finset.mem_univ _⟩ atA atB
  have hq := (common_key_multiplicity hv hw H heatEq Gv Gw D hclock hcnt).2
  have heq := wave_equal_multiplicity_cases hab Gv.q_spec Gw.q_spec hq
  exact inverse v w hv hw a b ha hb heq H.volume H.surfaceArea H.heatEdge D hclock hcnt hfrozen

/-- Two tetrahedra with the same volume whose outward area vectors have the same Gram matrix, up to
a permutation of the faces, are congruent. -/
theorem congruent_of_outward_gram {v w : Fin 4 → E3}
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (H : CommonHeatData v w) (h : OutwardGramMatch v w) : Congruent v w := by
  obtain ⟨ρ, hρ⟩ := h
  exact Outward.hull_of_outward_gram hv hw H.volume ρ hρ

/-- Two tetrahedra with four contacts, with the same heat trace and heat invariants, are congruent
if their types do not form one of the eleven wave pairs. The two hypotheses
`SingleInsertionGermFormula` and `AcuteSingletonGermFormula` give the coefficient sequences of the
bridge moments for two of the types; they are proved in `HearingTetrahedra.MainTheorem`. -/
theorem congruent_of_not_wavePair {v w : Fin 4 → E3} {a b : SupportLabel}
    (single : HeatPairs.SingleInsertionGermFormula) (acute : HeatPairs.AcuteSingletonGermFormula)
    (hab : ¬ WavePair a b) (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (ha : a.Holds v) (hb : b.Holds w)
    (H : CommonHeatData v w) (heatEq : HeatReadings.heat v = HeatReadings.heat w)
    (Gv : FourContactHeatData v a) (Gw : FourContactHeatData w b) : Congruent v w := by
  rcases pair_cases_exhaustive a b with h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact threeOrders_congruent HeatPairs.threeOrdersPresentation hv hw ha hb H heatEq Gv Gw
    · have hread := complete_germ_reading_second H heatEq Gv Gw (Or.inl rfl) (Or.inl rfl)
      exact congruent_of_outward_gram hv hw H (HeatPairs.singleInsertionGramInverse_of_formula single v w Gv.germ hv hw ha hb
        (Gv.germ_complete (Or.inl rfl)) hread H.volume H.surfaceArea H.radius H.heatEdge)
    · exact congruent_of_outward_gram hv hw H
        (HeatPairs.zeroPairGramInverse v w hv hw ha hb H.volume H.surfaceArea H.radius)
    · have hqa := Gv.q_spec
      have hqb := Gw.q_spec
      norm_num [MultiplicitySpec] at hqa hqb
      have hprod := weighted_normalized_product hv H heatEq Gv Gw
      have hP := normalized_product_of_weighted hv hw Gv Gw (hqa.trans hqb.symm) hprod
      exact congruent_of_outward_gram hv hw H
        (HeatPairs.nonzeroPairGramInverse v w hv hw ha hb hP H.volume H.surfaceArea H.radius H.heatEdge)
    · exact congruent_of_outward_gram hv hw H
        (HeatPairs.orthogonalSingletonGramInverse v w hv hw ha hb H.volume H.surfaceArea H.radius)
    · have hread := complete_germ_reading_second H heatEq Gv Gw (Or.inr rfl) (Or.inr rfl)
      exact congruent_of_outward_gram hv hw H (HeatPairs.acuteSingletonGramInverse_of_formula acute v w Gv.germ hv hw ha hb
        (Gv.germ_complete (Or.inr rfl)) hread H.volume H.surfaceArea H.radius)
  · exact (integer_germ_excluded H heatEq Gv Gw h).elim
  · exact (crelle_pair_excluded hv hw H heatEq Gv Gw h).elim
  · have hqa := Gv.q_spec
    have hqb := Gw.q_spec
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num [MultiplicitySpec] at hqa hqb
      have hprod := weighted_normalized_product hv H heatEq Gv Gw
      have hP := normalized_product_of_weighted hv hw Gv Gw (hqa.trans hqb.symm) hprod
      exact (HeatPairs.pairSingletonEdgeSeparation v w hv hw ha hb hP H.volume H.surfaceArea H.radius H.heatEdge).elim
    · norm_num [MultiplicitySpec] at hqa hqb
      have hprod := weighted_normalized_product hw H.symm heatEq.symm Gw Gv
      have hP := normalized_product_of_weighted hw hv Gw Gv (hqa.trans hqb.symm).symm hprod
      exact (HeatPairs.pairSingletonEdgeSeparation w v hw hv hb ha hP H.volume.symm H.surfaceArea.symm
        H.radius.symm H.heatEdge.symm).elim
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (single_insertion_acute_excluded
        (HeatPairs.singleInsertionAcuteProduct_of_formulas single acute) hv hw ha hb H heatEq Gv Gw).elim
    · exact (single_insertion_acute_excluded
        (HeatPairs.singleInsertionAcuteProduct_of_formulas single acute) hw hv hb ha H.symm heatEq.symm Gw Gv).elim
  · exact (hab h).elim

/-- Two tetrahedra with four contacts, with the same eigenvalues and heat invariants, whose types
form one of the eleven wave pairs, are congruent. The hypothesis `WaveTracePresentations` describes
the wave trace of one tetrahedron at its first active length; it is proved in
`HearingTetrahedra.MainTheorem`. -/
theorem congruent_of_wavePair {v w : Fin 4 → E3} {a b : SupportLabel}
    (waves : WaveTracePresentations) (h : WavePair a b)
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (ha : a.Holds v) (hb : b.Holds w) (hs : SpectrumEqual v w)
    (H : CommonHeatData v w) (heatEq : HeatReadings.heat v = HeatReadings.heat w)
    (Gv : FourContactHeatData v a) (Gw : FourContactHeatData w b) : Congruent v w := by
  have hdomA : a = .pair false → NonzeroPairComparisonDomain v := by
    intro ha'
    have hb' : b ≠ .pair false := by
      intro hb'
      subst a
      subst b
      simp [WavePair, WaveBasePair] at h
    exact nonzeroPair_comparison_domain hv H heatEq Gv Gw ha'
      (wave_q_ge_one_of_not_nonzeroPair (Or.symm h) hb' Gw.q_spec)
  have hdomB : b = .pair false → NonzeroPairComparisonDomain w := by
    intro hb'
    have ha' : a ≠ .pair false := by
      intro ha'
      subst a
      subst b
      simp [WavePair, WaveBasePair] at h
    exact nonzeroPair_comparison_domain hw H.symm heatEq.symm Gw Gv hb'
      (wave_q_ge_one_of_not_nonzeroPair h ha' Gv.q_spec)
  obtain ⟨Av⟩ := waves v a hv (wave_pair_census h).1 ha hdomA
  obtain ⟨Aw⟩ := waves w b hw (wave_pair_census h).2 hb hdomB
  let D : WavePairData v w hv hw := ⟨Av, Aw⟩
  exact wave_pair_congruent Wave.KeySeparation.waveKernelSeparation
    glideProfileSeparation Inverse.equalMultiplicityInverse hv hw ha hb h hs H heatEq Gv Gw D

end HearingTetrahedra.Rigidity
