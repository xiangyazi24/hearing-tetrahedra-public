import HearingTetrahedra.Inverse.RowAssignments
import HearingTetrahedra.Inverse.EqualMultiplicityExchange
import HearingTetrahedra.Inverse.EqualMultiplicityRow
import HearingTetrahedra.Rigidity.Statements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The inverse theorem for equal multiplicities

Two tetrahedra with the same volume, surface area and edge coefficient, and the same first active
length, are congruent if the multiplicities of the keys and the sums of the constant terms of their
rows agree.
-/

noncomputable section

namespace HearingTetrahedra.Inverse

open Matrix WithLp TetraGram AreaNormals ActiveRow GermReading Comparison
open Rigidity
open scoped BigOperators

/-- Congruence of the two vertex hulls. -/
def HullCongruent (v z : Face → Point) : Prop :=
  ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range z)

/-- The cosine of a dihedral angle lies strictly between minus one and one. -/
theorem cos_dihedral_bounds {v : Face → Point} (hv : AffineIndependent ℝ v) {i j : Face}
    (hij : i ≠ j) : -1 < Real.cos (dihedral v i j) ∧ Real.cos (dihedral v i j) < 1 := by
  have h := dihedral_mem_Ioo v hv i j hij
  have hs := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  have ht := Real.sin_sq_add_cos_sq (dihedral v i j)
  have hp := sq_pos_of_pos hs
  constructor <;> nlinarith

/-- The resultant depends only on the active pair of faces. -/
theorem pairResultantSq_of_active {v : Face → Point} (hv : AffineIndependent ℝ v)
    {e ρ : Equiv.Perm Face} (h : SamePair (e 0) (e 1) (ρ 0) (ρ 1)) :
    Cofactor.pairResultantSq v hv e = Cofactor.pairResultantSq v hv ρ := by
  rw [pairResultantSq_active hv e _ rfl, pairResultantSq_active hv ρ _ rfl]
  exact h.apply_eq (fun i j => (faceArea v i + faceArea v j) ^ 2 -
    2 * (faceArea v i * faceArea v j) * (1 + Real.cos (dihedral v i j)))
    (fun i j => by rw [dihedral_comm, add_comm (faceArea v i), mul_comm (faceArea v i)])

/-- The resultant is unchanged when the two pairs are exchanged. -/
theorem pairResultantSq_of_mirror {v : Face → Point} (hv : AffineIndependent ℝ v)
    {e ρ : Equiv.Perm Face} (h : SamePair (e 0) (e 1) (ρ 2) (ρ 3)) :
    Cofactor.pairResultantSq v hv e = Cofactor.pairResultantSq v hv ρ := by
  rw [pairResultantSq_active hv e _ rfl, pairResultantSq_mirror hv ρ _ rfl]
  exact h.apply_eq (fun i j => (faceArea v i + faceArea v j) ^ 2 -
    2 * (faceArea v i * faceArea v j) * (1 + Real.cos (dihedral v i j)))
    (fun i j => by rw [dihedral_comm, add_comm (faceArea v i), mul_comm (faceArea v i)])

/-- Equal face areas in two labelings and a common resultant of the first pair
give congruence. -/
theorem congruent_of_areas_and_resultant {v z : Face → Point}
    (hv : AffineIndependent ℝ v) (hz : AffineIndependent ℝ z)
    (hV : volume v = volume z) (hE : heatEdge v = heatEdge z) (e f : Equiv.Perm Face)
    (ha : ∀ i, faceArea v (e i) = faceArea z (f i))
    (hR : Cofactor.pairResultantSq v hv e = Cofactor.pairResultantSq z hz f) :
    HullCongruent v z := by
  apply PairedAreas.congruent_of_paired_areas hv hz hV hE e f ha
  unfold Cofactor.pairResultantSq at hR
  rw [ha 0, ha 1] at hR
  linarith

/-- The two rows share a period, volume and key; their resultants agree. -/
theorem pairResultantSq_eq_of_common_key {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z} {L : ℝ} {hL : 0 < L}
    (P : PhysicalRow v hv L hL) (Q : PhysicalRow z hz L hL) (hV : volume v = volume z)
    (hkey : P.row.key = Q.row.key) :
    Cofactor.pairResultantSq v hv P.ρ = Cofactor.pairResultantSq z hz Q.ρ := by
  rw [pairResultantSq_eq_key, pairResultantSq_eq_key, hV, hkey]

/-- A common period, volume and key give a common normalized area product. -/
theorem normalizedAreaProduct_eq_of_common_key {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z} {L : ℝ} {hL : 0 < L}
    (P : PhysicalRow v hv L hL) (Q : PhysicalRow z hz L hL) (hV : volume v = volume z)
    (hkey : P.row.key = Q.row.key) : normalizedAreaProduct v = normalizedAreaProduct z := by
  have h1 := P.key_law
  have h2 := Q.key_law
  rw [hkey] at h1
  have hc : (2 / L) ≠ 0 := (div_pos two_pos hL).ne'
  have h := mul_left_cancel₀ hc (h1.symm.trans h2)
  unfold normalizedKeyScale at h
  rw [← hV] at h
  have hn : (1 : ℝ) / (6 * volume v) ≠ 0 :=
    (div_pos one_pos (mul_pos (by norm_num) (volume_pos v hv))).ne'
  rw [div_eq_mul_inv, div_eq_mul_inv] at h
  exact inv_injective (mul_left_cancel₀ hn h)

/-- Two rows of one tetrahedron with the same resultant and active opening
have the same key. -/
theorem key_eq_of_resultant_angle {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P R : PhysicalRow v hv L hL)
    (hQ : P.row.key.Q = R.row.key.Q) (hangle : P.row.key.angle = R.row.key.angle) :
    P.row.key = R.row.key := by
  refine key_eq_of_components hQ ?_ hangle
  have h := P.key_law.trans R.key_law.symm
  rw [hangle] at h
  exact mul_right_cancel₀
    (Real.sin_pos_of_pos_of_lt_pi R.row.key.anglePos R.row.key.angleLt).ne' h

/-- Equal raw resultants on one tetrahedron give equal key resultants. -/
theorem key_Q_eq_of_resultant {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P R : PhysicalRow v hv L hL)
    (h : Cofactor.pairResultantSq v hv P.ρ = Cofactor.pairResultantSq v hv R.ρ) :
    P.row.key.Q = R.row.key.Q := by
  rw [pairResultantSq_eq_key, pairResultantSq_eq_key] at h
  have hc : 0 < 3 * volume v * (2 / L) :=
    mul_pos (mul_pos (by norm_num) (volume_pos v hv)) (div_pos two_pos hL)
  exact mul_left_cancel₀ hc.ne' ((pow_left_inj₀ (mul_pos hc P.row.key.Qpos).le
    (mul_pos hc R.row.key.Qpos).le two_ne_zero).mp h)

/-- Two rows with distinct keys have crossing face partitions, hence a common
labeling: the active pairs are `01` and `02`. -/
theorem exists_crossing_labeling {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P R : PhysicalRow v hv L hL) (hne : P.row.key ≠ R.row.key) :
    ∃ e : Equiv.Perm Face,
      SamePair (e 0) (e 1) (P.ρ 0) (P.ρ 1) ∧ SamePair (e 2) (e 3) (P.ρ 2) (P.ρ 3) ∧
      SamePair (e 0) (e 2) (R.ρ 0) (R.ρ 1) ∧ SamePair (e 1) (e 3) (R.ρ 2) (R.ρ 3) := by
  rcases face_partition_cases P.ρ R.ρ with ⟨h, -⟩ | ⟨h, h'⟩ | h
  · exfalso
    apply hne
    apply key_eq_of_resultant_angle P R
    · exact (key_Q_eq_of_resultant R P (pairResultantSq_of_active hv h)).symm
    · rw [row_key_angle_eq_dihedral, row_key_angle_eq_dihedral]
      exact (h.apply_eq (dihedral v) (dihedral_comm v)).symm
  · exfalso
    apply hne
    have hQ : P.row.key.Q = R.row.key.Q :=
      (key_Q_eq_of_resultant R P (pairResultantSq_of_mirror hv h)).symm
    apply key_eq_of_resultant_angle P R hQ
    have h1 : R.row.key.angle = rowMirrorAngle P := by
      rw [row_key_angle_eq_dihedral, rowMirrorAngle_eq_dihedral]
      exact h.apply_eq (dihedral v) (dihedral_comm v)
    have h2 : rowMirrorAngle R = P.row.key.angle := by
      rw [row_key_angle_eq_dihedral, rowMirrorAngle_eq_dihedral]
      exact h'.apply_eq (dihedral v) (dihedral_comm v)
    have hs : Real.sin (rowMirrorAngle R) = Real.sin (rowMirrorAngle P) := by
      rw [← row_key_mirror_sin, ← row_key_mirror_sin, hQ]
    have hm : rowMirrorAngle R = rowMirrorAngle P := by
      apply Real.strictMonoOn_sin.injOn _ _ hs
      · exact ⟨by linarith [rowMirrorAngle_pos R, Real.pi_pos], rowMirrorAngle_le R⟩
      · exact ⟨by linarith [rowMirrorAngle_pos P, Real.pi_pos], rowMirrorAngle_le P⟩
    rw [← h2, h1, hm]
  · exact h

/-- Common-period area of a face, independent of the row. -/
def periodArea (v : Face → Point) (L : ℝ) (i : Face) : ℝ :=
  (L / 2) * (faceArea v i / (3 * volume v))

/-- Row areas are common-period areas. -/
theorem rowArea_eq_periodArea {v : Face → Point} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (P : PhysicalRow v hv L hL) (i : Face) :
    rowArea P i = periodArea v L (P.ρ i) := rowArea_eq_original P i

/-- Two noncongruent tetrahedra with common volume, surface area and edge
coefficient cannot share two distinct keys at a common period. -/
theorem keys_eq_of_not_congruent {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z} {L : ℝ} {hL : 0 < L}
    (hV : volume v = volume z) (hS : surfaceArea v = surfaceArea z)
    (hE : heatEdge v = heatEdge z) (hnc : ¬HullCongruent v z)
    (P R : PhysicalRow v hv L hL) (Q T : PhysicalRow z hz L hL)
    (hPQ : P.row.key = Q.row.key) (hRT : R.row.key = T.row.key) : P.row.key = R.row.key := by
  by_contra hne
  have hP0 := normalizedAreaProduct_eq_of_common_key P Q hV hPQ
  obtain ⟨e, e1, e2, e3, e4⟩ := exists_crossing_labeling P R hne
  obtain ⟨f', f1, f2, f3, f4⟩ := exists_crossing_labeling Q T (by rwa [← hPQ, ← hRT])
  -- reverse the second labeling, so that its first pairs are the mirror pairs
  let f : Equiv.Perm Face := Fin.revPerm.trans f'
  have rev {a b c d : Face} (h : SamePair a b c d) : SamePair b a c d := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  have g1 : SamePair (f 0) (f 1) (Q.ρ 2) (Q.ρ 3) := rev f2
  have g2 : SamePair (f 2) (f 3) (Q.ρ 0) (Q.ρ 1) := rev f1
  have g3 : SamePair (f 0) (f 2) (T.ρ 2) (T.ρ 3) := rev f4
  have g4 : SamePair (f 1) (f 3) (T.ρ 0) (T.ρ 1) := rev f3
  let A : Face → ℝ := fun i => periodArea v L (e i)
  let B : Face → ℝ := fun i => periodArea z L (f i)
  have sumv {a b c d : Face} (h : SamePair a b c d) :
      periodArea v L a + periodArea v L b = periodArea v L c + periodArea v L d :=
    h.apply_eq (fun i j => periodArea v L i + periodArea v L j) (fun _ _ => add_comm _ _)
  have mulv {a b c d : Face} (h : SamePair a b c d) :
      periodArea v L a * periodArea v L b = periodArea v L c * periodArea v L d :=
    h.apply_eq (fun i j => periodArea v L i * periodArea v L j) (fun _ _ => mul_comm _ _)
  have sumz {a b c d : Face} (h : SamePair a b c d) :
      periodArea z L a + periodArea z L b = periodArea z L c + periodArea z L d :=
    h.apply_eq (fun i j => periodArea z L i + periodArea z L j) (fun _ _ => add_comm _ _)
  have mulz {a b c d : Face} (h : SamePair a b c d) :
      periodArea z L a * periodArea z L b = periodArea z L c * periodArea z L d :=
    h.apply_eq (fun i j => periodArea z L i * periodArea z L j) (fun _ _ => mul_comm _ _)
  have c1 := cross_assignment_swap P Q hnc hPQ hP0 hV hS hE
    (rowMirrorAngle_pos P) (rowMirrorAngle_le P) (rowMirrorAngle_pos Q) (rowMirrorAngle_le Q)
  have c2 := cross_assignment_swap R T hnc hRT hP0 hV hS hE
    (rowMirrorAngle_pos R) (rowMirrorAngle_le R) (rowMirrorAngle_pos T) (rowMirrorAngle_le T)
  have n1 : rowActiveSum P ≠ rowMirrorSum P := by
    intro h
    exact hnc (physical_assignment_congruent_any_order P Q hPQ rfl hV hS hE
      (rowMirrorAngle_pos P) (rowMirrorAngle_le P) (rowMirrorAngle_pos Q) (rowMirrorAngle_le Q)
      (h.trans c1.1) (h.symm.trans c1.2))
  have n2 : rowActiveSum R ≠ rowMirrorSum R := by
    intro h
    exact hnc (physical_assignment_congruent_any_order R T hRT rfl hV hS hE
      (rowMirrorAngle_pos R) (rowMirrorAngle_le R) (rowMirrorAngle_pos T) (rowMirrorAngle_le T)
      (h.trans c2.1) (h.symm.trans c2.2))
  have prodPQ := rowAreaProduct_eq_of_common P Q rfl hP0
  have aP := row_active_pair_product P
  have mP := row_mirror_pair_product P
  have aQ := row_active_pair_product Q
  have mQ := row_mirror_pair_product Q
  have hcos := row_mirror_cos_eq_of_common_key P Q hPQ
    (rowMirrorAngle_pos P) (rowMirrorAngle_le P) (rowMirrorAngle_pos Q) (rowMirrorAngle_le Q)
  rw [← hPQ] at aQ mQ
  rw [← hcos] at mQ
  unfold rowActiveSum rowMirrorSum at c1 c2 n1 n2
  unfold rowAreaProduct at prodPQ
  simp only [rowArea_eq_periodArea] at c1 c2 n1 n2 prodPQ aP mP aQ mQ
  have hbx := cos_dihedral_bounds hv (P.ρ.injective.ne (by decide : (0 : Face) ≠ 1))
  have hby := cos_dihedral_bounds hv (P.ρ.injective.ne (by decide : (2 : Face) ≠ 3))
  rw [← row_key_angle_eq_dihedral] at hbx
  rw [← rowMirrorAngle_eq_dihedral] at hby
  have hpos {u : Face → Point} (hu : AffineIndependent ℝ u) (i : Face) :
      0 < periodArea u L i :=
    mul_pos (div_pos hL two_pos)
      (div_pos (faceArea_pos u hu i) (mul_pos (by norm_num) (volume_pos u hu)))
  have hAB : ∀ i, A i = B i := by
    apply areas_eq_of_exchange (A := A) (B := B) P.row.key.Qpos
      (fun i => hpos hv _) (fun i => hpos hz _) hbx.2 hbx.1 hby.2 hby.1
    · change periodArea v L (e 0) + periodArea v L (e 1) +
        (periodArea v L (e 2) + periodArea v L (e 3)) =
        periodArea z L (f 0) + periodArea z L (f 1) +
          (periodArea z L (f 2) + periodArea z L (f 3))
      rw [sumv e1, sumv e2, sumz g1, sumz g2, c1.1, c1.2]
    · change periodArea v L (e 0) + periodArea v L (e 1) =
        periodArea z L (f 0) + periodArea z L (f 1)
      rw [sumv e1, sumz g1, c1.2]
    · change periodArea v L (e 0) + periodArea v L (e 2) =
        periodArea z L (f 0) + periodArea z L (f 2)
      rw [sumv e3, sumz g3, c2.2]
    · change (periodArea v L (e 0) + periodArea v L (e 1)) ^ 2 - P.row.key.Q ^ 2 =
        2 * (periodArea v L (e 0) * periodArea v L (e 1)) * (1 + Real.cos P.row.key.angle)
      rw [sumv e1, mulv e1, aP]
    · change (periodArea v L (e 2) + periodArea v L (e 3)) ^ 2 - P.row.key.Q ^ 2 =
        2 * (periodArea v L (e 2) * periodArea v L (e 3)) * (1 + Real.cos (rowMirrorAngle P))
      rw [sumv e2, mulv e2, mP]
    · change (periodArea z L (f 0) + periodArea z L (f 1)) ^ 2 - P.row.key.Q ^ 2 =
        2 * (periodArea z L (f 0) * periodArea z L (f 1)) * (1 + Real.cos (rowMirrorAngle P))
      rw [sumz g1, mulz g1, mQ]
    · change (periodArea z L (f 2) + periodArea z L (f 3)) ^ 2 - P.row.key.Q ^ 2 =
        2 * (periodArea z L (f 2) * periodArea z L (f 3)) * (1 + Real.cos P.row.key.angle)
      rw [sumz g2, mulz g2, aQ]
    · change periodArea v L (e 0) * periodArea v L (e 1) *
        (periodArea v L (e 2) * periodArea v L (e 3)) =
        periodArea z L (f 0) * periodArea z L (f 1) *
          (periodArea z L (f 2) * periodArea z L (f 3))
      rw [mulv e1, mulv e2, mulz g1, mulz g2]
      linarith
    · change periodArea v L (e 0) + periodArea v L (e 1) ≠
        periodArea v L (e 2) + periodArea v L (e 3)
      rw [sumv e1, sumv e2]
      exact n1
    · change periodArea v L (e 0) + periodArea v L (e 2) ≠
        periodArea v L (e 1) + periodArea v L (e 3)
      rw [sumv e3, sumv e4]
      exact n2
  apply hnc
  apply congruent_of_areas_and_resultant hv hz hV hE e f
  · intro i
    have h := hAB i
    dsimp only [A, B, periodArea] at h
    rw [← hV] at h
    have h' := mul_left_cancel₀ (div_pos hL two_pos).ne' h
    exact (div_left_inj' (mul_pos (by norm_num : (0 : ℝ) < 3) (volume_pos v hv)).ne').mp h'
  · rw [pairResultantSq_of_active hv e1, pairResultantSq_of_mirror hz g1]
    exact pairResultantSq_eq_of_common_key P Q hV hPQ

/-- A positive multiplicity comes from a row with that key. -/
theorem exists_mem_of_mult_pos {ι : Type*} [DecidableEq Key] {I : Finset ι} {r : ι → Row}
    {k : Key} (h : 0 < mult I r k) : ∃ i ∈ I, (r i).key = k := by
  by_contra! hn
  have hz : mult I r k = 0 := Finset.sum_eq_zero fun i hi => if_neg (hn i hi)
  omega

/-- Every row contributes to the multiplicity of its own key. -/
theorem mult_self_pos {ι : Type*} [DecidableEq Key] {I : Finset ι} {r : ι → Row} {i : ι}
    (hi : i ∈ I) : 0 < mult I r (r i).key := by
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨i, hi, ?_⟩
  rw [if_pos rfl]
  cases (r i).owner <;> norm_num [Slot.weight]

/-- At a common period, equal key multiplicities and equal frozen aggregates of two nonempty
families of physical rows determine the tetrahedron, given its volume, surface area and edge
coefficient. -/
theorem congruent_of_equal_census {v z : Face → Point}
    {hv : AffineIndependent ℝ v} {hz : AffineIndependent ℝ z} {L : ℝ} {hL : 0 < L}
    (hV : volume v = volume z) (hS : surfaceArea v = surfaceArea z)
    (hE : heatEdge v = heatEdge z) [DecidableEq Key] {ι κ : Type*}
    (I : Finset ι) (J : Finset κ)
    (r : ι → PhysicalRow v hv L hL) (p : κ → PhysicalRow z hz L hL)
    (hI : I.Nonempty)
    (hcnt : ∀ k, mult I (fun i => (r i).row) k = mult J (fun j => (p j).row) k)
    (hfrozen : (∑ i ∈ I, frozen (r i).row) = ∑ j ∈ J, frozen (p j).row) :
    HullCongruent v z := by
  by_contra hnc
  obtain ⟨i0, hi0⟩ := hI
  have right (i : ι) (hi : i ∈ I) : ∃ j ∈ J, (p j).row.key = (r i).row.key :=
    exists_mem_of_mult_pos (r := fun j => (p j).row)
      (by rw [← hcnt]; exact mult_self_pos (r := fun i => (r i).row) hi)
  have left (j : κ) (hj : j ∈ J) : ∃ i ∈ I, (r i).row.key = (p j).row.key :=
    exists_mem_of_mult_pos (r := fun i => (r i).row)
      (by rw [hcnt]; exact mult_self_pos (r := fun j => (p j).row) hj)
  obtain ⟨j0, hj0, hij0⟩ := right i0 hi0
  have hkeyI : ∀ i ∈ I, (r i).row.key = (r i0).row.key := by
    intro i hi
    obtain ⟨j, -, hij⟩ := right i hi
    exact keys_eq_of_not_congruent hV hS hE hnc (r i) (r i0) (p j) (p j0) hij.symm hij0.symm
  have hkeyJ : ∀ j ∈ J, (p j).row.key = (r i0).row.key := by
    intro j hj
    obtain ⟨i, hi, hij⟩ := left j hj
    exact hij.symm.trans (hkeyI i hi)
  have hP0 := normalizedAreaProduct_eq_of_common_key (r i0) (p j0) hV hij0.symm
  have hnc' : ¬HullCongruent z v := fun h => hnc (congruent_convexHull_symm h)
  have hweight : totalWeight I (fun i => (r i).row) = totalWeight J (fun j => (p j).row) := by
    rw [← mult_eq_totalWeight I (fun i => (r i).row) (r i0).row.key hkeyI,
      ← mult_eq_totalWeight J (fun j => (p j).row) (r i0).row.key hkeyJ]
    exact hcnt _
  have hfixI : ∀ i ∈ I, (r i).row.fixed.value = (r i0).row.fixed.value := fun i hi =>
    same_side_frozen (r i) (r i0) (p j0) hnc (hkeyI i hi) ((hkeyI i hi).trans hij0.symm)
      hP0 hV hS hE (rowMirrorAngle_pos _) (rowMirrorAngle_le _) (rowMirrorAngle_pos _)
      (rowMirrorAngle_le _) (rowMirrorAngle_pos _) (rowMirrorAngle_le _)
      (row_frozen_angle_nonneg _) (row_frozen_angle_nonneg _)
  have hfixJ : ∀ j ∈ J, (p j).row.fixed.value = (p j0).row.fixed.value := fun j hj =>
    same_side_frozen (p j) (p j0) (r i0) hnc' ((hkeyJ j hj).trans hij0.symm) (hkeyJ j hj)
      hP0.symm hV.symm hS.symm hE.symm (rowMirrorAngle_pos _) (rowMirrorAngle_le _)
      (rowMirrorAngle_pos _) (rowMirrorAngle_le _) (rowMirrorAngle_pos _) (rowMirrorAngle_le _)
      (row_frozen_angle_nonneg _) (row_frozen_angle_nonneg _)
  have hab : (r i0).row.fixed.value = (p j0).row.fixed.value :=
    frozen_value_of_repeated_copies I J (fun i => (r i).row) (fun j => (p j).row)
      (r i0).row.key _ _ hkeyI hkeyJ hfixI hfixJ hweight
      (totalWeight_pos I _ ⟨i0, hi0⟩) hfrozen
  have hpairs := physical_active_area_pair_of_frozen_eq (r i0) (p j0) hij0.symm hab
    (row_frozen_angle_nonneg _) (row_frozen_angle_nonneg _)
  have hactive : rowActiveSum (r i0) = rowActiveSum (p j0) := by
    dsimp only [rowActiveSum]
    simpa only [Multiset.sum_pair] using congrArg Multiset.sum hpairs
  have hswap := cross_assignment_swap (r i0) (p j0) hnc hij0.symm hP0 hV hS hE
    (rowMirrorAngle_pos _) (rowMirrorAngle_le _) (rowMirrorAngle_pos _) (rowMirrorAngle_le _)
  exact hnc (physical_assignment_congruent_any_order (r i0) (p j0) hij0.symm rfl hV hS hE
    (rowMirrorAngle_pos _) (rowMirrorAngle_le _) (rowMirrorAngle_pos _) (rowMirrorAngle_le _)
    hactive ((hswap.1.trans hactive.symm).trans hswap.2))

/-- Two tetrahedra with the same volume, surface area and edge coefficient and the same first active
length are congruent if their rows have the same total multiplicity of every key and the same sum of
the constant terms. -/
theorem equalMultiplicityInverse : Rigidity.EqualMultiplicityInverse := by
  intro v w hv hw a b _ _ _ hV hS hE D
  obtain ⟨⟨L, hL, -, n, r, hn, -, -, -⟩, ⟨M, hM, -, m, p, hm, -, -, -⟩⟩ := D
  intro hclock hcnt hfrozen
  dsimp only at hclock
  subst M
  classical
  exact congruent_of_equal_census hV hS hE Finset.univ Finset.univ r p
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hcnt hfrozen

end HearingTetrahedra.Inverse
