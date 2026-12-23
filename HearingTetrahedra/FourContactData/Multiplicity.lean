import HearingTetrahedra.FourContactData.ConeSymmetry
import HearingTetrahedra.BridgeGerm.FourContactLeading
import HearingTetrahedra.HeatPairs.TypeData

/-!
# Exact multiplicities of strict and triangle four-contact types

A strict winner has a full gap cone and contributes one.  A triangle winner has three positive
optimal weights, hence one zero weight and a half-space gap cone.  The numbers of maximizing orders therefore give `k + 1` for the type `interior k`, `1/2` for `triangle false`, and `1` for `triangle true`.
-/

noncomputable section

namespace HearingTetrahedra.FourContactData

open HeatPairs MeasureTheory CumulativeOrders ContactTypes TetraGram
open scoped ENNReal RealInnerProductSpace Topology

/-- A row with three positive weights has exactly one zero weight. -/
theorem exists_unique_zero_of_posCount_three {p : Face → Point} (g : Row p)
    (hp : posCount g = 3) : ∃ i, ∀ j, g.weight j = 0 ↔ j = i := by
  classical
  let s := (posSet g)ᶜ
  change (posSet g).card = 3 at hp
  have hc : s.card = 1 := by
    rw [Finset.card_compl, hp]
    rfl
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  refine ⟨i, fun j => ?_⟩
  have hj : j ∈ s ↔ j = i := by rw [hi]; simp
  rw [← hj]
  simp only [s, Finset.mem_compl, posSet, Finset.mem_filter, Finset.mem_univ,
    true_and, not_lt]
  constructor
  · intro hz
    rw [hz]
  · intro hz
    exact le_antisymm hz (g.simplex.1 j)

/-- Every strict type has Gaussian multiplicity equal to its number of
winning rows. -/
theorem coneMultiplicity_strict {v : Face → Point} (hv : AffineIndependent ℝ v)
    {k : Fin 3} (h : Interior v (k.val + 1)) :
    BridgeGerm.coneMultiplicity v hv = (k.val + 1 : ℕ) := by
  classical
  have hfin : ∫⁻ z : Fin 3 → ℝ, BridgeGerm.directionWeight (HeatReadings.step v) z ≠ ⊤ := by
    rw [BridgeGerm.lintegral_directionWeight_faceStep v hv]
    exact ENNReal.ofReal_ne_top
  have hcontrib (j : Fin 3) : BridgeGerm.ContributingRow v j ↔ j ∈ winners v := by
    constructor
    · exact And.left
    · intro hj
      exact ⟨hj, fun i => (certificate v j).touches i (h.2 j hj i)⟩
  have hmass (j : Fin 3) (hj : j ∈ winners v) : BridgeGerm.coneMass (BridgeGerm.rowBall v hv j) = 1 := by
    apply coneMass_eq_one_of_weights_pos _ _ hfin
    intro i
    exact h.2 j hj _
  calc
    BridgeGerm.coneMultiplicity v hv = ∑ j, if j ∈ winners v then 1 else 0 := by
      rw [BridgeGerm.coneMultiplicity]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ winners v
      · rw [if_pos hj, if_pos ((hcontrib j).mpr hj), hmass j hj]
      · rw [if_neg hj, if_neg (fun hc => hj ((hcontrib j).mp hc))]
    _ = (winners v).card := by simp
    _ = (k.val + 1 : ℕ) := by rw [h.1]

/-- The Gaussian multiplicity of S(k+1) satisfies its exact real formula. -/
theorem multiplicitySpec_strict {v : Face → Point} (hv : AffineIndependent ℝ v)
    {k : Fin 3} (h : Interior v (k.val + 1)) :
    Rigidity.MultiplicitySpec (.interior k) (BridgeGerm.coneMultiplicity v hv).toReal := by
  change (BridgeGerm.coneMultiplicity v hv).toReal = (k.val : ℝ) + 1
  rw [coneMultiplicity_strict hv h, ENNReal.toReal_natCast]
  norm_num

/-- Every contributing triangle row has real Gaussian mass one half. -/
theorem coneMass_toReal_triangle {v : Face → Point} (hv : AffineIndependent ℝ v)
    {both : Bool} (h : Triangle v both) {k : Fin 3}
    (hk : BridgeGerm.ContributingRow v k) :
    (BridgeGerm.coneMass (BridgeGerm.rowBall v hv k)).toReal = 1 / 2 := by
  classical
  have hfin : ∫⁻ z : Fin 3 → ℝ, BridgeGerm.directionWeight (HeatReadings.step v) z ≠ ⊤ := by
    rw [BridgeGerm.lintegral_directionWeight_faceStep v hv]
    exact ENNReal.ofReal_ne_top
  have hSig := SupportLabel.signature v hv (.triangle both) h
  have hp : posCount (certificate v k) = 3 := by
    apply hSig.1 k
    simpa only [winners, winSet] using hk.1
  obtain ⟨i, hi⟩ := exists_unique_zero_of_posCount_three (certificate v k) hp
  let j : Face := (finRotate 4).symm i
  apply coneMass_toReal_eq_half_of_unique_zero (by decide : 0 < 3)
    (BridgeGerm.rowBall v hv k) j _ hfin
  intro l
  change (certificate v k).weight (finRotate 4 l) = 0 ↔ l = j
  rw [hi]
  change finRotate 4 l = i ↔ l = (finRotate 4).symm i
  constructor
  · intro hl
    rw [← hl, Equiv.symm_apply_apply]
  · intro hl
    rw [hl, Equiv.apply_symm_apply]

/-- The Gaussian multiplicity is one half for the type `triangle false` and one for the type `triangle true`. -/
theorem multiplicitySpec_triangle {v : Face → Point} (hv : AffineIndependent ℝ v)
    {both : Bool} (h : Triangle v both) :
    Rigidity.MultiplicitySpec (.triangle both) (BridgeGerm.coneMultiplicity v hv).toReal := by
  classical
  have hSig := SupportLabel.signature v hv (.triangle both) h
  have hc := hSig.2.2
  have heq : fullRows (points v) (certificate v) =
      Finset.univ.filter (fun k => BridgeGerm.ContributingRow v k) := by
    ext k
    simp [fullRows, winSet, winners, BridgeGerm.ContributingRow]
  have hcard : (Finset.univ.filter (fun k => BridgeGerm.ContributingRow v k)).card =
      if both then 2 else 1 := by
    rw [← heq]
    exact hc
  have htop (k : Fin 3) :
      (if BridgeGerm.ContributingRow v k then BridgeGerm.coneMass (BridgeGerm.rowBall v hv k)
        else 0) ≠ ⊤ := by
    split_ifs
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (BridgeGerm.coneMass_le_one _)
    · exact ENNReal.zero_ne_top
  rw [BridgeGerm.coneMultiplicity, ENNReal.toReal_sum (fun k _ => htop k)]
  have hsum : (∑ k, (if BridgeGerm.ContributingRow v k then
      BridgeGerm.coneMass (BridgeGerm.rowBall v hv k) else 0).toReal) =
      if both then 1 else 1 / 2 := by
    calc
      (∑ k, (if BridgeGerm.ContributingRow v k then
          BridgeGerm.coneMass (BridgeGerm.rowBall v hv k) else 0).toReal) =
          ∑ k, if BridgeGerm.ContributingRow v k then (1 / 2 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : BridgeGerm.ContributingRow v k
        · rw [if_pos hk, if_pos hk, coneMass_toReal_triangle hv h hk]
        · rw [if_neg hk, if_neg hk]
          simp
      _ = if both then 1 else 1 / 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, hcard]
        cases both <;> norm_num
  cases both <;> simpa [Rigidity.MultiplicitySpec] using hsum

end HearingTetrahedra.FourContactData
