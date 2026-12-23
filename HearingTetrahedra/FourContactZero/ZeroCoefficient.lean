import HearingTetrahedra.BridgeGerm.CompleteGerm
import HearingTetrahedra.FourContactData.IntegerSpecs
import HearingTetrahedra.FourContactZero.ClusterSum

/-!
# The types without a first integer coefficient

For the strict types, the triangle with two contacts, both diameter partitions and the diameter with three
orthogonal neighbors, the number of maximizing rows equals the number of maximizing rows with four contacts.
Every order of maximal radius therefore has all its cumulative points on the sphere, the directions of
coincident labels are orthogonal, and the first integer coefficient of the germ vanishes.

-/

noncomputable section

open Filter MeasureTheory
open HearingTetrahedra.TetraGram HearingTetrahedra.BridgeLaw HearingTetrahedra.ContactTypes
open scoped Topology

namespace HearingTetrahedra.FourContactZero

open BridgeGerm

/-- For the types without a first integer coefficient every maximizing row has four contacts. -/
theorem contributingRow_of_mem_winners {v : Face → Point} (hv : AffineIndependent ℝ v)
    {l : SupportLabel} (hl : Rigidity.ZeroIntegerType l) (h : l.Holds v) {k : Fin 3}
    (hk : k ∈ winners v) : ContributingRow v k := by
  classical
  obtain ⟨-, hm, hc⟩ := SupportLabel.signature v hv l h
  have hcard : l.m = l.c := by
    match l, hl with
    | .interior _, _ => rfl
    | .triangle true, _ => rfl
    | .pair _, _ => rfl
    | .single true, _ => rfl
  have hsub : fullRows (points v) (certificate v) ⊆ winSet (points v) (certificate v) :=
    fun k hk => (mem_fullRows.mp hk).1
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hm, hc, hcard])
  have hk' : k ∈ winSet (points v) (certificate v) := by simpa [winners, winSet] using hk
  exact ⟨hk, (mem_fullRows.mp (heq ▸ hk')).2⟩

/-- A ball with full contact has no slack. -/
theorem slack_eq_zero_of_hasFullContact {n : ℕ} {a : Fin (n + 1) → Point}
    {σ : Equiv.Perm (Fin n)} {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} {R : ℝ}
    (h : HasFullContact B R) (k : Fin (n + 1)) : B.slack k = 0 := by
  by_cases hw : B.weight k = 0
  · exact h.2 k hw
  · exact B.slack_eq_zero (B.weight_pos hw)

/-- A representative order of maximal radius comes from a maximizing row. -/
theorem mem_winners_of_radius_eq {v : Face → Point} (hv : AffineIndependent ℝ v) {k : Fin 3}
    (h : (rowBall v hv k).radius = Rigidity.cumulativeRadius v) : k ∈ winners v := by
  classical
  have hV := volume_pos v hv
  rw [radius_rowBall, Rigidity.cumulativeRadius, div_left_inj' (by positivity)] at h
  rw [winners, Finset.mem_filter]
  refine ⟨Finset.mem_univ k, fun j => ?_⟩
  rw [h]
  fin_cases j <;> simp

/-- The steps of the types without a first integer coefficient have orthogonal contacts. -/
theorem orthogonalContacts_faceStep {v : Face → Point} (hv : AffineIndependent ℝ v)
    {l : SupportLabel} (hl : Rigidity.ZeroIntegerType l) (h : l.Holds v) :
    OrthogonalContacts (HeatReadings.step v) (Rigidity.cumulativeRadius v) := by
  refine orthogonalContacts_of_full (sum_faceStep v hv) (linearIndependent_faceStep v hv)
    (orderBall v hv) (radius_orderBall_le v hv) fun σ hσ => ?_
  obtain ⟨⟨k, o⟩, rfl⟩ := orderEquiv.surjective σ
  rw [orderBall_apply] at hσ ⊢
  have hfull (hr : (rowBall v hv k).radius = Rigidity.cumulativeRadius v) :
      HasFullContact (rowBall v hv k) (Rigidity.cumulativeRadius v) :=
    (hasFullContact_rowBall v hv k).mpr
      (contributingRow_of_mem_winners hv hl h (mem_winners_of_radius_eq hv hr))
  cases o
  · exact slack_eq_zero_of_hasFullContact (hfull hσ)
  · exact slack_eq_zero_of_hasFullContact
      ((hasFullContact_reversedBall (sum_faceStep v hv) (rowBall v hv k) _).mpr
        (hfull ((radius_reversedBall (sum_faceStep v hv) (rowBall v hv k)).symm.trans hσ)))

/-- **The zero formula.**  Seven of the nine types have no first integer coefficient. -/
theorem zeroIntegerGermFormula : FourContactData.ZeroIntegerGermFormula := by
  intro v l c hl hv h hc
  have h1 := hc 1
  rw [funext (HeatTrace.heat_readings hv).2.2, ← funext (normalizedMoment_faceStep v hv)] at h1
  exact coefficient_one_eq_zero (sum_faceStep v hv) (faceStep_ne_zero v hv)
    (linearIndependent_faceStep v hv) (orderBall v hv) (radius_orderBall_le v hv)
      (orthogonalContacts_faceStep hv hl h) h1

end HearingTetrahedra.FourContactZero
