import HearingTetrahedra.LowContactGerm.ContactCount
import HearingTetrahedra.BridgeGerm.CompleteGerm
import HearingTetrahedra.ContactRate.BridgeMoments
import HearingTetrahedra.HeatTrace.BridgeReading
import HearingTetrahedra.LowContact.Reduction

/-!
# The leading coefficient of the complete germ

The two-sided growth of the bridge moments at dyadic times shows that the
coefficients of a complete germ vanish before the index `4 - r`, where `r` is
the contact count, and that the coefficient with this index is positive.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open Filter TetraGram CumulativeOrders ContactTypes ContactRate
open scoped Topology

/-- Vanishing coefficients do not change the residual, apart from its scale. -/
private theorem residual_of_zero (u c : ℕ → ℝ) (j : ℕ) (h : ∀ i < j, c i = 0) (n : ℕ) :
    BridgeCoefficient.residual u c j n = √((n : ℝ) + 1) ^ j * u n := by
  induction j with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ j ih =>
    change √((n : ℝ) + 1) * (BridgeCoefficient.residual u c j n - c j) = _
    rw [ih fun i hi => h i (hi.trans j.lt_succ_self), h j j.lt_succ_self]
    ring

/-- The scaled bridge moments at dyadic times have the order `t ^ ((r - 4) / 2)`. -/
private theorem dyadic_bounds {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hr : winningContactCount v ≤ 4) :
    ∃ a b : ℝ, 0 < a ∧ ∀ e : ℕ,
      a ≤ √((2 : ℝ) ^ e) ^ (4 - winningContactCount v) *
        BridgeCoefficient.scaledBridge (Rigidity.cumulativeRadius v)
          (HeatReadings.readMoment (HeatReadings.heat v)) (2 ^ e - 1) ∧
      √((2 : ℝ) ^ e) ^ (4 - winningContactCount v) *
        BridgeCoefficient.scaledBridge (Rigidity.cumulativeRadius v)
          (HeatReadings.readMoment (HeatReadings.heat v)) (2 ^ e - 1) ≤ b := by
  obtain ⟨a, b, ha, -, h⟩ := bridgeMoment_rate v hv
  refine ⟨a, b, ha, fun e => ?_⟩
  obtain ⟨h1, h2⟩ := h e
  obtain ⟨r, hrr⟩ : ∃ r, r = winningContactCount v := ⟨_, rfl⟩
  have hnat : 2 ^ e - 1 + 1 = 2 ^ e := Nat.sub_add_cancel Nat.one_le_two_pow
  have hcast : (((2 ^ e - 1 : ℕ) : ℝ) + 1) = 2 ^ e := by exact_mod_cast hnat
  have ht : (0 : ℝ) < 2 ^ e := by positivity
  have hM : HeatReadings.readMoment (HeatReadings.heat v) (2 ^ e) = bridgeMoment v (2 ^ e) :=
    (HeatTrace.heat_readings hv).2.2 _
  unfold contactScale at h1 h2
  unfold BridgeCoefficient.scaledBridge
  dsimp only
  rw [hcast, hnat, hM]
  rw [← hrr] at h1 h2 hr ⊢
  push_cast at h1 h2
  obtain ⟨s, hs⟩ : ∃ s, s = √((2 : ℝ) ^ e) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.mpr ht
  have hpow : ((2 : ℝ) ^ e) ^ (((r : ℝ) + 1) / 2) = s ^ (r + 1) := by
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast (((2 : ℝ) ^ e) ^ (1 / 2 : ℝ)) (r + 1),
      ← Real.rpow_mul ht.le]
    congr 1
    push_cast
    ring
  rw [hpow] at h1 h2
  rw [← hs]
  have hE := Real.exp_pos ((2 : ℝ) ^ e * Rigidity.cumulativeRadius v ^ 2)
  have hE' : Real.exp (-(Rigidity.cumulativeRadius v ^ 2) * 2 ^ e) =
      (Real.exp ((2 : ℝ) ^ e * Rigidity.cumulativeRadius v ^ 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hform : s ^ (4 - r) * (Real.exp (-(Rigidity.cumulativeRadius v ^ 2) * 2 ^ e) *
      bridgeMoment v (2 ^ e) / s ^ 5) =
      bridgeMoment v (2 ^ e) /
        (Real.exp ((2 : ℝ) ^ e * Rigidity.cumulativeRadius v ^ 2) * s ^ (r + 1)) := by
    have h5 : s ^ 5 = s ^ (4 - r) * s ^ (r + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hE', h5]
    field_simp
  rw [hform]
  exact ⟨(le_div_iff₀ (by positivity)).mpr h1, (div_le_iff₀ (by positivity)).mpr h2⟩

/-- **The leading coefficient.** The growth of the moments gives the leading term of the
complete germ of every low-contact geometry. -/
theorem leadingGerm : LowContact.LeadingGerm := by
  intro v l hv hn hl
  obtain ⟨c, hc⟩ := BridgeGerm.exists_completeGermReading v hv
  have hr : winningContactCount v = l.support := winningContactCount_of_label hv hn hl
  have hr4 : winningContactCount v ≤ 4 := by
    rw [hr]
    cases l <;> decide
  obtain ⟨a, b, ha, hab⟩ := dyadic_bounds hv hr4
  rw [hr] at hab
  have hsub : Tendsto (fun e : ℕ => 2 ^ e - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun e => ?_) tendsto_id
    have := (Nat.lt_two_pow_self (n := e))
    change e ≤ 2 ^ e - 1
    omega
  have hcast (e : ℕ) : (((2 ^ e - 1 : ℕ) : ℝ) + 1) = 2 ^ e := by
    exact_mod_cast Nat.sub_add_cancel (Nat.one_le_two_pow (n := e))
  have hs : Tendsto (fun e : ℕ => √((2 : ℝ) ^ e)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hzero : ∀ j < 4 - l.support, c j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have h1 := (hc j).comp hsub
      have h2 : Tendsto (fun e : ℕ => b * (√((2 : ℝ) ^ e) ^ (4 - l.support - j))⁻¹) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hj)).comp hs).inv_tendsto_atTop.const_mul b
        rwa [mul_zero] at this
      refine tendsto_nhds_unique h1 (squeeze_zero (fun e => ?_) (fun e => ?_) h2)
      · rw [Function.comp_apply, residual_of_zero _ _ _ fun i hi => ih i hi (hi.trans hj), hcast]
        have h3 := ha.trans_le (hab e).1
        have h4 : 0 < √((2 : ℝ) ^ e) := Real.sqrt_pos.mpr (by positivity)
        have h5 := pos_of_mul_pos_right h3 (pow_pos h4 _).le
        positivity
      · rw [Function.comp_apply, residual_of_zero _ _ _ fun i hi => ih i hi (hi.trans hj), hcast]
        have h4 : 0 < √((2 : ℝ) ^ e) := Real.sqrt_pos.mpr (by positivity)
        rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos h4 _), mul_right_comm, ← pow_add,
          Nat.add_sub_cancel' hj.le]
        exact (hab e).2
  refine ⟨c, hc, hzero, ha.trans_le ?_⟩
  refine ge_of_tendsto' ((hc (4 - l.support)).comp hsub) fun e => ?_
  rw [Function.comp_apply, residual_of_zero _ _ _ hzero, hcast]
  exact (hab e).1

end HearingTetrahedra.LowContactGerm
