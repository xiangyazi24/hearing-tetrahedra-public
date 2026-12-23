import HearingTetrahedra.ContactTypes.LowContactSupport

/-!
# Low-contact two-support diameter case distinction

On the branch with two positive barycentric weights and no four-contact
sphere, the minimizing chart has its diameter between positions 0 and 1
(singleton orientation) or between positions 0 and 2 (complementary-pair
partition orientation). The sign of the two midpoint guard slacks, together
with the contact-count bound, decides between the strict diameter and the
one-contact boundary case.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- The midpoint inequality `‖X - Z/2‖ ≤ ‖Z‖/2` is equivalent to the
nonnegative complementary dot product `⟪X, Z - X⟫`. -/
theorem midpoint_inner_le_iff (X Z : Point) :
    ‖X - (1 / 2 : ℝ) • Z‖ ≤ ‖Z‖ / 2 ↔ 0 ≤ ⟪X, Z - X⟫ := by
  have hsq : ‖X - (1 / 2 : ℝ) • Z‖ ^ 2 = ‖Z‖ ^ 2 / 4 - ⟪X, Z - X⟫ := by
    rw [norm_sub_sq_real, real_inner_smul_right, half_norm,
      inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  constructor
  · intro h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have h3 : (‖Z‖ / 2) ^ 2 = ‖Z‖ ^ 2 / 4 := by ring
    nlinarith [hsq, h2, h3]
  · intro h
    have h2 : ‖X - (1 / 2 : ℝ) • Z‖ ^ 2 ≤ (‖Z‖ / 2) ^ 2 := by
      have h3 : (‖Z‖ / 2) ^ 2 = ‖Z‖ ^ 2 / 4 := by ring
      nlinarith [hsq, h, h3]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖Z‖ / 2)).mp h2

/-- Equality in the midpoint inequality is exactly vanishing of the
complementary dot product. -/
theorem midpoint_inner_eq_iff (X Z : Point) :
    ‖X - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 ↔ ⟪X, Z - X⟫ = 0 := by
  have hsq : ‖X - (1 / 2 : ℝ) • Z‖ ^ 2 = ‖Z‖ ^ 2 / 4 - ⟪X, Z - X⟫ := by
    rw [norm_sub_sq_real, real_inner_smul_right, half_norm,
      inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  constructor
  · intro h
    have h2 : ‖X - (1 / 2 : ℝ) • Z‖ ^ 2 = (‖Z‖ / 2) ^ 2 := by rw [h]
    have h3 : (‖Z‖ / 2) ^ 2 = ‖Z‖ ^ 2 / 4 := by ring
    nlinarith [hsq, h2, h3]
  · intro h
    apply le_antisymm
    · exact (midpoint_inner_le_iff X Z).mpr (by rw [h])
    · have h2 : (‖Z‖ / 2) ^ 2 ≤ ‖X - (1 / 2 : ℝ) • Z‖ ^ 2 := by
        have h3 : (‖Z‖ / 2) ^ 2 = ‖Z‖ ^ 2 / 4 := by ring
        nlinarith [hsq, h, h3]
      exact (sq_le_sq₀ (by positivity : 0 ≤ ‖Z‖ / 2) (norm_nonneg _)).mp h2

/-- Two positive support coordinates and no four-contact sphere give one of
the four low-contact two-support geometries. -/
theorem diameter_cases_of_twoSupport
    {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hn : ¬ FourOn v) {k : Fin 3} (hk : k ∈ winners v)
    (hp : posCount (certificate v k) = 2) :
    PairDiameter v ∨ SingletonDiameter v ∨
      SingletonOneContact v ∨ PairOneZero v := by
  classical
  obtain ⟨a, b, hne, ha, hb, hz⟩ := twoSupport_of_posCount_eq_two hp
  obtain ⟨σ, d, w, hd, hr, hw0, hwd, _hzero, hM, hrlen, hcount⟩ :=
    diameter_chart_of_pair_contacts v hv k a b hne ha hb hz
  have hcnt := winner_contact_two_or_three hv hn hk
  let q := supportChart (steps v) σ
  rcases hd with hd | hd
  · -- Singleton orientation: the diameter is between chart positions 0 and 1.
    let u : Face → Point := steps v ∘ σ
    let g : ∀ i, Row (CumulativeOrders.cumulativeOrdersOfSteps u i) :=
      fun i => Classical.choice (row_exists (CumulativeOrders.cumulativeOrdersOfSteps u i))
    obtain ⟨Hfour, Hbound⟩ := chart_reading v hv σ g
    change FourOn v ↔ FullAtMax (CumulativeOrders.cumulativeOrdersOfSteps u) g at Hfour
    have hR : (certificate v k).radius = ‖u 0‖ / 2 := by
      rw [← hr, hrlen, hd]
      simp [supportChart, u]
    have hle (i : Fin 3) : (g i).radius ≤ ‖u 0‖ / 2 :=
      (Hbound k hk i).trans_eq hR
    have hbal : u 0 + u 1 + u 2 + u 3 = 0 := by
      simpa only [u, Function.comp_apply] using relabel_balance v σ
    have E : CumulativeOrders.cumulativeOrdersOfSteps u = incidentRows u := cumulative_incident u hbal
    obtain ⟨guards, readout⟩ := incident_transport u _ E g
    obtain ⟨hb, hc, hdg⟩ := guards hle
    have hnotFull : ¬ FullAtMax (CumulativeOrders.cumulativeOrdersOfSteps u) g := by
      intro HF
      exact hn (Hfour.mpr HF)
    have hnoPairs : ¬ ((excess (u 0) (u 1) = 0 ∧ excess (u 0) (u 2) = 0) ∨
        (excess (u 0) (u 1) = 0 ∧ excess (u 0) (u 3) = 0) ∨
        (excess (u 0) (u 2) = 0 ∧ excess (u 0) (u 3) = 0)) := by
      intro H
      exact hnotFull ((readout hb hc hdg).mpr H)
    have hs01 : Fin.succ (0 : Fin 3) = (1 : Face) := by decide
    have hs12 : Fin.succ (1 : Fin 3) = (2 : Face) := by decide
    have hs23 : Fin.succ (2 : Fin 3) = (3 : Face) := by decide
    let e : Fin 3 → ℝ := fun i => excess (steps v (σ 0)) (steps v (σ i.succ))
    have e0 : e 0 = excess (u 0) (u 1) := by
      simp [e, u, Function.comp_apply, hs01]
    have e1 : e 1 = excess (u 0) (u 2) := by
      simp [e, u, Function.comp_apply, hs12]
    have e2 : e 2 = excess (u 0) (u 3) := by
      simp [e, u, Function.comp_apply, hs23]
    have hguard : ∀ i : Fin 3, e i ≤ 0 := by
      intro i
      fin_cases i
      · change e 0 ≤ 0
        rw [e0]
        exact hb
      · change e 1 ≤ 0
        rw [e1]
        exact hc
      · change e 2 ≤ 0
        rw [e2]
        exact hdg
    have hnoDistinct : ∀ i j : Fin 3, i ≠ j → ¬ (e i = 0 ∧ e j = 0) := by
      intro i j hij H
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hnoPairs (Or.inl ⟨by simpa [e0] using H.1, by simpa [e1] using H.2⟩)
      · exact hnoPairs (Or.inr (Or.inl
          ⟨by simpa [e0] using H.1, by simpa [e2] using H.2⟩))
      · exact hnoPairs (Or.inl ⟨by simpa [e0] using H.2, by simpa [e1] using H.1⟩)
      · exact hij rfl
      · exact hnoPairs (Or.inr (Or.inr
          ⟨by simpa [e1] using H.1, by simpa [e2] using H.2⟩))
      · exact hnoPairs (Or.inr (Or.inl
          ⟨by simpa [e0] using H.2, by simpa [e2] using H.1⟩))
      · exact hnoPairs (Or.inr (Or.inr
          ⟨by simpa [e1] using H.2, by simpa [e2] using H.1⟩))
      · exact hij rfl
    by_cases hall : ∀ i : Fin 3, e i < 0
    · refine Or.inr (Or.inl ⟨σ, ?_⟩)
      intro i
      simpa only [e] using hall i
    · obtain ⟨i, hi⟩ := not_forall.mp hall
      have hzi : e i = 0 := le_antisymm (hguard i) (not_lt.mp hi)
      refine Or.inr (Or.inr (Or.inl ⟨σ, ?_, ?_⟩))
      · intro j
        simpa only [e] using hguard j
      · refine ⟨i, ?_, ?_⟩
        · simpa only [e] using hzi
        · intro j hj
          have hzj : e j = 0 := by simpa only [e] using hj
          by_contra hne
          exact hnoDistinct j i hne ⟨hzj, hzi⟩
  · -- Partition orientation: the diameter is between chart positions 0 and 2.
    let s0 := steps v (σ 0)
    let s1 := steps v (σ 1)
    let s2 := steps v (σ 2)
    let s3 := steps v (σ 3)
    have hbal : s0 + s1 + s2 + s3 = 0 := by
      simpa only [s0, s1, s2, s3] using relabel_balance v σ
    have hM2 : mean q w.weight = (1 / 2 : ℝ) • (s0 + s1) := by
      change mean (supportChart (steps v) σ) w.weight = _
      rw [hM, hd]
      simp [supportChart, s0, s1]
    have hR2 : w.radius = ‖s0 + s1‖ / 2 := by
      rw [hrlen, hd]
      simp [supportChart, s0, s1]
    have hg1 := w.encloses 1
    rw [hM2, hR2] at hg1
    have hg1' : ‖s0 - (1 / 2 : ℝ) • (s0 + s1)‖ ≤ ‖s0 + s1‖ / 2 := by
      simpa [q, supportChart, s0, s1] using hg1
    have hu1 : 0 ≤ ⟪s0, s1⟫ := by
      have h := (midpoint_inner_le_iff s0 (s0 + s1)).mp hg1'
      have he : (s0 + s1) - s0 = s1 := by abel
      rwa [he] at h
    have hg3 := w.encloses 3
    rw [hM2, hR2] at hg3
    have hg3' : ‖(-s2) - (1 / 2 : ℝ) • (s0 + s1)‖ ≤ ‖s0 + s1‖ / 2 := by
      simpa [q, supportChart, s2] using hg3
    have hsum3 : (s0 + s1) - (-s2) = -s3 := by
      have h3 : s3 = -(s0 + s1 + s2) := eq_neg_of_add_eq_zero_right hbal
      rw [h3]
      abel
    have hu2 : 0 ≤ ⟪s2, s3⟫ := by
      have h := (midpoint_inner_le_iff (-s2) (s0 + s1)).mp hg3'
      rw [hsum3] at h
      simpa only [inner_neg_left, inner_neg_right, neg_neg] using h
    have hcontact1 (h1 : ⟪s0, s1⟫ = 0) :
        ‖q 1 - mean q w.weight‖ = w.radius := by
      rw [hM2, hR2]
      have he : (s0 + s1) - s0 = s1 := by abel
      have hzero1 : ⟪s0, (s0 + s1) - s0⟫ = 0 := by rw [he]; exact h1
      have h := (midpoint_inner_eq_iff s0 (s0 + s1)).mpr hzero1
      simpa [q, supportChart, s0] using h
    have hcontact3 (h2 : ⟪s2, s3⟫ = 0) :
        ‖q 3 - mean q w.weight‖ = w.radius := by
      rw [hM2, hR2]
      have hzero3 : ⟪-s2, (s0 + s1) - (-s2)⟫ = 0 := by
        rw [hsum3]
        simp [h2]
      have h := (midpoint_inner_eq_iff (-s2) (s0 + s1)).mpr hzero3
      simpa [q, supportChart, s2] using h
    have both_zero_false : ¬ (⟪s0, s1⟫ = 0 ∧ ⟪s2, s3⟫ = 0) := by
      rintro ⟨z1, z2⟩
      have hall4 : ∀ i : Face, ‖q i - mean q w.weight‖ = w.radius := by
        intro i
        fin_cases i
        · exact w.touches 0 (by rw [hw0]; norm_num)
        · exact hcontact1 z1
        · have hw2 : w.weight 2 = 1 / 2 := by
            rw [← hd]
            exact hwd
          exact w.touches 2 (by rw [hw2]; norm_num)
        · exact hcontact3 z2
      have hcard : rowContactCount w = 4 := by
        change (Finset.univ.filter (fun i : Face =>
          ‖q i - mean q w.weight‖ = w.radius)).card = 4
        have hflt : (Finset.univ.filter (fun i : Face =>
            ‖q i - mean q w.weight‖ = w.radius)) = Finset.univ := by
          ext i
          simp [hall4 i]
        rw [hflt]
        simp
      have h4 : contactCount v k = 4 := by
        rw [← hcount]
        exact hcard
      rw [h4] at hcnt
      rcases hcnt with h2 | h3 <;> omega
    by_cases z1 : ⟪s0, s1⟫ = 0
    · by_cases z2 : ⟪s2, s3⟫ = 0
      · exact False.elim (both_zero_false ⟨z1, z2⟩)
      · exact Or.inr (Or.inr (Or.inr
          ⟨σ, Or.inl ⟨z1, lt_of_le_of_ne hu2 (Ne.symm z2)⟩⟩))
    · have hpos1 : 0 < ⟪s0, s1⟫ := lt_of_le_of_ne hu1 (Ne.symm z1)
      by_cases z2 : ⟪s2, s3⟫ = 0
      · exact Or.inr (Or.inr (Or.inr ⟨σ, Or.inr ⟨hpos1, z2⟩⟩))
      · have hpos2 : 0 < ⟪s2, s3⟫ := lt_of_le_of_ne hu2 (Ne.symm z2)
        exact Or.inl ⟨σ, hpos1, hpos2⟩

end HearingTetrahedra.ContactTypes
