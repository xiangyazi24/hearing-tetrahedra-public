import HearingTetrahedra.CompressedRays

/-! # Gluing local Hamilton legs in a flat tetrahedron

The local lift can change at a contact. All joining equalities are in the
compressed phase space; no equality of incoming and outgoing ordinary
normal covectors is required.
-/

noncomputable section

namespace HearingTetrahedra.Wave.ForbiddenArc

open CompressedRays TetraGram FourFacePaths
open Set Filter
open scoped Topology RealInnerProductSpace

/-- Two local affine lift charts, agreeing at their common compressed phase.
The chart can be the same on both sides. For an interval endpoint the
neighbourhood is relative to the interval. -/
structure LocalHamiltonJoin (v : Tet) (I : Set ℝ) (γ : ℝ → Phase v) (s : ℝ) where
  incoming : Shell v
  outgoing : Shell v
  incoming_eq : piChar incoming = γ s
  outgoing_eq : piChar outgoing = γ s
  charts : ∀ᶠ u in 𝓝[I] s,
    (∃ w : Shell v, w.val = straight incoming.val (u - s) ∧ piChar w = γ u) ∨
    (∃ w : Shell v, w.val = straight outgoing.val (u - s) ∧ piChar w = γ u)

private theorem eventually_straight_lift_in {v : Tet} (z : Shell v) (s : ℝ)
    {U : Set (Phase v)} (hU : U ∈ 𝓝 (piChar z)) :
    ∀ᶠ u in 𝓝 s, ∀ w : Shell v,
      w.val = straight z.val (u - s) → piChar w ∈ U := by
  have hpre : (piChar : Shell v → Phase v) ⁻¹' U ∈ 𝓝 z :=
    (continuous_piChar v).continuousAt hU
  rw [nhds_subtype_eq_comap] at hpre
  have hm : {a : Ambient | ∀ ⦃w : Shell v⦄, w.val = a → piChar w ∈ U} ∈
      𝓝 z.val := Filter.mem_comap'.mp hpre
  have hc : Continuous (fun u : ℝ => straight z.val (u - s)) := by
    unfold straight
    fun_prop
  have ht : Tendsto (fun u : ℝ => straight z.val (u - s)) (𝓝 s) (𝓝 z.val) := by
    have h0 : straight z.val (s - s) = z.val := by simp [straight]
    have h1 : Tendsto (fun u : ℝ => straight z.val (u - s)) (𝓝 s) (𝓝 (straight z.val (s - s))) :=
      hc.tendsto s
    rwa [h0] at h1
  filter_upwards [ht hm] with u hu
  intro w hw
  exact hu hw

/-- Matching compressed endpoints suffice for continuity in the quotient,
even when the ordinary incoming and outgoing covectors differ. -/
theorem LocalHamiltonJoin.continuousWithin {v : Tet} {I : Set ℝ}
    {γ : ℝ → Phase v} {s : ℝ} (H : LocalHamiltonJoin v I γ s) :
    ContinuousWithinAt γ I s := by
  intro U hU
  have hminus : U ∈ 𝓝 (piChar H.incoming) := by rwa [H.incoming_eq]
  have hplus : U ∈ 𝓝 (piChar H.outgoing) := by rwa [H.outgoing_eq]
  show ∀ᶠ u in 𝓝[I] s, γ u ∈ U
  filter_upwards [H.charts,
    (eventually_straight_lift_in H.incoming s hminus).filter_mono nhdsWithin_le_nhds,
    (eventually_straight_lift_in H.outgoing s hplus).filter_mono nhdsWithin_le_nhds]
    with u hu h₁ h₂
  rcases hu with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
  · exact he ▸ h₁ w hw
  · exact he ▸ h₂ w hw

private theorem unique_lift_of_tangent {v : Tet} {z w : Shell v}
    (ht : z.val.2.1 ∈ tangent v z.val.1.1) (h : piChar z = piChar w) :
    z = w := by
  have hes : Same v z.val w.val := Quotient.exact h
  have hn : ‖z.val.2.1‖ ^ 2 = ‖w.val.2.1‖ ^ 2 := by
    rw [z.property.2.2, w.property.2.2, hes.2.2.1]
  have hi := hes.2.2.2 z.val.2.1 ht
  rw [real_inner_self_eq_norm_sq] at hi
  have hz : ‖z.val.2.1 - w.val.2.1‖ = 0 := by
    have hr := norm_sub_sq_real z.val.2.1 w.val.2.1
    nlinarith [norm_nonneg (z.val.2.1 - w.val.2.1)]
  exact Subtype.ext (Prod.ext (Prod.ext hes.1 hes.2.1)
    (Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp hz)) hes.2.2.1))

private theorem hyperbolic_has_normal {v : Tet} {p : Phase v} {z : Shell v}
    (hp : Hyperbolic p) (hz : piChar z = p) :
    ∃ i ∈ faces v z.val.1.1, ⟪grad v i, z.val.2.1⟫ ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have ht : z.val.2.1 ∈ tangent v z.val.1.1 := h
  obtain ⟨a, ha, b, hb, hab⟩ := hp
  exact hab ((unique_lift_of_tangent ht (hz.trans ha.symm)).symm.trans
    (unique_lift_of_tangent ht (hz.trans hb.symm)))

private theorem straight_leaves_face_set {v : Tet} {z w : Shell v}
    {d : ℝ} (hd : d ≠ 0) (hw : w.val = straight z.val d)
    {i : Face} (hi : i ∈ faces v z.val.1.1) (hn : ⟪grad v i, z.val.2.1⟫ ≠ 0) :
    faces v w.val.1.1 ≠ faces v z.val.1.1 := by
  intro h
  have hzero := mem_faces.mp hi
  have hzero' := mem_faces.mp (show i ∈ faces v w.val.1.1 by rwa [h])
  have hdif : w.val.1.1 - z.val.1.1 = (d * (-2 : ℝ)) • z.val.2.1 := by
    rw [hw]
    change (z.val.1.1 + d • ((-2 : ℝ) • z.val.2.1)) - z.val.1.1 =
      (d * (-2 : ℝ)) • z.val.2.1
    rw [add_sub_cancel_left, smul_smul]
  have hb := bary_sub v i w.val.1.1 z.val.1.1
  rw [hzero', hzero, sub_self, hdif, real_inner_smul_right] at hb
  exact (mul_ne_zero (mul_ne_zero hd (by norm_num)) hn) hb.symm

/-- Non-tangent affine lift legs leave the original stratum immediately.
This verifies the hyperbolic clause for the joined curve. -/
theorem LocalHamiltonJoin.hyperbolic_departure {v : Tet} {I : Set ℝ}
    {γ : ℝ → Phase v} {s : ℝ} (H : LocalHamiltonJoin v I γ s)
    (hp : Hyperbolic (γ s)) :
    ∀ᶠ u in 𝓝[I] s, u = s ∨ faces v (space (γ u)) ≠ faces v (space (γ s)) := by
  obtain ⟨i, hi, hni⟩ := hyperbolic_has_normal hp H.incoming_eq
  obtain ⟨j, hj, hnj⟩ := hyperbolic_has_normal hp H.outgoing_eq
  filter_upwards [H.charts] with u hu
  by_cases he : u = s
  · exact Or.inl he
  right
  rcases hu with ⟨w, hw, hπ⟩ | ⟨w, hw, hπ⟩
  · rw [← hπ, ← H.incoming_eq]
    exact straight_leaves_face_set (sub_ne_zero.mpr he) hw hi hni
  · rw [← hπ, ← H.outgoing_eq]
    exact straight_leaves_face_set (sub_ne_zero.mpr he) hw hj hnj

/-- At a unique lift the two affine charts fuse to a single ordinary
Hamilton line. This also supplies the flat open-face clause. -/
theorem LocalHamiltonJoin.glancing_chart {v : Tet} {I : Set ℝ}
    {γ : ℝ → Phase v} {s : ℝ} (H : LocalHamiltonJoin v I γ s)
    (hg : Glancing (γ s)) {z : Shell v} (hz : z ∈ fiber (γ s)) :
    ∀ᶠ u in 𝓝[I] s, ∃ w : Shell v,
      w.val = straight z.val (u - s) ∧ piChar w = γ u := by
  obtain ⟨q, hq, huniq⟩ := hg
  have h₁ : H.incoming = z := (huniq _ H.incoming_eq).trans (huniq _ hz).symm
  have h₂ : H.outgoing = z := (huniq _ H.outgoing_eq).trans (huniq _ hz).symm
  filter_upwards [H.charts] with u hu
  rcases hu with h | h
  · simpa only [h₁] using h
  · simpa only [h₂] using h

/-- A curve admitting matched local affine charts is a compressed
bicharacteristic in the repository's precise interval sense. -/
theorem intervalBrokenRay_of_local_hamilton_joins {v : Tet} {I : Set ℝ}
    {γ : ℝ → Phase v} (hI : I.OrdConnected)
    (hjoin : ∀ s ∈ I, LocalHamiltonJoin v I γ s) : IntervalBrokenRay v I γ := by
  refine ⟨hI, fun s hs => (hjoin s hs).continuousWithin, ?_, ?_, ?_⟩
  · intro s hs hg z hz F
    have hpun : punctured z.val := by
      intro h
      exact z.property.2.1 (congrArg Prod.snd h)
    have hsmooth := ((F.smooth z.val z.property.1 hpun).differentiableAt (by simp)).hasFDerivAt
    have hdiff : HasFDerivAt F.fn (fderiv ℝ F.fn z.val) (straight z.val (s - s)) := by
      simpa [straight] using hsmooth
    have H := (hdiff.comp_hasDerivAt s (straight_deriv z.val s)).hasDerivWithinAt (s := I)
    apply H.congr_of_eventuallyEq_of_mem _ hs
    filter_upwards [(hjoin s hs).glancing_chart hg hz] with u hu
    obtain ⟨w, hw, he⟩ := hu
    rw [← he]
    change F.fn w.val = F.fn (straight z.val (u - s))
    rw [hw]
  · intro s hs hh
    exact (hjoin s hs).hyperbolic_departure hh
  · intro s hs hg _ z hz
    exact (hjoin s hs).glancing_chart hg hz

/-- The physical-time version uses frequency minus one and the Hamilton
parameter relation t = -2s. -/
theorem normalized_of_local_hamilton_joins {v : Tet} {Γ : ℝ → Phase v}
    (sheet : ∀ t, time (Γ t) = t ∧ freq (Γ t) = -1)
    (charts : ∀ s : ℝ, LocalHamiltonJoin v (Set.univ : Set ℝ) (fun u => Γ (-2*u)) s) :
    Normalized v Γ := by
  exact ⟨sheet, intervalBrokenRay_of_local_hamilton_joins ordConnected_univ (fun s _ => charts s)⟩

/-- The ordinary lift determined by a physical position and unit velocity,
on the negative-frequency sheet. -/
def physicalUnitLift (v : Tet) (x u : ℝ → Point)
    (hx : ∀ t, Inside v (x t)) (hu : ∀ t, ‖u t‖ ^ 2 = 1) (t : ℝ) : Shell v :=
  ⟨((x t,t),(u t,-1)), hx t, by norm_num, by simpa using hu t⟩

end HearingTetrahedra.Wave.ForbiddenArc
