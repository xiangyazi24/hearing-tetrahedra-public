import HearingTetrahedra.Wave.RowEvaluation.BandRemainderPieces
import HearingTetrahedra.Wave.RowEvaluation.RemainderTrace
import HearingTetrahedra.Wave.RowEvaluation.SectionRemainderGerm

/-!
# The remainder of a band as a sum of chain traces

The selected weight of a carrier minus the realizations of the end sections at all marks agrees
near the closed tuples of the members away from the ends with a function that does not depend on
the positions near the faces. This function is a finite sum of weights with image models, and
the trace of the difference is the sum of their chain traces.
-/

noncomputable section

open Filter Set Function
open scoped ContDiff Topology BigOperators
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {ι α : Type*} {v : Fin 4 → Point} {L width σ σ₁ ε : ℝ} {z : ι → ℝ → Path}
  {K : Set Path}

/-- The selected weight minus the realizations of the sections at all marks. -/
def sectionRemainder [Fintype α] {m : ℕ} (A : MarkedPoint (m + 1) → ℝ)
    (θ : (Fin (m + 2) → ℝ) → ℝ) (w : α → Fin (m + 2) → MarkedPoint (m + 1) → ℝ) :
    MarkedPoint (m + 1) → ℝ :=
  fun x => A x * θ x.2 - ∑ a, ∑ j, w a j (rotate j x)

section Remainder

variable [Fintype α] {m : ℕ} {θ : (Fin (m + 2) → ℝ) → ℝ} {η : ℝ} {ρ : ℝ → ℝ}
  {X : α → RaySection v L} {A : MarkedPoint (m + 1) → ℝ}
  {w : α → Fin (m + 2) → MarkedPoint (m + 1) → ℝ}

omit [Fintype α] in
/-- Near a closed tuple the weight of a section at a mark vanishes if the joint law vanishes near
the delays, or if the ray shifted to the mark does not pass. -/
private theorem eventually_mark_zero {a : α} {j : Fin (m + 2)}
    (hw : (X a).Realizes ε (rotatedLaw θ j) (w a j)) {y : Path} (hy : y ∈ rays v L)
    {x : MarkedPoint (m + 1)} (hsum : ∑ l, x.2 l = L) (hv : PeriodicTrace.Visits y x)
    (h : x.2 ∉ tsupport θ ∨ timeShift y (markTime x.2 j) ∉ (X a).passing) :
    ∀ᶠ u in 𝓝 x, w a j (rotate j u) = 0 := by
  have hcont : Continuous (rotate (m := m + 1) j) := by
    unfold rotate
    fun_prop
  have hper : Function.Periodic y (∑ l, x.2 l) := hsum ▸ PeriodicRay.periodic hy
  have hvr := visits_rotate hper hv j
  have htot : ∑ l, (rotate j x).2 l = L := by
    rw [← hsum]
    exact Equiv.sum_comp (Equiv.addRight j) x.2
  have hray : timeShift y (markTime x.2 j) ∈ rays v L := periodicRay_shiftPath hy _
  by_cases hp : timeShift y (markTime x.2 j) ∈ (X a).passing
  swap
  · have h1 := hcont.continuousAt.eventually
      (hw.other _ _ (((X a).cover hray).resolve_left hp) hvr htot)
    exact h1.mono fun u hu => hu
  have h1 := hcont.continuousAt.eventually (hw.passing _ _ hp hvr htot)
  have h2 : ∀ᶠ u : MarkedPoint (m + 1) in 𝓝 x, θ u.2 = 0 :=
    (continuous_snd.tendsto x).eventually
      (notMem_tsupport_iff_eventuallyEq.mp (h.resolve_right fun h => h hp))
  filter_upwards [h1, h2] with u hu hu'
  have h3 : rotatedLaw θ j (rotate j u).2 = θ u.2 := by
    change θ (fun i => u.2 (i - j + j)) = θ u.2
    simp only [sub_add_cancel]
  rw [hu, h3, hu', zero_mul]

/-- The remainder vanishes near closed tuples with delays outside the support of the law. -/
theorem eventually_sectionRemainder_zero_of_notMem
    (hw : ∀ a j, (X a).Realizes ε (rotatedLaw θ j) (w a j)) {y : Path} (hy : y ∈ rays v L)
    {x : MarkedPoint (m + 1)} (hsum : ∑ l, x.2 l = L) (hv : PeriodicTrace.Visits y x) (h : x.2 ∉ tsupport θ) :
    sectionRemainder A θ w =ᶠ[𝓝 x] 0 := by
  have h1 : ∀ᶠ u : MarkedPoint (m + 1) in 𝓝 x, θ u.2 = 0 :=
    (continuous_snd.tendsto x).eventually (notMem_tsupport_iff_eventuallyEq.mp h)
  have h2 : ∀ᶠ u in 𝓝 x, ∀ a j, w a j (rotate j u) = 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun j =>
      eventually_mark_zero (hw a j) hy hsum hv (Or.inl h)
  filter_upwards [h1, h2] with u hu hu'
  simp [sectionRemainder, hu, hu']

/-- The remainder vanishes near closed tuples of rays outside the carrier. -/
theorem eventually_sectionRemainder_zero_of_notMem_carrier
    (hA : Selects v L K θ A) (hw : ∀ a j, (X a).Realizes ε (rotatedLaw θ j) (w a j)) {η₀ : ℝ}
    (hgap : ∀ s ∈ tsupport θ, ∀ j, 0 < s j ∧ s j ≤ η₀)
    (hpass : ∀ a, ∀ y ∈ (X a).passing, y ∉ K → ∀ s ∈ Icc 0 η₀,
      (X a).base =ᶠ[𝓝 (y 0, y s)] 0)
    (hKshift : ∀ y c, timeShift y c ∈ K → y ∈ K) {y : Path}
    (hy : y ∈ rays v L) (hyK : y ∉ K) {x : MarkedPoint (m + 1)} (hsum : ∑ l, x.2 l = L)
    (hv : PeriodicTrace.Visits y x) : sectionRemainder A θ w =ᶠ[𝓝 x] 0 := by
  by_cases h : x.2 ∈ tsupport θ
  swap
  · exact eventually_sectionRemainder_zero_of_notMem hw hy hsum hv h
  have h1 := hA.zero x ⟨h, hsum, y, ⟨hy, hyK⟩, hv⟩
  have h2 : ∀ᶠ u in 𝓝 x, ∀ a j, w a j (rotate j u) = 0 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun j => ?_
    by_cases hp : timeShift y (markTime x.2 j) ∈ (X a).passing
    swap
    · exact eventually_mark_zero (hw a j) hy hsum hv (Or.inr hp)
    have hcont : Continuous (rotate (m := m + 1) j) := by
      unfold rotate
      fun_prop
    have hper : Function.Periodic y (∑ l, x.2 l) := hsum ▸ PeriodicRay.periodic hy
    have hvr := visits_rotate hper hv j
    have htot : ∑ l, (rotate j x).2 l = L := by
      rw [← hsum]
      exact Equiv.sum_comp (Equiv.addRight j) x.2
    have hsj := hgap _ h j
    have h3 := hcont.continuousAt.eventually ((hw a j).passing _ _ hp hvr htot)
    have h4 := hpass a _ hp (fun hm => hyK (hKshift _ _ hm)) (x.2 j) ⟨hsj.1.le, hsj.2⟩
    have hfirst : (timeShift y (markTime x.2 j) 0, timeShift y (markTime x.2 j) (x.2 j)) =
        (x.1 j, x.1 (j + 1)) := by
      have h5 := hvr 1
      have h6 : markTime (rotate j x).2 1 = x.2 j := by
        rw [markTime_one]
        change x.2 (0 + j) = x.2 j
        rw [zero_add]
      rw [h6] at h5
      change x.1 (1 + j) = y (x.2 j + markTime x.2 j) at h5
      rw [add_comm 1 j] at h5
      rw [timeShift_apply, timeShift_apply, zero_add, ← h5, ← hv j]
    rw [hfirst] at h4
    have hpair : Continuous fun u : MarkedPoint (m + 1) => (u.1 j, u.1 (j + 1)) :=
      ((continuous_apply j).comp continuous_fst).prodMk
        ((continuous_apply (j + 1)).comp continuous_fst)
    filter_upwards [h3, (hpair.tendsto x).eventually h4] with u hu hu'
    have h7 : firstTwo (rotate j u) = (u.1 j, u.1 (j + 1)) := by
      change (u.1 (0 + j), u.1 (1 + j)) = _
      rw [zero_add, add_comm 1 j]
    rw [hu, h7, hu', Pi.zero_apply, mul_zero]
  filter_upwards [h1, h2] with u hu hu'
  simp [sectionRemainder, hu, hu']

/-- The remainder is smooth with compact support and positive delays. -/
theorem sectionRemainder_test (hθ : Sampling θ ρ η) (hA : Selects v L K θ A)
    (hw : ∀ a j, (X a).Realizes ε (rotatedLaw θ j) (w a j)) :
    ContDiff ℝ ∞ (sectionRemainder A θ w) ∧ HasCompactSupport (sectionRemainder A θ w) ∧
      ∀ x ∈ tsupport (sectionRemainder A θ w), ∀ j, 0 < x.2 j := by
  have hrot (j : Fin (m + 2)) : ∃ e : MarkedPoint (m + 1) ≃ₜ MarkedPoint (m + 1),
      ∀ x, e x = rotate j x := by
    refine ⟨⟨⟨rotate j, rotate (-j), fun x => ?_, fun x => ?_⟩, ?_, ?_⟩, fun x => rfl⟩
    · simp [rotate, add_assoc]
    · simp [rotate, add_assoc]
    all_goals
      change Continuous (rotate (m := m + 1) _)
      unfold rotate
      fun_prop
  have hrs (j : Fin (m + 2)) : ContDiff ℝ ∞ (rotate (m := m + 1) j) := by
    unfold rotate
    exact (contDiff_pi.mpr fun l => (contDiff_apply ℝ Point (l + j)).comp contDiff_fst).prodMk
      (contDiff_pi.mpr fun l => (contDiff_apply ℝ ℝ (l + j)).comp contDiff_snd)
  set W : α × Fin (m + 2) → MarkedPoint (m + 1) → ℝ := fun q x => w q.1 q.2 (rotate q.2 x)
    with hW
  have hWc (q) : HasCompactSupport (W q) := by
    obtain ⟨e, he⟩ := hrot q.2
    have h := (hw q.1 q.2).compact.comp_homeomorph e
    have h1 : w q.1 q.2 ∘ e = W q := funext fun x => by simp [hW, he]
    rwa [h1] at h
  have hWp (q) : ∀ x ∈ tsupport (W q), ∀ j, 0 < x.2 j := by
    intro x hx l
    have hc : Continuous (rotate (m := m + 1) q.2) := (hrs q.2).continuous
    have h1 : rotate q.2 x ∈ tsupport (w q.1 q.2) :=
      tsupport_comp_subset_preimage (w q.1 q.2) hc hx
    have h2 := (hw q.1 q.2).gap _ h1 (l - q.2)
    simpa [rotate] using h2
  have heq : sectionRemainder A θ w = fun x => A x * θ x.2 - ∑ q, W q x := by
    funext x
    rw [sectionRemainder, Fintype.sum_prod_type]
  have hsub : tsupport (sectionRemainder A θ w) ⊆
      tsupport (fun x => A x * θ x.2) ∪ ⋃ q, tsupport (W q) := by
    refine closure_minimal (fun x hx => ?_)
      ((isClosed_tsupport _).union (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _))
    by_contra h
    rw [mem_union, not_or, mem_iUnion, not_exists] at h
    have h1 : A x * θ x.2 = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => A x * θ x.2) h.1
    have h2 : ∑ q, W q x = 0 :=
      Finset.sum_eq_zero fun q _ => image_eq_zero_of_notMem_tsupport (h.2 q)
    exact hx (by rw [heq]; simp only [h1, h2, sub_zero])
  have hAc : HasCompactSupport fun x => A x * θ x.2 := hA.compact.mul_right
  refine ⟨?_, ?_, fun x hx j => ?_⟩
  · rw [heq]
    exact (hA.smooth.mul (hθ.smooth.comp contDiff_snd)).sub
      (ContDiff.sum fun q _ => (hw q.1 q.2).smooth.comp (hrs q.2))
  · exact (hAc.isCompact.union (isCompact_iUnion fun q => (hWc q).isCompact)).of_isClosed_subset
      (isClosed_tsupport _) hsub
  rcases hsub hx with h | h
  · have h1 : x.2 ∈ tsupport θ :=
      tsupport_comp_subset_preimage θ continuous_snd (tsupport_mul_subset_right h)
    exact (hθ.gap _ h1 j).1
  · obtain ⟨q, hq⟩ := mem_iUnion.mp h
    exact hWp q x hq j

end Remainder

/-- The trace of the remainder is the sum of the chain traces of the pieces, when the pieces see
only the members away from the ends and the remainder vanishes near the closed tuples of the other
members. -/
private theorem rapidDecay_of_remainder_pieces (hv : AffineIndependent ℝ v) {m : ℕ}
    {θ : (Fin (m + 2) → ℝ) → ℝ} {η ηP δ d : ℝ} {ρ : ℝ → ℝ} {X : α → RaySection v L}
    {A : MarkedPoint (m + 1) → ℝ} {w : α → Fin (m + 2) → MarkedPoint (m + 1) → ℝ} [Fintype α]
    (hθ : Sampling θ ρ η) (hθL : ∀ s ∈ tsupport θ, |∑ j, s j - L| < ε)
    (hA : Selects v L K θ A) (hw : ∀ a j, (X a).Realizes ε (rotatedLaw θ j) (w a j))
    {η₀ : ℝ} (hηη : η ≤ η₀)
    (hpass : ∀ a, ∀ y ∈ (X a).passing, y ∉ K → ∀ s ∈ Icc 0 η₀,
      (X a).base =ᶠ[𝓝 (y 0, y s)] 0)
    (hKshift : ∀ y c, timeShift y c ∈ K → y ∈ K)
    (hiso : IsolatedPeriod v L ε) (B : DirichletEigenbasis (tetrahedronInterior v))
    (hcore : innerMembers z L width σ ⊆ innerMembers z L width σ₁) (hη : 0 < ηP)
    {Φ χ : MarkedPoint (m + 1) → ℝ} {N : ℕ}
    (P : Fin N → RemainderPiece v (m + 1) (innerMembers z L width σ) Φ ηP δ d)
    (hsum : ∀ x, ∑ i, (P i).u x = χ x * Φ x) {T : Set (Fin (m + 2) → ℝ)}
    (hχ : ∀ y ∈ innerMembers z L width σ, ∀ s ∈ T, χ =ᶠ[𝓝 (fun j => y (markTime s j), s)] 1)
    (hout : ∀ x : MarkedPoint (m + 1), ∑ j, x.2 j = L → x.2 ∉ T → Φ =ᶠ[𝓝 x] 0)
    (hfarΦ : ∀ x : MarkedPoint (m + 1), ε ≤ |∑ j, x.2 j - L| → Φ =ᶠ[𝓝 x] 0)
    (hRΦ : ∀ y ∈ innerMembers z L width σ₁, ∀ x : MarkedPoint (m + 1), ∑ j, x.2 j = L →
      PeriodicTrace.Visits y x → sectionRemainder A θ w =ᶠ[𝓝 x] Φ)
    (huΦ : ∀ y ∈ innerMembers z L width σ, ∀ x : MarkedPoint (m + 1), ∑ j, x.2 j = L →
      PeriodicTrace.Visits y x → (fun u => ∑ i, (P i).u u) =ᶠ[𝓝 x] Φ)
    (hsees : ∀ i (x : MarkedPoint (m + 1)) (y : Path), (∀ j, 0 < x.2 j) →
      PeriodicRay v (∑ j, x.2 j) y → PeriodicTrace.Visits y x → x ∈ tsupport (P i).u →
        y ∈ innerMembers z L width σ)
    (hzero : ∀ (x : MarkedPoint (m + 1)) (y : Path), y ∈ K → y ∈ rays v L →
      y ∉ innerMembers z L width σ → x.2 ∈ tsupport θ → ∑ j, x.2 j = L → PeriodicTrace.Visits y x →
        sectionRemainder A θ w =ᶠ[𝓝 x] 0) :
    RapidDecay fun k => dirichletTrace B (sectionRemainder A θ w) k -
      ∑ i, chainTrace (fun j => placedGap ((P i).H j) ((P i).e j))
        (fun x => (((P i).u x : ℝ) : ℂ)) k := by
  obtain ⟨hRs, hRc, hRpos⟩ := sectionRemainder_test hθ hA hw
  refine rapidDecay_remainder_pieces hv (Nat.succ_le_succ (Nat.zero_le m)) hη B P hsum (T := T)
    hχ hRs hRc hRpos fun x hpos y hy hvis => ?_
  by_cases hcl : (∑ j, x.2 j) = L
  swap
  · have hfar : ε ≤ |∑ j, x.2 j - L| := by
      by_contra h
      rw [not_le, abs_sub_lt_iff] at h
      exact hcl (hiso _ ⟨by linarith [h.2], by linarith [h.1]⟩ ⟨y, hy⟩)
    have hxθ : x.2 ∉ tsupport θ := fun h => (hθL _ h).not_ge hfar
    have h1 : ∀ᶠ u : MarkedPoint (m + 1) in 𝓝 x, θ u.2 = 0 :=
      (continuous_snd.tendsto x).eventually (notMem_tsupport_iff_eventuallyEq.mp hxθ)
    have h2 : ∀ᶠ u in 𝓝 x, ∀ a j, w a j (rotate j u) = 0 := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun j => ?_
      have hn : rotate j x ∉ tsupport (w a j) := fun h => by
        have h3 := (hw a j).window _ h
        have h4 : ∑ l, (rotate j x).2 l = ∑ l, x.2 l := Equiv.sum_comp (Equiv.addRight j) x.2
        rw [h4] at h3
        exact h3.not_ge hfar
      have hc : Continuous (rotate (m := m + 1) j) := by
        unfold rotate
        fun_prop
      exact (hc.tendsto x).eventually (notMem_tsupport_iff_eventuallyEq.mp hn)
    refine Or.inr ⟨?_, ?_⟩
    · filter_upwards [h1, h2] with u hu hu'
      change sectionRemainder A θ w u = 0
      simp [sectionRemainder, hu, hu']
    filter_upwards [hfarΦ x hfar] with u hu
    have h3 : Φ u = (0 : ℝ) := hu
    change ∑ i, (P i).u u = 0
    rw [hsum, h3, mul_zero]
  rw [hcl] at hy
  -- the ray is a member away from the ends or it is not
  by_cases hyc : y ∈ innerMembers z L width σ
  · by_cases hxT : x.2 ∈ T
    · exact Or.inl ⟨hRΦ y (hcore hyc) x hcl hvis, hxT, y, hyc, hvis⟩
    have h0 := hout x hcl hxT
    refine Or.inr ⟨(hRΦ y (hcore hyc) x hcl hvis).trans h0, ?_⟩
    exact (huΦ y hyc x hcl hvis).trans h0
  have hu0 : (fun u => ∑ i, (P i).u u) =ᶠ[𝓝 x] 0 := by
    have h1 : ∀ i, (P i).u =ᶠ[𝓝 x] 0 := fun i =>
      notMem_tsupport_iff_eventuallyEq.mp fun hmem =>
        hyc (hsees i x y hpos (hcl.symm ▸ hy) hvis hmem)
    filter_upwards [eventually_all.mpr h1] with u hu
    exact Finset.sum_eq_zero fun i _ => hu i
  refine Or.inr ⟨?_, hu0⟩
  by_cases hxθ : x.2 ∈ tsupport θ
  swap
  · exact eventually_sectionRemainder_zero_of_notMem hw hy hcl hvis hxθ
  by_cases hyK : y ∈ K
  · exact hzero x y hyK hy hyc hxθ hcl hvis
  exact eventually_sectionRemainder_zero_of_notMem_carrier hA hw
    (fun s hs j => ⟨(hθ.gap s hs j).1, (hθ.gap s hs j).2.le.trans hηη⟩) hpass hKshift hy hyK
    hcl hvis

/-- A smooth cutoff of the delays: one near the slice of total delay `L` of the support of the law,
zero near all delays of total `L` outside a compact part of the mesh, and supported in the mesh
with total delay near `L`. -/
private theorem exists_delay_cutoff {m : ℕ} {θ : (Fin (m + 2) → ℝ) → ℝ} {ρ : ℝ → ℝ} {η : ℝ}
    (hθ : Sampling θ ρ η) (hε : 0 < ε) :
    ∃ (κ : (Fin (m + 2) → ℝ) → ℝ) (T : Set (Fin (m + 2) → ℝ)), ContDiff ℝ ∞ κ ∧ IsCompact T ∧
      (∀ s ∈ T, (∀ j, 0 < s j ∧ s j < η) ∧ ∑ j, s j = L) ∧
      (∀ s ∈ tsupport θ, ∑ j, s j = L → κ =ᶠ[𝓝 s] 1) ∧
      (∀ s, ∑ j, s j = L → s ∉ T → κ =ᶠ[𝓝 s] 0) ∧
      (∀ s, κ s ≠ 0 → ∀ j, s j < η) ∧
      ∀ s, ε ≤ |∑ j, s j - L| → κ =ᶠ[𝓝 s] 0 := by
  have hsumc : Continuous fun s : Fin (m + 2) → ℝ => ∑ j, s j :=
    continuous_finsetSum _ fun j _ => continuous_apply j
  set C : Set (Fin (m + 2) → ℝ) := tsupport θ ∩ {s | ∑ j, s j = L} with hC
  have hCc : IsCompact C := hθ.compact.isCompact.inter_right
    (isClosed_eq hsumc continuous_const)
  obtain ⟨a, ha, hab⟩ : ∃ a : ℝ, 0 < a ∧ ∀ s ∈ C, ∀ j, a < s j ∧ s j < η - a := by
    have hf (j : Fin (m + 2)) : ∃ a : ℝ, 0 < a ∧ ∀ s ∈ C, a < s j ∧ s j < η - a := by
      rcases C.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      obtain ⟨s₁, hs₁, h1⟩ := hCc.exists_isMinOn h (continuous_apply j).continuousOn
      obtain ⟨s₂, hs₂, h2⟩ := hCc.exists_isMaxOn h (continuous_apply j).continuousOn
      have h3 := (hθ.gap s₁ hs₁.1 j).1
      have h4 := (hθ.gap s₂ hs₂.1 j).2
      set b := min (s₁ j) (η - s₂ j) with hb
      have hb0 : 0 < b := lt_min h3 (sub_pos.mpr h4)
      have hb1 : b ≤ s₁ j := min_le_left _ _
      have hb2 : b ≤ η - s₂ j := min_le_right _ _
      refine ⟨b / 2, half_pos hb0, fun s hs => ⟨?_, ?_⟩⟩
      · have h5 : s₁ j ≤ s j := h1 hs
        linarith
      · have h5 : s j ≤ s₂ j := h2 hs
        linarith
    choose a ha hab using hf
    have hne : (Finset.univ : Finset (Fin (m + 2))).Nonempty := Finset.univ_nonempty
    refine ⟨Finset.univ.inf' hne a, (Finset.lt_inf'_iff _).mpr fun j _ => ha j,
      fun s hs j => ?_⟩
    have h1 : Finset.univ.inf' hne a ≤ a j := Finset.inf'_le _ (Finset.mem_univ j)
    exact ⟨h1.trans_lt (hab j s hs).1, (hab j s hs).2.trans_le (by linarith)⟩
  set O : Set (Fin (m + 2) → ℝ) := (⋂ j, {s | a / 2 < s j ∧ s j < η - a / 2}) ∩
    {s | |∑ j, s j - L| < ε / 2} with hO
  have hOo : IsOpen O := (isOpen_iInter_of_finite fun j =>
    (isOpen_lt continuous_const (continuous_apply j)).inter
      (isOpen_lt (continuous_apply j) continuous_const)).inter
    (isOpen_lt (hsumc.sub continuous_const).abs continuous_const)
  set T : Set (Fin (m + 2) → ℝ) :=
    (univ.pi fun _ => Icc (a / 2) (η - a / 2)) ∩ {s | ∑ j, s j = L} with hT
  have hdis : Disjoint C Oᶜ := by
    refine disjoint_compl_right_iff_subset.mpr fun s hs => ⟨mem_iInter.mpr fun j => ?_, ?_⟩
    swap
    · change |∑ j, s j - L| < ε / 2
      rw [hs.2, sub_self, abs_zero]
      exact half_pos hε
    have h := hab s hs j
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨κ, hκ, -, h1, h0⟩ := exists_smooth_selector hCc hOo.isClosed_compl hdis
  refine ⟨κ, T, hκ, (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq hsumc continuous_const), fun s hs => ⟨fun j => ?_, hs.2⟩,
    fun s hs hsum => h1 s ⟨hs, hsum⟩, fun s hsum hsT => h0 s fun hsO => hsT ?_,
    fun s hs j => ?_, fun s hs => h0 s fun hsO => ?_⟩
  · have h := hs.1 j (mem_univ _)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · refine ⟨fun j _ => ?_, hsum⟩
    have h := mem_iInter.mp hsO.1 j
    exact ⟨h.1.le, h.2.le⟩
  · have hsO : s ∈ O := by
      by_contra h
      exact hs (h0 s h).self_of_nhds
    have h := mem_iInter.mp hsO.1 j
    linarith [h.2]
  · have h : |∑ j, s j - L| < ε / 2 := hsO.2
    linarith

/-- **The remainder near the closed tuples.** A smooth function of the marked positions that does
not depend on a position near a face, is carried by fine delays of total near `L`, and agrees with
the remainder near the closed tuples of the members away from the ends. -/
private theorem DirectedBand.exists_remainder_function [Finite ι] [Fintype α]
    (hv : AffineIndependent ℝ v) (hL : 0 < L) (h : DirectedBand v L width z) (hσ₁ : 0 < σ₁)
    (hchart : ∀ i, ∀ s ∈ Icc σ₁ (width - σ₁), ∀ t, HasChart v (z i s t))
    (hK : innerMembers z L width σ₁ ⊆ K) (X : α → RaySection v L) {η₀ : ℝ}
    (hflight : ∀ a, ∀ y ∈ (X a).passing, ∀ s ∈ Icc 0 η₀, y s ∈ tetrahedronInterior v)
    (hε : 0 < ε) :
    ∃ d ηg : ℝ, 0 < d ∧ 0 < ηg ∧ ∀ (η : ℝ), η ≤ ηg → η ≤ η₀ →
      ∀ (m : ℕ) (θ : (Fin (m + 2) → ℝ) → ℝ) (ρ : ℝ → ℝ), Sampling θ ρ η →
        ∀ A : MarkedPoint (m + 1) → ℝ, Selects v L K θ A →
          ∀ w : α → Fin (m + 2) → MarkedPoint (m + 1) → ℝ,
            (∀ a j, (X a).Realizes ε (rotatedLaw θ j) (w a j)) →
            ∃ (Φ : MarkedPoint (m + 1) → ℝ) (T : Set (Fin (m + 2) → ℝ)),
              ContDiff ℝ ∞ Φ ∧ FaceIndependent v d Φ ∧ IsCompact T ∧
              (∀ s ∈ T, (∀ j, 0 < s j ∧ s j < η) ∧ ∑ j, s j = L) ∧
              (∀ x, Φ x ≠ 0 → ∀ j, x.2 j < η) ∧
              (∀ x : MarkedPoint (m + 1), ∑ j, x.2 j = L → x.2 ∉ T → Φ =ᶠ[𝓝 x] 0) ∧
              (∀ x : MarkedPoint (m + 1), ε ≤ |∑ j, x.2 j - L| → Φ =ᶠ[𝓝 x] 0) ∧
              ∀ y ∈ innerMembers z L width σ₁, ∀ x : MarkedPoint (m + 1), ∑ j, x.2 j = L →
                PeriodicTrace.Visits y x → sectionRemainder A θ w =ᶠ[𝓝 x] Φ := by
  obtain ⟨dg, hdg, hgerm⟩ := exists_remainder_germ (η := η₀) (ε := ε) hv (K := K) X hflight
  obtain ⟨hr, hin, -, hdet⟩ := h.innerMembers_premises hv hL hσ₁ hchart
  obtain ⟨d, ηg, hd, hηg, hglue⟩ := exists_faceIndependent hv hL
    (h.isCompact_innerMembers hσ₁) hr hin hdet hdg
  refine ⟨d, ηg, hd, hηg, fun η hηg' hη₀' m θ ρ hθ A hA w hw => ?_⟩
  obtain ⟨κ, T, hκ, hTc, hTm, hκ1, hκ0, hκm, hκL⟩ := exists_delay_cutoff (L := L) hθ hε
  have hlocal : ∀ y ∈ innerMembers z L width σ₁, ∀ s ∈ T, ∃ Ψ : MarkedPoint (m + 1) → ℝ,
      ContDiff ℝ ∞ Ψ ∧ FaceIndependent v dg Ψ ∧
        sectionRemainder A θ w =ᶠ[𝓝 (fun j => y (markTime s j), s)] Ψ := by
    intro y hy s hs
    by_cases hsθ : s ∈ tsupport θ
    · have hθ' : Sampling θ ρ η₀ := ⟨hθ.smooth, hθ.compact,
        fun s hs j => ⟨(hθ.gap s hs j).1, (hθ.gap s hs j).2.trans_le hη₀'⟩, hθ.total, hθ.law⟩
      exact hgerm m θ ρ hθ' A hA w hw y (hK hy) (hr hy) s hsθ (hTm s hs).2
    refine ⟨fun _ => 0, contDiff_const, fun _ _ _ _ _ _ => rfl, ?_⟩
    exact eventually_sectionRemainder_zero_of_notMem (x := (fun j => y (markTime s j), s)) hw
      (hr hy) (hTm s hs).2 (fun _ => rfl) hsθ
  obtain ⟨Φ₀, hΦ₀, hΦ₀i, hΦ₀R⟩ := hglue (m + 1) (sectionRemainder A θ w) T hTc (fun s hs =>
    ⟨fun j => ⟨((hTm s hs).1 j).1, ((hTm s hs).1 j).2.trans_le hηg'⟩, (hTm s hs).2⟩) hlocal
  have hsnd (x : MarkedPoint (m + 1)) {f : (Fin (m + 2) → ℝ) → ℝ} {c : ℝ}
      (hf : f =ᶠ[𝓝 x.2] fun _ => c) : ∀ᶠ u : MarkedPoint (m + 1) in 𝓝 x, f u.2 = c :=
    (continuous_snd.tendsto x).eventually hf
  have hzero (x : MarkedPoint (m + 1)) (hx : κ =ᶠ[𝓝 x.2] fun _ => (0 : ℝ)) :
      (fun u => Φ₀ u * κ u.2) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hsnd x hx] with u hu
    rw [hu, mul_zero, Pi.zero_apply]
  refine ⟨fun x => Φ₀ x * κ x.2, T, hΦ₀.mul (hκ.comp contDiff_snd),
    fun j x t a ha hx => congrArg (· * κ t) (hΦ₀i j x t a ha hx), hTc, hTm,
    fun x hx => hκm x.2 (right_ne_zero_of_mul hx),
    fun x hx hxT => hzero x (hκ0 x.2 hx hxT), fun x hx => hzero x (hκL x.2 hx), ?_⟩
  intro y hy x hx hvis
  have htup : (fun j => y (markTime x.2 j), x.2) = x :=
    Prod.ext (funext fun j => (hvis j).symm) rfl
  by_cases hxθ : x.2 ∈ tsupport θ
  · have h1κ : κ =ᶠ[𝓝 x.2] fun _ => (1 : ℝ) := hκ1 x.2 hxθ hx
    by_cases hxT : x.2 ∈ T
    · have h1 := hΦ₀R y hy x.2 hxT
      rw [htup] at h1
      filter_upwards [h1, hsnd x h1κ] with u hu hu'
      rw [hu, hu', mul_one]
    have h0κ : κ =ᶠ[𝓝 x.2] fun _ => (0 : ℝ) := hκ0 x.2 hx hxT
    exact absurd (h0κ.self_of_nhds.symm.trans h1κ.self_of_nhds) zero_ne_one
  have h0 : sectionRemainder A θ w =ᶠ[𝓝 x] 0 :=
    eventually_sectionRemainder_zero_of_notMem hw (hr hy) hx hvis hxθ
  by_cases hxT : x.2 ∈ T
  swap
  · exact h0.trans (hzero x (hκ0 x.2 hx hxT)).symm
  have h1 := hΦ₀R y hy x.2 hxT
  rw [htup] at h1
  filter_upwards [h0, h1] with u hu hu'
  rw [hu, Pi.zero_apply] at hu'
  rw [hu, Pi.zero_apply, ← hu', zero_mul]

/-- **The pieces and the trace of the remainder.** The members at distance at least `σ₁` from the
ends are regular, and the pieces are taken for the distance `σ`. -/
theorem DirectedBand.exists_section_remainder [Finite ι] [Fintype α]
    (hv : AffineIndependent ℝ v) (hL : 0 < L) (h : DirectedBand v L width z) (hσ₁ : 0 < σ₁)
    (hσ : σ₁ ≤ σ)
    (hreg : ∀ i, ∀ s ∈ Icc σ₁ (width - σ₁), ∀ t,
      (∃ (R : ℝ) (J : Finset (Fin 4)) (H : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point),
        0 < R ∧ GroupBall v (z i s t) R J H e) ∧ HasChart v (z i s t))
    (hK : innerMembers z L width σ₁ ⊆ K) (X : α → RaySection v L) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hflight : ∀ a, ∀ y ∈ (X a).passing, ∀ s ∈ Icc 0 η₀, y s ∈ tetrahedronInterior v)
    (hpass : ∀ a, ∀ y ∈ (X a).passing, y ∉ K → ∀ s ∈ Icc 0 η₀,
      (X a).base =ᶠ[𝓝 (y 0, y s)] 0) (hKshift : ∀ y c, timeShift y c ∈ K → y ∈ K)
    (hε : 0 < ε) (hiso : IsolatedPeriod v L ε)
    (B : DirichletEigenbasis (tetrahedronInterior v)) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → ∃ η ηP : ℝ, 0 < η ∧ η ≤ δ ∧ 0 < ηP ∧
      ∀ (m : ℕ) (θ : (Fin (m + 2) → ℝ) → ℝ) (ρ : ℝ → ℝ), Sampling θ ρ η →
        (∀ s ∈ tsupport θ, |∑ j, s j - L| < ε) →
        ∀ A : MarkedPoint (m + 1) → ℝ, Selects v L K θ A →
          ∀ w : α → Fin (m + 2) → MarkedPoint (m + 1) → ℝ,
            (∀ a j, (X a).Realizes ε (rotatedLaw θ j) (w a j)) →
            ∃ (Φ : MarkedPoint (m + 1) → ℝ) (N : ℕ)
              (P : Fin N → RemainderPiece v (m + 1) (innerMembers z L width σ) Φ ηP δ d)
              (χ : MarkedPoint (m + 1) → ℝ),
              ContDiff ℝ ∞ Φ ∧ (∀ x, ∑ i, (P i).u x = χ x * Φ x) ∧
              (∀ x, Φ x ≠ 0 → ∀ j, x.2 j < η) ∧
              (∀ x : MarkedPoint (m + 1), ε ≤ |∑ j, x.2 j - L| → Φ =ᶠ[𝓝 x] 0) ∧
              (∀ y ∈ innerMembers z L width σ, ∀ x : MarkedPoint (m + 1), ∑ j, x.2 j = L →
                PeriodicTrace.Visits y x → (fun u => ∑ i, (P i).u u) =ᶠ[𝓝 x] Φ) ∧
              (∀ y ∈ innerMembers z L width σ₁, ∀ x : MarkedPoint (m + 1), ∑ j, x.2 j = L →
                PeriodicTrace.Visits y x → sectionRemainder A θ w =ᶠ[𝓝 x] Φ) ∧
              ((∀ i (x : MarkedPoint (m + 1)) (y : Path), (∀ j, 0 < x.2 j) →
                  PeriodicRay v (∑ j, x.2 j) y → PeriodicTrace.Visits y x → x ∈ tsupport (P i).u →
                    y ∈ innerMembers z L width σ) →
                (∀ (x : MarkedPoint (m + 1)) (y : Path), y ∈ K → y ∈ rays v L →
                  y ∉ innerMembers z L width σ → x.2 ∈ tsupport θ → ∑ j, x.2 j = L →
                    PeriodicTrace.Visits y x → sectionRemainder A θ w =ᶠ[𝓝 x] 0) →
                RapidDecay fun k => dirichletTrace B (sectionRemainder A θ w) k -
                  ∑ i, chainTrace (fun j => placedGap ((P i).H j) ((P i).e j))
                    (fun x => (((P i).u x : ℝ) : ℂ)) k) := by
  have hcore : innerMembers z L width σ ⊆ innerMembers z L width σ₁ := by
    refine iUnion_mono fun i => image_mono (prod_mono (Icc_subset_Icc hσ ?_) Subset.rfl)
    linarith
  have hreg' : ∀ i, ∀ s ∈ Icc σ (width - σ), ∀ t,
      (∃ (R : ℝ) (J : Finset (Fin 4)) (H : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point),
        0 < R ∧ GroupBall v (z i s t) R J H e) ∧ HasChart v (z i s t) :=
    fun i s hs => hreg i s ⟨hσ.trans hs.1, hs.2.trans (by linarith)⟩
  obtain ⟨d', ηg, hd', hηg, hfun⟩ := h.exists_remainder_function (ε := ε) (K := K) hv hL hσ₁
    (fun i s hs t => (hreg i s hs t).2) hK X hflight hε
  obtain ⟨d, hd, hpieces⟩ := h.exists_pieces hv hL (hσ₁.trans_le hσ) hreg' hd'
  refine ⟨d, hd, fun δ hδ => ?_⟩
  obtain ⟨ηp, hηp, hP⟩ := hpieces δ hδ
  obtain ⟨η, hη, hηp', hηg', hη₀', hηδ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ηp ∧ η ≤ ηg ∧ η ≤ η₀ ∧ η ≤ δ :=
    ⟨min (min (min ηp ηg) η₀) δ, lt_min (lt_min (lt_min hηp hηg) hη₀) hδ,
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  refine ⟨η, ηp, hη, hηδ, hηp, fun m θ ρ hθ hθL A hA w hw => ?_⟩
  obtain ⟨Φ, T, hΦ, hΦi, hTc, hTm, hΦm, hout, hfarΦ, hRΦ⟩ :=
    hfun η hηg' hη₀' m θ ρ hθ A hA w hw
  obtain ⟨N, P, χ, hsum, hχ⟩ := hP (m + 1) Φ hΦ hΦi T hTc fun s hs =>
    ⟨fun j => ⟨((hTm s hs).1 j).1, ((hTm s hs).1 j).2.trans_le hηp'⟩, (hTm s hs).2⟩
  have huΦ : ∀ y ∈ innerMembers z L width σ, ∀ x : MarkedPoint (m + 1), ∑ j, x.2 j = L →
      PeriodicTrace.Visits y x → (fun u => ∑ i, (P i).u u) =ᶠ[𝓝 x] Φ := by
    intro y hy x hx hvis
    by_cases hxT : x.2 ∈ T
    · have htup : (fun j => y (markTime x.2 j), x.2) = x :=
        Prod.ext (funext fun j => (hvis j).symm) rfl
      have h1 := hχ y hy x.2 hxT
      rw [htup] at h1
      filter_upwards [h1] with u hu
      rw [hsum, hu, Pi.one_apply, one_mul]
    filter_upwards [hout x hx hxT] with u hu
    rw [hsum, hu, Pi.zero_apply, mul_zero]
  refine ⟨Φ, N, P, χ, hΦ, hsum, hΦm, hfarΦ, huΦ, hRΦ, fun hsees hzero => ?_⟩
  exact rapidDecay_of_remainder_pieces hv hθ hθL hA hw hη₀' hpass hKshift hiso B hcore
    hηp P hsum hχ hout hfarΦ hRΦ huΦ hsees hzero

end HearingTetrahedra.Wave.RowEvaluation
