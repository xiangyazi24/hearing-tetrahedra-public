import HearingTetrahedra.Wave.ImageEvaluation.SectionWeights

/-!
# Change of the position of one mark

A mark after the first two can be replaced by a mark at another time: the new mark is inserted
after the old one with a prescribed law of the delay to the next mark, and then the old mark is
removed. The trace changes only by a rapidly decaying term, provided that both lists of marks
distinguish the rays through the section from the other rays.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m : ℕ} {v : Fin 4 → Point} {L : ℝ}

/-- The law of the delays after the mark that follows the gap `i` has been replaced by a mark
whose delay to the next mark has density `κ`. -/
def moveLaw (i : Fin (m + 1)) (Φ : (Fin (m + 2) → ℝ) → ℝ) (κ : ℝ → ℝ) (s : Fin (m + 2) → ℝ) :
    ℝ :=
  mergeLaw i Φ (joinDelay i s) * κ (s i.succ)

/-- The delay vectors after the replacement of a mark: the joined delays are old joined delays,
and the delay after the new mark lies in `J`. -/
def movedSet (i : Fin (m + 1)) (S : Set (Fin (m + 2) → ℝ)) (J : Set ℝ) :
    Set (Fin (m + 2) → ℝ) :=
  {r | r i.succ ∈ J ∧ ∃ s ∈ S, joinDelay i r = joinDelay i s}

/-- The new law is smooth. -/
theorem contDiff_moveLaw (i : Fin (m + 1)) {Φ : (Fin (m + 2) → ℝ) → ℝ} (h : ContDiff ℝ ∞ Φ)
    (hc : HasCompactSupport Φ) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) :
    ContDiff ℝ ∞ (moveLaw i Φ κ) :=
  ((contDiff_mergeLaw i h hc).comp (contDiff_joinDelay i)).mul (hκ.comp (by fun_prop))

/-- The support of the new law. -/
theorem tsupport_moveLaw (i : Fin (m + 1)) {Φ : (Fin (m + 2) → ℝ) → ℝ}
    (hc : HasCompactSupport Φ) (κ : ℝ → ℝ) :
    tsupport (moveLaw i Φ κ) ⊆ movedSet i (tsupport Φ) (tsupport κ) := by
  have h1 : tsupport (moveLaw i Φ κ) ⊆
      {r | r i.succ ∈ tsupport κ ∧ joinDelay i r ∈ tsupport (mergeLaw i Φ)} := by
    refine closure_minimal (fun r hr => ⟨?_, ?_⟩)
      (((isClosed_tsupport _).preimage (continuous_apply _)).inter
        ((isClosed_tsupport _).preimage (continuous_joinDelay i)))
    · exact subset_tsupport _ fun h0 => hr (by simp [moveLaw, h0])
    · exact subset_tsupport _ fun h0 => hr (by simp [moveLaw, h0])
  intro r hr
  obtain ⟨h2, h3⟩ := h1 hr
  obtain ⟨s, hs, he⟩ := tsupport_mergeLaw i hc h3
  exact ⟨h2, s, hs, he.symm⟩

/-- The new law has compact support. -/
theorem hasCompactSupport_moveLaw (i : Fin (m + 1)) {Φ : (Fin (m + 2) → ℝ) → ℝ}
    (hc : HasCompactSupport Φ) {κ : ℝ → ℝ} (hκ : HasCompactSupport κ) :
    HasCompactSupport (moveLaw i Φ κ) := by
  have h1 : IsCompact ((fun s : Fin (m + 2) → ℝ => (joinDelay i s, s i.succ)) ⁻¹'
      (tsupport (mergeLaw i Φ) ×ˢ tsupport κ)) :=
    (isClosedEmbedding_joinDelay i).isCompact_preimage
      ((hasCompactSupport_mergeLaw i hc).isCompact.prod hκ.isCompact)
  refine HasCompactSupport.intro h1 fun s hs => ?_
  by_contra h0
  refine hs ⟨subset_tsupport _ fun h => h0 ?_, subset_tsupport _ fun h => h0 ?_⟩
  · have h' : mergeLaw i Φ (joinDelay i s) = 0 := h
    simp [moveLaw, h']
  · have h' : κ (s i.succ) = 0 := h
    simp [moveLaw, h']

/-- The replacement of a mark keeps the joint law of the first delay and the total delay. -/
theorem integral_moveLaw {i : Fin (m + 1)} (hi : i ≠ 0) {Φ : (Fin (m + 2) → ℝ) → ℝ}
    (h : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hκc : HasCompactSupport κ) (hκ1 : ∫ t, κ t = 1) {F : ℝ → ℝ → ℂ}
    (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) :
    ∫ s, (moveLaw i Φ κ s : ℂ) * F (s 0) (∑ l, s l) =
      ∫ s, (Φ s : ℂ) * F (s 0) (∑ l, s l) := by
  rw [← integral_mergeLaw hi (contDiff_moveLaw i h hc hκ).continuous
    (hasCompactSupport_moveLaw i hc hκc) hF, ← integral_mergeLaw hi h.continuous hc hF]
  congr 1
  funext r
  have h1 : mergeLaw i (moveLaw i Φ κ) r = mergeLaw i Φ r := by
    have h2 (t : ℝ) : moveLaw i Φ κ (splitDelay i r t) = mergeLaw i Φ r * κ t := by
      rw [moveLaw, joinDelay_splitDelay]
      simp [splitDelay]
    rw [mergeLaw]
    simp only [h2]
    rw [integral_const_mul, hκ1, mul_one]
  rw [h1]

/-- The law with the new mark placed after the old one. -/
def doubleLaw (i : Fin (m + 1)) (Φ : (Fin (m + 2) → ℝ) → ℝ) (κ : ℝ → ℝ)
    (σ : Fin (m + 3) → ℝ) : ℝ :=
  Φ (joinDelay i.succ σ) * κ (σ i.succ.succ)

/-- Removal of the new mark gives the old law. -/
private theorem mergeLaw_double_succ (i : Fin (m + 1)) (Φ : (Fin (m + 2) → ℝ) → ℝ) {κ : ℝ → ℝ}
    (hκ1 : ∫ t, κ t = 1) : mergeLaw i.succ (doubleLaw i Φ κ) = Φ := by
  funext r
  have h2 (t : ℝ) : doubleLaw i Φ κ (splitDelay i.succ r t) = Φ r * κ t := by
    rw [doubleLaw, joinDelay_splitDelay]
    simp [splitDelay]
  rw [mergeLaw]
  simp only [h2]
  rw [integral_const_mul, hκ1, mul_one]

private theorem castSucc_succ_succAbove (i : Fin (m + 1)) :
    i.castSucc.succ.succAbove i.succ = i.succ.succ := by
  rw [Fin.succAbove_of_le_castSucc]
  rw [Fin.succ_castSucc]

private theorem succAbove_comm (i l : Fin (m + 1)) :
    i.castSucc.succ.succAbove (i.succ.succAbove l) =
      i.succ.succ.succAbove (i.succ.succAbove l) := by
  rcases i with ⟨i, hi⟩
  rcases l with ⟨l, hl⟩
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> simp_all <;> omega

/-- The joined delays do not depend on the order in which the two marks are removed. -/
private theorem joinDelay_comm (i : Fin (m + 1)) (σ : Fin (m + 3) → ℝ) :
    joinDelay i (joinDelay i.castSucc σ) = joinDelay i (joinDelay i.succ σ) := by
  funext l
  by_cases hl : l = i
  · subst hl
    have h1 : joinDelay l.castSucc σ l.castSucc = σ l.castSucc.castSucc + σ l.castSucc.succ :=
      joinDelay_self _ _
    have h2 : joinDelay l.castSucc σ l.succ = σ l.succ.succ := by
      rw [joinDelay_of_ne (Fin.castSucc_lt_succ).ne', castSucc_succ_succAbove]
    have h4 : joinDelay l.succ σ l.succ = σ l.succ.castSucc + σ l.succ.succ := joinDelay_self _ _
    have h5 : joinDelay l.succ σ l.castSucc = σ l.castSucc.castSucc := by
      rw [joinDelay_of_ne (Fin.castSucc_lt_succ).ne, Fin.succAbove_of_castSucc_lt]
      rw [Fin.lt_def]
      simp
    rw [joinDelay_self, h1, h2, joinDelay_self, h4, h5, Fin.succ_castSucc]
    ring
  · have h6 : i.succ.succAbove l ≠ i.castSucc := by
      intro h
      apply hl
      rw [← Fin.succAbove_succ_self i] at h
      exact Fin.succAbove_right_injective h
    rw [joinDelay_of_ne hl, joinDelay_of_ne hl, joinDelay_of_ne h6,
      joinDelay_of_ne (Fin.succAbove_ne _ _), succAbove_comm]

/-- Removal of the old mark gives the new law. -/
private theorem mergeLaw_double_old (i : Fin (m + 1)) (Φ : (Fin (m + 2) → ℝ) → ℝ) (κ : ℝ → ℝ) :
    mergeLaw i.castSucc (doubleLaw i Φ κ) = moveLaw i Φ κ := by
  funext r
  have h2 (t : ℝ) : doubleLaw i Φ κ (splitDelay i.castSucc r t) =
      Φ (splitDelay i (joinDelay i r) (t + r i.succ)) * κ (r i.succ) := by
    have h3 : splitDelay i.castSucc r t i.succ.succ = r i.succ := by
      rw [← castSucc_succ_succAbove, splitDelay, Fin.insertNth_apply_succAbove, Pi.sub_apply,
        Pi.single_eq_of_ne (Fin.castSucc_lt_succ).ne', sub_zero]
    have h4 : joinDelay i.succ (splitDelay i.castSucc r t) =
        splitDelay i (joinDelay i r) (t + r i.succ) := by
      have h5 : joinDelay i.succ (splitDelay i.castSucc r t) i.succ = t + r i.succ := by
        rw [joinDelay_self, h3, ← Fin.succ_castSucc, splitDelay, Fin.insertNth_apply_same]
      rw [← splitDelay_joinDelay i (joinDelay i.succ (splitDelay i.castSucc r t)), h5,
        ← joinDelay_comm, joinDelay_splitDelay]
    rw [doubleLaw, h3, h4]
  rw [mergeLaw]
  simp only [h2]
  rw [integral_mul_const, moveLaw, mergeLaw,
    integral_add_right_eq_self (fun t => Φ (splitDelay i (joinDelay i r) t))]

/-- Joining keeps clear sets of delays clear in the converse direction: a vector of positive
delays is clear if the vector without one mark is. -/
theorem Clear.of_joinDelay {r : ℕ} {V : Fin r → Set ℝ} {D : Set (ℝ × ℝ)} {i : Fin (m + 2)}
    (hi : i ≠ 0) {S : Set (Fin (m + 3) → ℝ)} (hp : ∀ s ∈ S, ∀ j, 0 < s j)
    (h : Clear V D (joinDelay i '' S)) : Clear V D S := fun s hs => by
  obtain ⟨_, h2, h3⟩ := h _ (mem_image_of_mem _ hs)
  rw [joinDelay_zero hi, sum_joinDelay] at h2
  refine ⟨hp s hs, h2, fun k => ?_⟩
  obtain ⟨j, hj⟩ := h3 k
  exact ⟨_, markTime_joinDelay i s j ▸ hj⟩

/-- Replacement of a mark after the first two by a mark whose delay to the next mark has
density `κ` changes the trace only by a rapidly decaying term. -/
theorem RaySection.rapidDecay_moveMark (X : RaySection v L) (forbidden : ForbiddenTrace)
    (hv : AffineIndependent ℝ v) (B : DirichletEigenbasis (tetrahedronInterior v)) {ε : ℝ}
    (hiso : IsolatedPeriod v L ε) {r : ℕ} {V : Fin r → Set ℝ} {η : ℝ} (hsep : X.Separates V η)
    {D : Set (ℝ × ℝ)} (hD : Admissible L η ε D)
    {i : Fin (m + 1)} (hi : i ≠ 0) {Φ : (Fin (m + 2) → ℝ) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hc : HasCompactSupport Φ) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hκ1 : ∫ t, κ t = 1) (hκ0 : ∀ t ∈ tsupport κ, 0 < t)
    (hlt : ∀ s ∈ tsupport Φ, ∀ t ∈ tsupport κ, t < s i.succ)
    (hclear : Clear V D (tsupport Φ))
    (hclear' : Clear V D (movedSet i (tsupport Φ) (tsupport κ)))
    {w w' : MarkedPoint (m + 1) → ℝ} (h : X.Realizes ε Φ w)
    (h' : X.Realizes ε (moveLaw i Φ κ) w') :
    RapidDecay fun k => dirichletTrace B w k - dirichletTrace B w' k := by
  let Ω := doubleLaw i Φ κ
  have hΩ : ContDiff ℝ ∞ Ω :=
    (hΦ.comp (contDiff_joinDelay i.succ)).mul (hκ.comp (by fun_prop))
  have hsup : tsupport Ω ⊆ {σ | joinDelay i.succ σ ∈ tsupport Φ ∧ σ i.succ.succ ∈ tsupport κ} := by
    refine closure_minimal (fun σ hσ => ⟨?_, ?_⟩)
      (((isClosed_tsupport _).preimage (continuous_joinDelay _)).inter
        ((isClosed_tsupport _).preimage (continuous_apply _)))
    · exact subset_tsupport _ fun h0 => hσ (by simp [Ω, doubleLaw, h0])
    · exact subset_tsupport _ fun h0 => hσ (by simp [Ω, doubleLaw, h0])
  have hΩc : HasCompactSupport Ω := by
    have h1 : IsCompact ((fun σ : Fin (m + 3) → ℝ => (joinDelay i.succ σ, σ i.succ.succ)) ⁻¹'
        (tsupport Φ ×ˢ tsupport κ)) :=
      (isClosedEmbedding_joinDelay i.succ).isCompact_preimage (hc.isCompact.prod hκc.isCompact)
    exact h1.of_isClosed_subset (isClosed_tsupport _) fun σ hσ => hsup hσ
  have hpos : ∀ σ ∈ tsupport Ω, ∀ j, 0 < σ j := by
    intro σ hσ
    obtain ⟨g1, g2⟩ := hsup hσ
    rw [i.succ.succ.forall_iff_succAbove]
    refine ⟨hκ0 _ g2, fun l => ?_⟩
    by_cases hl : l = i.succ
    · subst hl
      have g3 := hlt _ g1 _ g2
      rw [joinDelay_self] at g3
      rw [Fin.succAbove_succ_self]
      linarith
    · rw [← joinDelay_of_ne hl σ]
      exact (hclear _ g1).1 l
  have hnew : Clear V D (joinDelay i.succ '' tsupport Ω) :=
    hclear.mono (by rintro _ ⟨σ, hσ, rfl⟩; exact (hsup hσ).1)
  have hold : Clear V D (joinDelay i.castSucc '' tsupport Ω) := by
    refine hclear'.mono ?_
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨?_, _, (hsup hσ).1, joinDelay_comm i σ⟩
    rw [joinDelay_of_ne (Fin.castSucc_lt_succ).ne', castSucc_succ_succAbove]
    exact (hsup hσ).2
  have hi1 : i.succ ≠ 0 := Fin.succ_ne_zero i
  have hi2 : i.castSucc ≠ 0 := fun h0 => hi (Fin.castSucc_injective _ (h0.trans Fin.castSucc_zero.symm))
  have hall := Clear.of_joinDelay hi1 hpos hnew
  obtain ⟨c, hcut⟩ := X.exists_cutoff hsep hD hΩc.isCompact hall
  have hW := hcut.realizes hD hall hΩ subset_rfl
  have h1 := X.rapidDecay_removeMark forbidden hv B hiso hsep hD hi1 hΩ hΩc hpos hnew hW
    (w' := w) (by rw [mergeLaw_double_succ i Φ hκ1]; exact h)
  have h2 := X.rapidDecay_removeMark forbidden hv B hiso hsep hD hi2 hΩ hΩc hpos hold hW
    (w' := w') (by rw [mergeLaw_double_old i Φ κ]; exact h')
  refine rapidDecay_of_eq ((rapidDecay_neg h1).add h2) fun k => ?_
  ring

end HearingTetrahedra.Wave.ImageEvaluation
