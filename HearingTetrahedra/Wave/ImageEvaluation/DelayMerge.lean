import HearingTetrahedra.Wave.PeriodicTrace.Carriers
import HearingTetrahedra.Wave.ImageEvaluation.MarkRemoval

/-!
# Times of the marks after a removal, and laws of the remaining delays

Removal of a mark does not change the times of the other marks, so a ray that visits a marked
tuple visits the tuple with one mark less. The law of the remaining delays is the integral of
the old law over the splittings of the joined delay; it keeps the joint law of the first delay
and the total delay.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m : ℕ}

private theorem markTime_eq_sum_ite (s : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    markTime s j = ∑ l, if l < j then s l else 0 := by
  rw [markTime, ← Finset.sum_filter]
  congr 1
  ext l
  simp

/-- The other marks keep their times when a mark is removed. -/
theorem markTime_joinDelay (i : Fin (m + 1)) (s : Fin (m + 2) → ℝ) (l : Fin (m + 1)) :
    markTime (joinDelay i s) l = markTime s (i.succ.succAbove l) := by
  rw [markTime_eq_sum_ite, markTime_eq_sum_ite, Fin.sum_univ_succAbove _ i.succ]
  have h1 (j : Fin (m + 1)) : (if j < l then joinDelay i s j else 0) =
      (if j < l then s (i.succ.succAbove j) else 0) +
        (if j < l then (Pi.single i (s i.succ) : Fin (m + 1) → ℝ) j else 0) := by
    split_ifs <;> simp [joinDelay, Fin.removeNth]
  have h2 : ∑ j, (if j < l then (Pi.single i (s i.succ) : Fin (m + 1) → ℝ) j else 0) =
      if i < l then s i.succ else 0 := by
    rw [Finset.sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ite_self]) (by simp),
      Pi.single_eq_same]
  have h3 : i.succ < i.succ.succAbove l ↔ i < l := by
    rw [Fin.lt_succAbove_iff_le_castSucc, Fin.succ_le_castSucc_iff]
  simp only [h1, Finset.sum_add_distrib, h2, h3, Fin.succAbove_lt_succAbove_iff]
  exact add_comm _ _

/-- Removal of a mark keeps the total delay. -/
theorem sum_joinDelay (i : Fin (m + 1)) (s : Fin (m + 2) → ℝ) :
    ∑ l, joinDelay i s l = ∑ l, s l := by
  rw [Fin.sum_univ_succAbove _ i.succ]
  simp only [joinDelay, Fin.removeNth, Pi.add_apply, Finset.sum_add_distrib]
  rw [Finset.sum_pi_single' i (s i.succ) Finset.univ]
  simp [add_comm]

/-- Splitting of a delay keeps the total delay. -/
theorem sum_splitDelay (i : Fin (m + 1)) (r : Fin (m + 1) → ℝ) (t : ℝ) :
    ∑ l, splitDelay i r t l = ∑ l, r l := by
  rw [← sum_joinDelay i, joinDelay_splitDelay]

/-- The tuple without the mark after the gap `i`. -/
def dropMark (i : Fin (m + 1)) (z : MarkedPoint (m + 1)) : MarkedPoint m :=
  (i.succ.removeNth z.1, joinDelay i z.2)

/-- Removal of a mark is smooth. -/
theorem contDiff_dropMark (i : Fin (m + 1)) : ContDiff ℝ ∞ (dropMark (m := m) i) := by
  refine ContDiff.prodMk (contDiff_pi.mpr fun l => ?_) (contDiff_pi.mpr fun l => ?_)
  · simp only [Fin.removeNth]
    fun_prop
  · simp only [joinDelay, Fin.removeNth, Pi.add_apply]
    by_cases h : l = i
    · subst h
      simp only [Pi.single_eq_same]
      fun_prop
    · simp only [Pi.single_eq_of_ne h]
      fun_prop

/-- Joining of two gaps is continuous. -/
theorem continuous_joinDelay (i : Fin (m + 1)) : Continuous (joinDelay (m := m) i) :=
  (contDiff_dropMark i).continuous.snd.comp
    (f := fun s : Fin (m + 2) → ℝ => ((fun _ => 0, s) : MarkedPoint (m + 1))) (by fun_prop)

/-- Splitting of a delay is smooth in both variables. -/
theorem contDiff_splitDelay (i : Fin (m + 1)) :
    ContDiff ℝ ∞ fun q : (Fin (m + 1) → ℝ) × ℝ => splitDelay i q.1 q.2 :=
  (contDiff_snd.comp (contDiff_insertMark i 0)).comp
    (f := fun q : (Fin (m + 1) → ℝ) × ℝ => (((fun _ => 0, q.1), q.2) : MarkedPoint m × ℝ))
    (by fun_prop)

/-- Splitting of a delay is a closed embedding in both variables. -/
theorem isClosedEmbedding_splitDelay (i : Fin (m + 1)) :
    Topology.IsClosedEmbedding fun q : (Fin (m + 1) → ℝ) × ℝ => splitDelay i q.1 q.2 := by
  refine Function.LeftInverse.isClosedEmbedding
    (f := fun s : Fin (m + 2) → ℝ => (joinDelay i s, s i.succ)) ?_
    ((continuous_joinDelay i).prodMk (by fun_prop)) (contDiff_splitDelay i).continuous
  rintro ⟨r, t⟩
  exact Prod.ext (joinDelay_splitDelay i r t) (by simp [splitDelay])

/-- A path that visits a tuple visits the tuple without one of its marks. -/
theorem Visits.dropMark {y : Path} {z : MarkedPoint (m + 1)} (h : Visits y z) (i : Fin (m + 1)) :
    Visits y (dropMark i z) := fun l => by
  change z.1 (i.succ.succAbove l) = y (markTime (joinDelay i z.2) l)
  rw [markTime_joinDelay]
  exact h _

/-- The law of the delays after removal of the mark that follows the gap `i`. -/
def mergeLaw (i : Fin (m + 1)) (Φ : (Fin (m + 2) → ℝ) → ℝ) (r : Fin (m + 1) → ℝ) : ℝ :=
  ∫ t, Φ (splitDelay i r t)

/-- The merged law as a complex integral. -/
theorem ofReal_mergeLaw (i : Fin (m + 1)) (Φ : (Fin (m + 2) → ℝ) → ℝ) (r : Fin (m + 1) → ℝ) :
    ((mergeLaw i Φ r : ℝ) : ℂ) = ∫ t, ((Φ (splitDelay i r t) : ℝ) : ℂ) :=
  integral_ofReal.symm

/-- The merged law is smooth. -/
theorem contDiff_mergeLaw (i : Fin (m + 1)) {Φ : (Fin (m + 2) → ℝ) → ℝ} (h : ContDiff ℝ ∞ Φ)
    (hc : HasCompactSupport Φ) : ContDiff ℝ ∞ (mergeLaw i Φ) := by
  have h1 : ContDiff ℝ ∞ fun q : (Fin (m + 1) → ℝ) × ℝ => ((Φ (splitDelay i q.1 q.2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (h.comp (contDiff_splitDelay i))
  have h2 : HasCompactSupport fun q : (Fin (m + 1) → ℝ) × ℝ =>
      ((Φ (splitDelay i q.1 q.2) : ℝ) : ℂ) :=
    (hc.comp_isClosedEmbedding (isClosedEmbedding_splitDelay i)).comp_left (g := Complex.ofReal) rfl
  have h3 := Complex.reCLM.contDiff.comp (contDiff_fiberIntegral h1 h2)
  convert h3 using 1
  funext r
  simp only [Function.comp_apply, Complex.reCLM_apply, ← ofReal_mergeLaw, Complex.ofReal_re]

/-- The support of the merged law consists of joined delays. -/
theorem tsupport_mergeLaw (i : Fin (m + 1)) {Φ : (Fin (m + 2) → ℝ) → ℝ}
    (hc : HasCompactSupport Φ) : tsupport (mergeLaw i Φ) ⊆ joinDelay i '' tsupport Φ := by
  refine closure_minimal (fun r hr => ?_)
    (hc.isCompact.image (continuous_joinDelay i)).isClosed
  by_contra h
  apply hr
  have h0 (t : ℝ) : Φ (splitDelay i r t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun ht => h ⟨_, ht, joinDelay_splitDelay i r t⟩
  simp [mergeLaw, h0]

/-- The merged law has compact support. -/
theorem hasCompactSupport_mergeLaw (i : Fin (m + 1)) {Φ : (Fin (m + 2) → ℝ) → ℝ}
    (hc : HasCompactSupport Φ) : HasCompactSupport (mergeLaw i Φ) :=
  (hc.isCompact.image (continuous_joinDelay i)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_mergeLaw i hc)

/-- Integration over all delays, with the joined delays as outer variables. -/
theorem integral_splitDelay (i : Fin (m + 1)) {G : (Fin (m + 2) → ℝ) → ℂ} (hG : Continuous G)
    (hc : HasCompactSupport G) : ∫ s, G s = ∫ r, ∫ t, G (splitDelay i r t) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i.succ).symm
  rw [← h.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine Eq.trans ?_ (integral_split i G ?_)
  · rfl
  · exact (hG.comp (contDiff_splitDelay i).continuous).integrable_of_hasCompactSupport
      (hc.comp_isClosedEmbedding (isClosedEmbedding_splitDelay i))

/-- The marks at the start and right after the first gap stay in place when a later mark is
removed. -/
theorem succAbove_zero (i : Fin (m + 1)) : i.succ.succAbove 0 = 0 := by
  simp

/-- The first delay does not change when a later mark is removed. -/
theorem joinDelay_zero {i : Fin (m + 1)} (hi : i ≠ 0) (s : Fin (m + 2) → ℝ) :
    joinDelay i s 0 = s 0 := by
  simp [joinDelay, Fin.removeNth, Pi.single_eq_of_ne hi.symm]

/-- Merging keeps the joint law of the first delay and the total delay. -/
theorem integral_mergeLaw {i : Fin (m + 1)} (hi : i ≠ 0) {Φ : (Fin (m + 2) → ℝ) → ℝ}
    (h : Continuous Φ) (hc : HasCompactSupport Φ) {F : ℝ → ℝ → ℂ}
    (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) :
    ∫ r, (mergeLaw i Φ r : ℂ) * F (r 0) (∑ l, r l) = ∫ s, (Φ s : ℂ) * F (s 0) (∑ l, s l) := by
  rw [integral_splitDelay i (G := fun s => (Φ s : ℂ) * F (s 0) (∑ l, s l))]
  · congr 1
    funext r
    have h0 (t : ℝ) : splitDelay i r t 0 = r 0 := by
      rw [← joinDelay_zero hi (splitDelay i r t), joinDelay_splitDelay]
    simp only [h0, sum_splitDelay, integral_mul_const, ofReal_mergeLaw]
  · refine (Complex.continuous_ofReal.comp h).mul (hF.comp (f := fun s : Fin (m + 2) → ℝ =>
      (s 0, ∑ l, s l)) (by fun_prop))
  · exact (hc.comp_left (g := Complex.ofReal) rfl).mul_right

/-- A joined gap other than the enlarged one is an old gap. -/
theorem joinDelay_of_ne {i l : Fin (m + 1)} (h : l ≠ i) (s : Fin (m + 2) → ℝ) :
    joinDelay i s l = s (i.succ.succAbove l) := by
  simp [joinDelay, Fin.removeNth, Pi.single_eq_of_ne h]

/-- The enlarged gap is the sum of the two joined gaps. -/
theorem joinDelay_self (i : Fin (m + 1)) (s : Fin (m + 2) → ℝ) :
    joinDelay i s i = s i.castSucc + s i.succ := by
  simp [joinDelay, Fin.removeNth]

/-- Joined positive gaps are positive. -/
theorem joinDelay_pos (i : Fin (m + 1)) {s : Fin (m + 2) → ℝ} (h : ∀ j, 0 < s j)
    (l : Fin (m + 1)) : 0 < joinDelay i s l := by
  by_cases hl : l = i
  · subst hl
    rw [joinDelay_self]
    exact add_pos (h _) (h _)
  · rw [joinDelay_of_ne hl]
    exact h _

/-- The joined delays together with the second joined gap determine the delays, and the
assignment is a closed embedding. -/
theorem isClosedEmbedding_joinDelay (i : Fin (m + 1)) :
    Topology.IsClosedEmbedding fun s : Fin (m + 2) → ℝ => (joinDelay i s, s i.succ) :=
  Function.LeftInverse.isClosedEmbedding
    (f := fun q : (Fin (m + 1) → ℝ) × ℝ => splitDelay i q.1 q.2)
    (fun s => splitDelay_joinDelay i s) (contDiff_splitDelay i).continuous
    ((continuous_joinDelay i).prodMk (by fun_prop))

/-- Joining of two gaps is smooth. -/
theorem contDiff_joinDelay (i : Fin (m + 1)) : ContDiff ℝ ∞ (joinDelay (m := m) i) :=
  contDiff_snd.comp ((contDiff_dropMark i).comp
    (f := fun s : Fin (m + 2) → ℝ => ((fun _ => 0, s) : MarkedPoint (m + 1))) (by fun_prop))

end HearingTetrahedra.Wave.ImageEvaluation
