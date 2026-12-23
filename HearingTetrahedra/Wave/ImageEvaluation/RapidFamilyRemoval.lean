import HearingTetrahedra.Wave.ImageEvaluation.DelayMerge

/-!
# Removal of many marks from the cyclic trace

If a weight does not depend on the positions of the marks outside a set that contains the first
mark, all these marks can be removed, one after the other. The reduced weight has the same cyclic
trace, the positions and the times of its marks are those of the marks of the set, and it is as
even in each mark as the weight.
-/

noncomputable section

open MeasureTheory Set Function
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

/-- A tuple in the support of the reduced weight comes from a tuple in the support of the weight. -/
theorem exists_of_mem_tsupport_removeMark {m : ℕ} (i : Fin (m + 1)) (p : Point)
    {w : MarkedPoint (m + 1) → ℂ} (hw : JointTest w) {z : MarkedPoint m}
    (hz : z ∈ tsupport (removeMark i p w)) : ∃ t, insertMark i p (z, t) ∈ tsupport w := by
  have hc : HasCompactSupport fun q : MarkedPoint m × ℝ => w (insertMark i p q) :=
    hw.2.comp_isClosedEmbedding (isClosedEmbedding_insertMark i p)
  have hsub : tsupport (removeMark i p w) ⊆
      Prod.fst '' tsupport fun q : MarkedPoint m × ℝ => w (insertMark i p q) := by
    refine closure_minimal (fun y hy => ?_) (hc.isCompact.image continuous_fst).isClosed
    by_contra h
    refine hy ?_
    have h0 (t : ℝ) : w (insertMark i p (y, t)) = 0 := by
      by_contra ht
      exact h ⟨(y, t), subset_tsupport (fun q => w (insertMark i p q)) ht, rfl⟩
    simp [removeMark, h0]
  obtain ⟨q, hq, rfl⟩ := hsub hz
  exact ⟨q.2, tsupport_comp_subset_preimage w (contDiff_insertMark i p).continuous hq⟩

private theorem insertNth_update_point {m : ℕ} (i : Fin (m + 2)) (p q : Point)
    (x : Fin (m + 1) → Point) (j : Fin (m + 1)) :
    (i.insertNth p (update x j q) : Fin (m + 2) → Point) =
      update (i.insertNth p x) (i.succAbove j) q := by
  funext l
  induction l using i.succAboveCases with
  | x =>
    rw [update_of_ne (Fin.succAbove_ne i j).symm, Fin.insertNth_apply_same,
      Fin.insertNth_apply_same]
  | p l =>
    rw [Fin.insertNth_apply_succAbove]
    by_cases h : l = j
    · subst h
      rw [update_self, update_self]
    · rw [update_of_ne h, update_of_ne (fun h' => h (Fin.succAbove_right_injective h')),
        Fin.insertNth_apply_succAbove]

/-- **Removal of all marks outside a set.** The weight does not depend on the positions of the
marks outside `I`, as long as all marks lie in the set that carries the modes. -/
theorem exists_reduced_marks {U : Set Point} {f : ℕ → Point → ℂ} {freq : ℕ → ℝ}
    (hf : OrthonormalModes f) (hU : CarriedBy f U) {p : Point} (hp : p ∈ U) :
    ∀ (m : ℕ) (w : MarkedPoint m → ℂ), JointTest w → ∀ I : Finset (Fin (m + 1)), 0 ∈ I →
      (∀ j ∉ I, ∀ z : MarkedPoint m, (∀ l, z.1 l ∈ U) → ∀ q ∈ U,
        w (update z.1 j q, z.2) = w z) →
      ∃ (n : ℕ) (e : Fin (n + 1) → Fin (m + 1)) (w' : MarkedPoint n → ℂ),
        StrictMono e ∧ e 0 = 0 ∧ (∀ j, j ∈ I ↔ j ∈ range e) ∧ JointTest w' ∧
        (∀ k, cyclicTrace f freq w k = cyclicTrace f freq w' k) ∧
        (∀ z' ∈ tsupport w', ∃ z ∈ tsupport w, (∀ l, z'.1 l = z.1 (e l)) ∧
          (∀ l, markTime z'.2 l = markTime z.2 (e l)) ∧ ∑ l, z'.2 l = ∑ l, z.2 l) ∧
        ∀ (σ : Point → Point) (l : Fin (n + 1)),
          (∀ z : MarkedPoint m, w (update z.1 (e l) (σ (z.1 (e l))), z.2) = w z) →
          ∀ z' : MarkedPoint n, w' (update z'.1 l (σ (z'.1 l)), z'.2) = w' z' := by
  intro m
  induction m with
  | zero =>
    intro w hw I h0 _
    refine ⟨0, id, w, strictMono_id, rfl, fun j => ?_, hw, fun _ => rfl,
      fun z hz => ⟨z, hz, fun _ => rfl, fun _ => rfl, rfl⟩, fun _ _ h => h⟩
    rw [show j = 0 from Fin.fin_one_eq_zero j]
    exact ⟨fun _ => ⟨0, rfl⟩, fun _ => h0⟩
  | succ m ih =>
    intro w hw I h0 hind
    by_cases hI : ∀ j, j ∈ I
    · exact ⟨m + 1, id, w, strictMono_id, rfl, fun j => ⟨fun _ => ⟨j, rfl⟩, fun _ => hI j⟩, hw,
        fun _ => rfl, fun z hz => ⟨z, hz, fun _ => rfl, fun _ => rfl, rfl⟩, fun _ _ h => h⟩
    obtain ⟨j, hj⟩ := not_forall.mp hI
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (show j ≠ 0 from fun h => hj (h ▸ h0))
    let I₁ : Finset (Fin (m + 1)) := Finset.univ.filter fun l => i.succ.succAbove l ∈ I
    have hmem (l) : l ∈ I₁ ↔ i.succ.succAbove l ∈ I := by simp [I₁]
    have hzero : i.succ.succAbove 0 = 0 := Fin.succ_succAbove_zero i
    have hind₁ : ∀ j ∉ I₁, ∀ z : MarkedPoint m, (∀ l, z.1 l ∈ U) → ∀ q ∈ U,
        removeMark i p w (update z.1 j q, z.2) = removeMark i p w z := by
      intro j hj' z hz q hq
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      change w (i.succ.insertNth p (update z.1 j q), splitDelay i z.2 t) =
        w (i.succ.insertNth p z.1, splitDelay i z.2 t)
      rw [insertNth_update_point]
      refine hind _ (fun h => hj' ((hmem j).mpr h))
        (i.succ.insertNth p z.1, splitDelay i z.2 t) (fun l => ?_) q hq
      induction l using i.succ.succAboveCases with
      | x => simpa only [Fin.insertNth_apply_same] using hp
      | p l => simpa only [Fin.insertNth_apply_succAbove] using hz l
    obtain ⟨n, e, w', he, he0, hrange, hw', htr, hsupp, heven⟩ :=
      ih _ (jointTest_removeMark i p hw) I₁ ((hmem 0).mpr (hzero.symm ▸ h0)) hind₁
    refine ⟨n, i.succ.succAbove ∘ e, w', (Fin.strictMono_succAbove _).comp he, ?_,
      fun l => ?_, hw', fun k => ?_, fun z' hz' => ?_, fun σ l h z' => ?_⟩
    · rw [comp_apply, he0, hzero]
    · induction l using i.succ.succAboveCases with
      | x =>
        exact ⟨fun h => absurd h hj, fun ⟨a, ha⟩ => absurd ha (Fin.succAbove_ne _ _)⟩
      | p l =>
        rw [← hmem, hrange]
        exact ⟨fun ⟨a, ha⟩ => ⟨a, congrArg i.succ.succAbove ha⟩,
          fun ⟨a, ha⟩ => ⟨a, Fin.succAbove_right_injective ha⟩⟩
    · rw [cyclicTrace_removeMark hf hU hw i (p := p) (fun z hz => ?_) k, htr k]
      have h1 := hind i.succ hj z hz p hp
      have h2 : (i.succ.insertNth p (i.succ.removeNth z.1) : Fin (m + 2) → Point) =
          update z.1 i.succ p := Fin.insertNth_removeNth _ _ _
      rw [h2, h1]
    · obtain ⟨y, hy, h1, h2, h3⟩ := hsupp z' hz'
      obtain ⟨t, ht⟩ := exists_of_mem_tsupport_removeMark i p hw hy
      have hjoin : joinDelay i (insertMark i p (y, t)).2 = y.2 := joinDelay_splitDelay i y.2 t
      refine ⟨insertMark i p (y, t), ht, fun l => ?_, fun l => ?_, ?_⟩
      · rw [h1]
        exact (Fin.insertNth_apply_succAbove (α := fun _ => Point) i.succ p y.1 (e l)).symm
      · rw [h2, comp_apply, ← markTime_joinDelay, hjoin]
      · rw [h3, ← sum_joinDelay i (insertMark i p (y, t)).2, hjoin]
    · refine heven σ l (fun z => integral_congr_ae (ae_of_all _ fun t => ?_)) z'
      change w (i.succ.insertNth p (update z.1 (e l) (σ (z.1 (e l)))), splitDelay i z.2 t) =
        w (i.succ.insertNth p z.1, splitDelay i z.2 t)
      rw [insertNth_update_point]
      have h1 := h (i.succ.insertNth p z.1, splitDelay i z.2 t)
      simp only [comp_apply] at h1
      rwa [Fin.insertNth_apply_succAbove] at h1

end HearingTetrahedra.Wave.ImageEvaluation
