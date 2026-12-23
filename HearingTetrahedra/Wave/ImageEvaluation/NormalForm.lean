import HearingTetrahedra.Wave.ImageEvaluation.LawReduction

/-!
# The normal form of a trace near a section

After the reduction to one mark in every window, the marks are replaced one after the other,
from the last to the first, by marks with prescribed laws of the delays between them. The first
delay after the section stays free. The resulting law is the product of the prescribed laws and
of one function of the first delay and the total delay, and this function is the joint law of
the first delay and the total delay of the given trace.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {r : ℕ} {v : Fin 4 → Point} {L : ℝ}

/-- The windows are ordered, begin after the first gap, and leave room for new marks: a new mark
whose later delays lie in the sets `J` falls into the larger window `U` and comes after every
time in the window `V`. -/
structure WindowData (r : ℕ) where
  /-- The windows of the old marks. -/
  V : Fin r → Set ℝ
  /-- The larger windows that contain also the new marks. -/
  U : Fin r → Set ℝ
  /-- The ranges of the new delays. -/
  J : Fin r → Set ℝ
  /-- The bound of the first gap. -/
  η : ℝ
  /-- The first gaps and total delays. -/
  D : Set (ℝ × ℝ)
  /-- The windows of the old marks are open. -/
  open_V : ∀ l, IsOpen (V l)
  /-- The larger windows contain the smaller ones. -/
  V_subset : ∀ l, V l ⊆ U l
  /-- The windows are ordered. -/
  ordered : ∀ i j, i < j → ∀ a ∈ V i, ∀ b ∈ V j, a < b
  /-- The windows begin after the first gap. -/
  after : ∀ l, ∀ a ∈ V l, η < a
  /-- The first gap is bounded. -/
  first : ∀ p ∈ D, p.1 ≤ η
  /-- The new delays are positive. -/
  J_pos : ∀ l, ∀ c ∈ J l, 0 < c
  /-- A new mark falls into the larger window and comes after the old one. -/
  room : ∀ p ∈ D, ∀ l, ∀ c : Fin r → ℝ, (∀ j, l ≤ j → c j ∈ J j) →
    p.2 - ∑ j ∈ Finset.Ici l, c j ∈ U l ∧ ∀ t ∈ V l, t < p.2 - ∑ j ∈ Finset.Ici l, c j

/-- The delays with old marks before the index `p` and new marks from the index `p` on. -/
def WindowData.stage (W : WindowData r) (p : ℕ) : Set (Fin (r + 2) → ℝ) :=
  {s | (∀ j, 0 < s j) ∧ (s 0, ∑ j, s j) ∈ W.D ∧
    (∀ l : Fin r, (l : ℕ) < p → markTime s l.succ.succ ∈ W.V l) ∧
    ∀ l : Fin r, p ≤ (l : ℕ) → s l.succ.succ ∈ W.J l}

/-- The time of a mark after the first two is the total delay minus the later delays. -/
theorem markTime_eq_sub (s : Fin (r + 2) → ℝ) (l : Fin r) :
    markTime s l.succ.succ = ∑ j, s j - ∑ j ∈ Finset.Ici l, s j.succ.succ := by
  have h1 : ∑ j ∈ Finset.Ici l, s j.succ.succ = ∑ j ∈ Finset.Ici l.succ.succ, s j := by
    have h2 : Finset.Ici l.succ.succ =
        (Finset.Ici l).map ((Fin.succEmb r).trans (Fin.succEmb (r + 1))) := by
      ext j
      simp only [Finset.mem_Ici, Finset.mem_map]
      constructor
      · intro hj
        have hj' : 2 ≤ (j : ℕ) := by
          have := Fin.le_def.mp hj
          simp only [Fin.val_succ] at this
          omega
        refine ⟨⟨j - 2, by omega⟩, ?_, ?_⟩
        · rw [Fin.le_def] at hj ⊢
          simp only [Fin.val_succ] at hj ⊢
          omega
        · apply Fin.ext
          change (j : ℕ) - 2 + 1 + 1 = j
          omega
      · rintro ⟨i, hi, rfl⟩
        exact Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr hi)
    rw [h2, Finset.sum_map]
    rfl
  have h3 : ∑ j, s j = ∑ j ∈ Finset.Iio l.succ.succ, s j + ∑ j ∈ Finset.Ici l.succ.succ, s j := by
    rw [← Finset.sum_union]
    · congr 1
      ext j
      simp [lt_or_ge]
    · rw [Finset.disjoint_left]
      intro j hj hj'
      exact absurd (Finset.mem_Iio.mp hj) (not_lt.mpr (Finset.mem_Ici.mp hj'))
  rw [h1, h3, markTime]
  ring

/-- Marks with positive delays have increasing times. -/
theorem markTime_lt {m : ℕ} {s : Fin (m + 1) → ℝ} (h : ∀ j, 0 < s j) {i j : Fin (m + 1)}
    (hij : i < j) : markTime s i < markTime s j := by
  unfold markTime
  refine Finset.sum_lt_sum_of_subset (Finset.Iio_subset_Iio hij.le) (Finset.mem_Iio.mpr hij)
    (by simp) (h i) fun l _ _ => (h l).le

/-- The second mark comes after the first delay. -/
theorem markTime_one {m : ℕ} (s : Fin (m + 2) → ℝ) : markTime s 1 = s 0 := by
  have h : Finset.Iio (1 : Fin (m + 2)) = {0} := by
    ext l
    rw [Finset.mem_Iio, Finset.mem_singleton]
    exact Fin.lt_one_iff l
  rw [markTime, h, Finset.sum_singleton]

/-- With exactly one mark for every window, each mark lies in its own window. -/
theorem WindowData.clear_subset_stage (W : WindowData r) {S : Set (Fin (r + 2) → ℝ)}
    (h : Clear W.V W.D S) : S ⊆ W.stage r := fun s hs => by
  obtain ⟨h1, h2, h3⟩ := h s hs
  refine ⟨h1, h2, fun l _ => ?_, fun l hl => absurd l.isLt (not_lt.mpr hl)⟩
  choose f hf using h3
  have hmono : Monotone (markTime s) := by
    intro i j hij
    rcases hij.lt_or_eq with h | h
    · exact (markTime_lt h1 h).le
    · rw [h]
  have hf1 (k) : 2 ≤ (f k : ℕ) := by
    by_contra hc
    have h4 : f k ≤ 1 := by
      rw [Fin.le_def]
      simp only [Fin.val_one]
      omega
    have h5 := hmono h4
    rw [markTime_one] at h5
    exact absurd (W.after k _ (hf k)) (not_lt.mpr (h5.trans (W.first _ h2)))
  have hf2 : StrictMono f := fun a b hab => by
    by_contra hc
    exact absurd (W.ordered a b hab _ (hf a) _ (hf b)) (not_lt.mpr (hmono (not_lt.mp hc)))
  let g : Fin r → Fin r := fun k => ⟨f k - 2, by have := hf1 k; omega⟩
  have hg : StrictMono g := fun a b hab => by
    have h4 := Fin.lt_def.mp (hf2 hab)
    have h5 := hf1 a
    rw [Fin.lt_def]
    change (f a : ℕ) - 2 < f b - 2
    omega
  have hgid : g = id := by
    refine (hg.range_inj strictMono_id).mp ?_
    rw [range_id]
    exact (Finite.injective_iff_surjective.mp hg.injective).range_eq
  have h6 : f l = l.succ.succ := by
    apply Fin.ext
    have h7 : (f l : ℕ) - 2 = l := congrArg Fin.val (congrFun hgid l)
    have := hf1 l
    simp only [Fin.val_succ]
    omega
  rw [← h6]
  exact hf l

/-- Every stage is clear for the larger windows. -/
theorem WindowData.stage_clear (W : WindowData r) (p : ℕ) : Clear W.U W.D (W.stage p) :=
  fun s hs => ⟨hs.1, hs.2.1, fun l => ⟨l.succ.succ, by
    by_cases h : (l : ℕ) < p
    · exact W.V_subset l (hs.2.2.1 l h)
    · rw [markTime_eq_sub]
      refine (W.room _ hs.2.1 l (fun j => s j.succ.succ) fun j hj => hs.2.2.2 j ?_).1
      exact (not_lt.mp h).trans (Fin.le_def.mp hj)⟩⟩

/-- At the stage before the replacement of the mark `l`, the delay after this mark is longer than
every admitted new delay. -/
theorem WindowData.lt_delay (W : WindowData r) (l : Fin r) {s : Fin (r + 2) → ℝ}
    (hs : s ∈ W.stage (l + 1)) {c : ℝ} (hc : c ∈ W.J l) : c < s l.succ.succ := by
  classical
  have h1 := (W.room _ hs.2.1 l (fun j => if j = l then c else s j.succ.succ) fun j hj => by
    by_cases hjl : j = l
    · subst hjl
      rwa [if_pos rfl]
    · rw [if_neg hjl]
      exact hs.2.2.2 j (Fin.lt_def.mp (lt_of_le_of_ne hj (Ne.symm hjl)))).2 _
    (hs.2.2.1 l (Nat.lt_succ_self _))
  have hmem : l ∈ Finset.Ici l := Finset.mem_Ici.mpr le_rfl
  rw [markTime_eq_sub, ← Finset.add_sum_erase _ _ hmem,
    ← Finset.add_sum_erase _ (fun j => if j = l then c else s j.succ.succ) hmem, if_pos rfl,
    Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)] at h1
  linarith

/-- The index of a mark other than the removed one after the removal. -/
private theorem exists_index (l j : Fin r) (h : j ≠ l) :
    ∃ x : Fin (r + 1), l.succ.succ.succAbove x = j.succ.succ ∧ (l < j → x ≠ l.succ) := by
  have h1 : j.succ.succ ≠ l.succ.succ := fun he =>
    h (Fin.succ_injective _ (Fin.succ_injective _ he))
  obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq h1
  refine ⟨x, hx, fun hlj hc => ?_⟩
  rw [hc, Fin.succAbove_succ_self] at hx
  have h2 := congrArg Fin.val hx
  simp only [Fin.val_castSucc, Fin.val_succ] at h2
  have h3 := Fin.lt_def.mp hlj
  omega

/-- The replacement of the mark `l` leads from one stage to the next. -/
theorem WindowData.moved_subset (W : WindowData r) (l : Fin r) {S : Set (Fin (r + 2) → ℝ)}
    (hS : S ⊆ W.stage (l + 1)) : movedSet l.succ S (W.J l) ⊆ W.stage l := by
  rintro t ⟨hc, s, hs, he⟩
  have hs' := hS hs
  obtain ⟨h1, h2, h3, h4⟩ := hs'
  have hlt := W.lt_delay l (hS hs) hc
  have h0 : t 0 = s 0 := by
    rw [← joinDelay_zero (Fin.succ_ne_zero l) t, he, joinDelay_zero (Fin.succ_ne_zero l)]
  have hsum : ∑ j, t j = ∑ j, s j := by
    rw [← sum_joinDelay l.succ t, he, sum_joinDelay]
  refine ⟨?_, by rw [h0, hsum]; exact h2, fun j hj => ?_, fun j hj => ?_⟩
  · rw [l.succ.succ.forall_iff_succAbove]
    refine ⟨W.J_pos l _ hc, fun x => ?_⟩
    by_cases hx : x = l.succ
    · subst hx
      have h5 := congrFun he l.succ
      rw [joinDelay_self, joinDelay_self] at h5
      rw [Fin.succAbove_succ_self]
      linarith [h1 l.succ.castSucc]
    · rw [← joinDelay_of_ne hx t, he, joinDelay_of_ne hx]
      exact h1 _
  · obtain ⟨x, hx, _⟩ := exists_index l j (fun h => by subst h; exact lt_irrefl _ hj)
    rw [← hx, ← markTime_joinDelay, he, markTime_joinDelay, hx]
    exact h3 j (hj.trans (Nat.lt_succ_self _))
  · by_cases hjl : j = l
    · subst hjl
      exact hc
    · have h5 : l < j := lt_of_le_of_ne (Fin.le_def.mpr hj) (Ne.symm hjl)
      obtain ⟨x, hx, hxl⟩ := exists_index l j hjl
      rw [← hx, ← joinDelay_of_ne (hxl h5) t, he, joinDelay_of_ne (hxl h5), hx]
      exact h4 j (Fin.lt_def.mp h5)

/-- The law is a product of the prescribed laws of the delays after the marks from the index `p`
on, and of a function of the first delays and the total delay. -/
def Factors (κ : Fin r → ℝ → ℝ) (p : ℕ) (Φ : (Fin (r + 2) → ℝ) → ℝ) : Prop :=
  ∃ b : (Fin (r + 2) → ℝ) → ℝ,
    (∀ s, Φ s = b s * ∏ l ∈ Finset.univ.filter (fun l : Fin r => p ≤ (l : ℕ)), κ l (s l.succ.succ)) ∧
    ∀ s s', (∀ j : Fin (r + 2), (j : ℕ) ≤ p → s j = s' j) → ∑ j, s j = ∑ j, s' j → b s = b s'

private theorem factors_start (κ : Fin r → ℝ → ℝ) (Φ : (Fin (r + 2) → ℝ) → ℝ) :
    Factors κ r Φ := by
  refine ⟨Φ, fun s => ?_, fun s s' h1 h2 => ?_⟩
  · rw [Finset.filter_false_of_mem fun l _ => not_le.mpr l.isLt, Finset.prod_empty, mul_one]
  · congr 1
    funext j
    by_cases hj : (j : ℕ) ≤ r
    · exact h1 j hj
    · have h3 : j = Fin.last (r + 1) := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      rw [Fin.sum_univ_castSucc s, Fin.sum_univ_castSucc s',
        Finset.sum_congr rfl fun i _ => h1 i.castSucc (by simp only [Fin.val_castSucc]; omega)] at h2
      rw [h3]
      linarith

private theorem split_later (l j : Fin r) (h : l < j) (s : Fin (r + 2) → ℝ) (t : ℝ) :
    splitDelay l.succ (joinDelay l.succ s) t j.succ.succ = s j.succ.succ := by
  obtain ⟨x, hx, hxl⟩ := exists_index l j h.ne'
  rw [← hx, splitDelay, Fin.insertNth_apply_succAbove, Pi.sub_apply, Pi.single_eq_of_ne (hxl h),
    sub_zero, joinDelay_of_ne (hxl h)]

private theorem split_earlier (l : Fin r) (j : Fin (r + 2)) (h : (j : ℕ) ≤ l) (s : Fin (r + 2) → ℝ)
    (t : ℝ) : splitDelay l.succ (joinDelay l.succ s) t j = s j := by
  have h1 : j ≠ l.succ.succ := fun he => by
    rw [he] at h
    simp only [Fin.val_succ] at h
    omega
  obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq h1
  have hxl : x ≠ l.succ := fun hc => by
    rw [hc, Fin.succAbove_succ_self] at hx
    have h2 := congrArg Fin.val hx
    simp only [Fin.val_castSucc, Fin.val_succ] at h2
    omega
  rw [← hx, splitDelay, Fin.insertNth_apply_succAbove, Pi.sub_apply, Pi.single_eq_of_ne hxl,
    sub_zero, joinDelay_of_ne hxl]

private theorem split_middle (l : Fin r) (s : Fin (r + 2) → ℝ) (t : ℝ) :
    splitDelay l.succ (joinDelay l.succ s) t l.succ.castSucc = joinDelay l.succ s l.succ - t := by
  rw [← Fin.succAbove_succ_self, splitDelay, Fin.insertNth_apply_succAbove, Pi.sub_apply,
    Pi.single_eq_same]

private theorem factors_step (κ : Fin r → ℝ → ℝ) (l : Fin r) {Φ : (Fin (r + 2) → ℝ) → ℝ}
    (h : Factors κ (l + 1) Φ) : Factors κ l (moveLaw l.succ Φ (κ l)) := by
  obtain ⟨b, h1, h2⟩ := h
  refine ⟨fun s => ∫ t, b (splitDelay l.succ (joinDelay l.succ s) t), fun s => ?_,
    fun s s' h3 h4 => ?_⟩
  · have h5 (t : ℝ) : Φ (splitDelay l.succ (joinDelay l.succ s) t) =
        b (splitDelay l.succ (joinDelay l.succ s) t) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin r => (l : ℕ) + 1 ≤ j), κ j (s j.succ.succ) := by
      rw [h1]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [split_later l j (Fin.lt_def.mpr (Finset.mem_filter.mp hj).2)]
    have h6 : Finset.univ.filter (fun j : Fin r => (l : ℕ) ≤ j) =
        insert l (Finset.univ.filter fun j : Fin r => (l : ℕ) + 1 ≤ j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [moveLaw, mergeLaw]
    simp only [h5]
    rw [integral_mul_const, h6, Finset.prod_insert (by simp)]
    ring
  · let c := joinDelay l.succ s l.succ - joinDelay l.succ s' l.succ
    change ∫ t, b (splitDelay l.succ (joinDelay l.succ s) t) =
      ∫ t, b (splitDelay l.succ (joinDelay l.succ s') t)
    rw [← integral_add_right_eq_self
      (fun t => b (splitDelay l.succ (joinDelay l.succ s) t)) c]
    congr 1
    funext t
    apply h2
    · intro j hj
      by_cases hjl : (j : ℕ) ≤ l
      · rw [split_earlier l j hjl, split_earlier l j hjl, h3 j hjl]
      · have h5 : j = l.succ.castSucc := by
          apply Fin.ext
          simp only [Fin.val_castSucc, Fin.val_succ]
          omega
        rw [h5, split_middle, split_middle]
        simp only [c]
        ring
    · rw [sum_splitDelay, sum_splitDelay, sum_joinDelay, sum_joinDelay, h4]

/-- Replacement of the marks from the last to the first: a law with one mark in every window can be
replaced by a law with the prescribed delays after all marks but the first two. -/
theorem RaySection.exists_product_law (X : RaySection v L) (forbidden : ForbiddenTrace)
    (hv : AffineIndependent ℝ v) (B : DirichletEigenbasis (tetrahedronInterior v)) {ε : ℝ}
    (hiso : IsolatedPeriod v L ε) (W : WindowData r) (hsep : X.Separates W.U W.η)
    (hD : Admissible L W.η ε W.D) {κ : Fin r → ℝ → ℝ} (hκ : ∀ l, ContDiff ℝ ∞ (κ l))
    (hκc : ∀ l, HasCompactSupport (κ l)) (hκ1 : ∀ l, ∫ t, κ l t = 1)
    (hκJ : ∀ l, tsupport (κ l) ⊆ W.J l) {Φ : (Fin (r + 2) → ℝ) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hc : HasCompactSupport Φ) (hs : tsupport Φ ⊆ W.stage r) {w : MarkedPoint (r + 1) → ℝ}
    (hw : X.Realizes ε Φ w) (q : ℕ) (hq : q ≤ r) :
    ∃ Ψ : (Fin (r + 2) → ℝ) → ℝ, ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
      tsupport Ψ ⊆ W.stage (r - q) ∧ SameEnds Φ Ψ ∧ Factors κ (r - q) Ψ ∧
      ∀ w', X.Realizes ε Ψ w' → RapidDecay fun k => dirichletTrace B w k - dirichletTrace B w' k := by
  induction q with
  | zero => exact ⟨Φ, hΦ, hc, hs, fun F _ => rfl, factors_start κ Φ, fun w' h' =>
      hw.rapidDecay_sub forbidden hv B hiso h'⟩
  | succ q ih =>
    obtain ⟨Ψ, g1, g2, g3, g4, g5, g6⟩ := ih (by omega)
    let l : Fin r := ⟨r - (q + 1), by omega⟩
    have hl : r - q = (l : ℕ) + 1 := by
      change r - q = r - (q + 1) + 1
      omega
    rw [hl] at g3 g5
    have hmove : movedSet l.succ (tsupport Ψ) (tsupport (κ l)) ⊆ W.stage l :=
      fun t ht => W.moved_subset l g3 ⟨hκJ l ht.1, ht.2⟩
    have hclear := (W.stage_clear (l + 1)).mono g3
    have hclear' := (W.stage_clear l).mono hmove
    have k1 := contDiff_moveLaw l.succ g1 g2 (hκ l)
    have k2 := hasCompactSupport_moveLaw l.succ g2 (hκc l)
    have k3 := (tsupport_moveLaw l.succ g2 (κ l)).trans hmove
    refine ⟨moveLaw l.succ Ψ (κ l), k1, k2, k3, fun F hF => ?_, factors_step κ l g5,
      fun w' h' => ?_⟩
    · rw [g4 F hF, integral_moveLaw (Fin.succ_ne_zero l) g1 g2 (hκ l) (hκc l) (hκ1 l) hF]
    · obtain ⟨u, hu⟩ := X.exists_realizes hsep hD g1 g2 hclear
      have d1 := X.rapidDecay_moveMark forbidden hv B hiso hsep hD (Fin.succ_ne_zero l) g1 g2
        (hκ l) (hκc l) (hκ1 l) (fun t ht => W.J_pos l t (hκJ l ht))
        (fun s hs t ht => W.lt_delay l (g3 hs) (hκJ l ht)) hclear hclear' hu h'
      refine rapidDecay_of_eq ((g6 u hu).add d1) fun k => ?_
      ring

end HearingTetrahedra.Wave.ImageEvaluation
