import HearingTetrahedra.Wave.PeriodicTrace.DelayTransform
import HearingTetrahedra.Wave.ImageEvaluation.CyclicSymmetry
import HearingTetrahedra.Wave.ImageEvaluation.FiberIntegral

/-!
# Removal of one mark from the cyclic trace

If the weight does not depend on the position of one mark, orthonormality of the modes joins
the two gaps next to that mark. The marked cyclic trace is then the trace with one mark less,
and its weight is the integral of the old weight over all splittings of the joined delay.
-/

noncomputable section

open MeasureTheory Complex Set
open scoped ComplexConjugate ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m : ℕ} {f : ℕ → Point → ℂ} {freq : ℕ → ℝ}

/-- Splitting of the delay in the gap `i`: the new gap after it receives the delay `t`. -/
def splitDelay (i : Fin (m + 1)) (r : Fin (m + 1) → ℝ) (t : ℝ) : Fin (m + 2) → ℝ :=
  i.succ.insertNth t (r - Pi.single i t)

/-- Joining of the gap `i` with the gap after it. -/
def joinDelay (i : Fin (m + 1)) (s : Fin (m + 2) → ℝ) : Fin (m + 1) → ℝ :=
  i.succ.removeNth s + Pi.single i (s i.succ)

/-- Joining undoes splitting. -/
theorem joinDelay_splitDelay (i : Fin (m + 1)) (r : Fin (m + 1) → ℝ) (t : ℝ) :
    joinDelay i (splitDelay i r t) = r := by
  funext l
  simp [joinDelay, splitDelay]

/-- Splitting undoes joining. -/
theorem splitDelay_joinDelay (i : Fin (m + 1)) (s : Fin (m + 2) → ℝ) :
    splitDelay i (joinDelay i s) (s i.succ) = s := by
  simp [joinDelay, splitDelay]

/-- The tuple with one more mark at the position `p` in the gap `i`. -/
def insertMark (i : Fin (m + 1)) (p : Point) (q : MarkedPoint m × ℝ) : MarkedPoint (m + 1) :=
  (i.succ.insertNth p q.1.1, splitDelay i q.1.2 q.2)

/-- The weight with the mark after the gap `i` removed: the mark is put at `p`, and the weight
is integrated over the splittings of the delay. -/
def removeMark (i : Fin (m + 1)) (p : Point) (w : MarkedPoint (m + 1) → ℂ) (z : MarkedPoint m) :
    ℂ :=
  ∫ t, w (insertMark i p (z, t))

/-- Insertion of a mark is smooth. -/
theorem contDiff_insertMark (i : Fin (m + 1)) (p : Point) : ContDiff ℝ ∞ (insertMark i p) := by
  refine ContDiff.prodMk (contDiff_pi.mpr ?_) (contDiff_pi.mpr ?_)
  · rw [i.succ.forall_iff_succAbove]
    constructor
    · simp only [Fin.insertNth_apply_same]
      exact contDiff_const
    · intro l
      simp only [Fin.insertNth_apply_succAbove]
      fun_prop
  · rw [i.succ.forall_iff_succAbove]
    constructor
    · simp only [splitDelay, Fin.insertNth_apply_same]
      fun_prop
    · intro l
      simp only [splitDelay, Fin.insertNth_apply_succAbove, Pi.sub_apply]
      by_cases h : l = i
      · subst h
        simp only [Pi.single_eq_same]
        fun_prop
      · simp only [Pi.single_eq_of_ne h]
        fun_prop

/-- Insertion of a mark is a closed embedding. -/
theorem isClosedEmbedding_insertMark (i : Fin (m + 1)) (p : Point) :
    Topology.IsClosedEmbedding (insertMark i p) := by
  refine Function.LeftInverse.isClosedEmbedding
    (f := fun z : MarkedPoint (m + 1) =>
      (((i.succ.removeNth z.1, joinDelay i z.2), z.2 i.succ) : MarkedPoint m × ℝ))
    ?_ ?_ (contDiff_insertMark i p).continuous
  · rintro ⟨⟨x, r⟩, t⟩
    refine Prod.ext (Prod.ext ?_ (joinDelay_splitDelay i r t)) ?_
    · simp [insertMark]
    · simp [insertMark, splitDelay]
  · refine Continuous.prodMk (Continuous.prodMk ?_ ?_) (by fun_prop)
    · exact continuous_pi fun l => by
        simp only [Fin.removeNth]
        fun_prop
    · refine continuous_pi fun l => ?_
      simp only [joinDelay, Fin.removeNth, Pi.add_apply]
      by_cases h : l = i
      · subst h
        simp only [Pi.single_eq_same]
        fun_prop
      · simp only [Pi.single_eq_of_ne h]
        fun_prop

/-- Removal of a mark keeps joint tests. -/
theorem jointTest_removeMark (i : Fin (m + 1)) (p : Point) {w : MarkedPoint (m + 1) → ℂ}
    (h : JointTest w) : JointTest (removeMark i p w) :=
  ⟨contDiff_fiberIntegral (h.1.comp (contDiff_insertMark i p))
      (h.2.comp_isClosedEmbedding (isClosedEmbedding_insertMark i p)),
    hasCompactSupport_fiberIntegral (h.2.comp_isClosedEmbedding (isClosedEmbedding_insertMark i p))⟩

private theorem succAbove_add_one (i l : Fin (m + 1)) :
    i.succ.succAbove l + 1 = if l = i then i.succ else i.succ.succAbove (l + 1) := by
  rcases i with ⟨i, hi⟩
  rcases l with ⟨l, hl⟩
  split_ifs with h
  · simp only [Fin.mk.injEq] at h
    subst h
    apply Fin.ext
    simp [Fin.succAbove, Fin.lt_def, Fin.val_add_one, Fin.ext_iff]
    omega
  · simp only [Fin.mk.injEq] at h
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_add_one, Fin.ext_iff, Fin.val_last,
      Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> simp_all [Fin.val_add_one, Fin.ext_iff] <;> grind

private theorem succ_add_one (i : Fin (m + 1)) : i.succ + 1 = i.succ.succAbove (i + 1) := by
  rcases i with ⟨i, hi⟩
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_add_one, Fin.ext_iff, Fin.val_last,
    Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> simp_all [Fin.val_add_one, Fin.ext_iff]

/-- The kernel of a mode vector with an inserted mode, without the two factors at the inserted
mark. -/
private def restKernel (f : ℕ → Point → ℂ) (i : Fin (m + 1)) (a : ℕ) (n : Fin (m + 1) → ℕ)
    (x : Fin (m + 1) → Point) : ℂ :=
  f a (x (i + 1)) * conj (f (n i) (x i)) *
    ∏ l ∈ Finset.univ.erase i, f (n l) (x (l + 1)) * conj (f (n l) (x l))

private theorem restKernel_same (i : Fin (m + 1)) (n : Fin (m + 1) → ℕ)
    (x : Fin (m + 1) → Point) : restKernel f i (n i) n x = modeKernel f n x := by
  rw [restKernel, modeKernel, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

private theorem modeKernel_insert (i : Fin (m + 1)) (a : ℕ) (n : Fin (m + 1) → ℕ) (y : Point)
    (x : Fin (m + 1) → Point) :
    modeKernel f (i.succ.insertNth a n) (i.succ.insertNth y x) =
      f (n i) y * conj (f a y) * restKernel f i a n x := by
  rw [modeKernel, Fin.prod_univ_succAbove _ i.succ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    restKernel]
  simp only [succ_add_one, succAbove_add_one, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, if_true]
  have h : ∏ l ∈ Finset.univ.erase i, f (n l)
        ((i.succ.insertNth y x : Fin (m + 2) → Point) (if l = i then i.succ else
          i.succ.succAbove (l + 1))) * conj (f (n l) (x l)) =
      ∏ l ∈ Finset.univ.erase i, f (n l) (x (l + 1)) * conj (f (n l) (x l)) := by
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [if_neg (Finset.ne_of_mem_erase hl), Fin.insertNth_apply_succAbove]
  rw [h]
  ring

private theorem delayPhase_split (i : Fin (m + 1)) (l : Fin (m + 2) → ℝ) (l' r : Fin (m + 1) → ℝ)
    (h1 : l i.succ = l' i) (h2 : ∀ j, l (i.succ.succAbove j) = l' j) (t : ℝ) :
    delayPhase l (splitDelay i r t) = delayPhase l' r := by
  unfold delayPhase
  congr 3
  rw [Fin.sum_univ_succAbove _ i.succ]
  simp only [splitDelay, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, h1, h2,
    Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i (f := fun x => l' x * (Pi.single i t : Fin (m + 1) → ℝ) x)
    (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero]) (by simp), Pi.single_eq_same]
  ring

private theorem modeKernel_integrable (hf : OrthonormalModes f) (n : Fin (m + 1) → ℕ) :
    Integrable (modeKernel f n) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin (m + 1) => (volume : Measure Point))
    (f := fun j x => f (n (j - 1)) x * conj (f (n j) x))
    (fun j => (hf.memLp _).integrable_mul (hf.memLp _).star)
  refine h.congr (.of_forall fun x => ?_)
  simp only [modeKernel, Finset.prod_mul_distrib]
  congr 1
  rw [← Equiv.prod_comp (Equiv.addRight (1 : Fin (m + 1))) (fun i => f (n (i - 1)) (x i))]
  simp

/-- The change of variables that separates one mark and one delay. -/
private theorem integral_separate (j : Fin (m + 2)) (H : MarkedPoint (m + 1) → ℂ) :
    ∫ z, H z = ∫ q : Point × ((Fin (m + 1) → Point) × (ℝ × (Fin (m + 1) → ℝ))),
      H (j.insertNth q.1 q.2.1, j.insertNth q.2.2.1 q.2.2.2) := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => Point) j).symm
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) j).symm
  have h3 := (h1.prod h2).comp (volume_preserving_prodAssoc (α₁ := Point)
    (β₁ := Fin (m + 1) → Point) (γ₁ := ℝ × (Fin (m + 1) → ℝ))).symm
  have he := h3.integral_comp
    ((MeasurableEquiv.prodAssoc.symm.trans (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => Point) j).symm
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) j).symm)).measurableEmbedding) H
  exact he.symm

/-- A shift of one coordinate by a multiple of a parameter is continuous. -/
private theorem continuous_shift (i : Fin (m + 1)) (c : ℝ) :
    Continuous fun q : ℝ × (Fin (m + 1) → ℝ) => q.2 + Pi.single i (c * q.1) := by
  refine continuous_pi fun l => ?_
  simp only [Pi.add_apply]
  by_cases h : l = i
  · subst h
    simp only [Pi.single_eq_same]
    fun_prop
  · simp only [Pi.single_eq_of_ne h]
    fun_prop

/-- Integration over the splittings of one delay. -/
theorem integral_split (i : Fin (m + 1)) (G : (Fin (m + 2) → ℝ) → ℂ)
    (hG : Integrable fun q : (Fin (m + 1) → ℝ) × ℝ => G (splitDelay i q.1 q.2)) :
    ∫ q : ℝ × (Fin (m + 1) → ℝ), G (i.succ.insertNth q.1 q.2) =
      ∫ r, ∫ t, G (splitDelay i r t) := by
  let S : ℝ × (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin (m + 1) → ℝ) :=
    { toFun := fun q => (q.1, q.2 + Pi.single i (-q.1))
      invFun := fun q => (q.1, q.2 + Pi.single i q.1)
      left_inv := fun q => by
        ext l
        · rfl
        · by_cases h : l = i
          · subst h; simp
          · simp [Pi.single_eq_of_ne h]
      right_inv := fun q => by
        ext l
        · rfl
        · by_cases h : l = i
          · subst h; simp
          · simp [Pi.single_eq_of_ne h]
      measurable_toFun := by
        have h : Measurable fun q : ℝ × (Fin (m + 1) → ℝ) => (q.1, q.2 + Pi.single i (-q.1)) := by
          simpa only [neg_mul, one_mul] using
            (continuous_fst.prodMk (continuous_shift i (-1))).measurable
        exact h
      measurable_invFun := by
        have h : Measurable fun q : ℝ × (Fin (m + 1) → ℝ) => (q.1, q.2 + Pi.single i q.1) := by
          simpa only [one_mul] using
            (continuous_fst.prodMk (continuous_shift i 1)).measurable
        exact h }
  have hsm : Measurable fun q : ℝ × (Fin (m + 1) → ℝ) => q.2 + Pi.single i (-q.1) := by
    simpa only [neg_mul, one_mul] using (continuous_shift i (-1)).measurable
  let g : ℝ → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun t r => r + Pi.single i (-t)
  have hg : ∀ᵐ t : ℝ, Measure.map (g t) MeasureTheory.volume = MeasureTheory.volume :=
    .of_forall fun t => (measurePreserving_add_right MeasureTheory.volume _).map_eq
  have hS : MeasurePreserving S :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := g) hsm hg
  rw [← hS.integral_comp S.measurableEmbedding]
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure (Fin (m + 1) → ℝ)))
    (ν := (volume : Measure ℝ)))
  rw [← integral_prod _ hG, Measure.volume_eq_prod,
    ← hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  congr 1
  funext q
  simp [S, splitDelay, sub_eq_add_neg, Pi.single_neg]

/-- The insertion of one position and one delay as separate variables is a closed embedding. -/
private theorem isClosedEmbedding_insertPair (j : Fin (m + 2)) (p : Point) :
    Topology.IsClosedEmbedding fun q : (Fin (m + 1) → Point) × (ℝ × (Fin (m + 1) → ℝ)) =>
      ((j.insertNth p q.1, j.insertNth q.2.1 q.2.2) : MarkedPoint (m + 1)) := by
  refine Function.LeftInverse.isClosedEmbedding (f := fun z : MarkedPoint (m + 1) =>
    ((j.removeNth z.1, (z.2 j, j.removeNth z.2)) :
      (Fin (m + 1) → Point) × (ℝ × (Fin (m + 1) → ℝ)))) ?_ ?_ ?_
  · intro q
    simp
  · refine Continuous.prodMk ?_ (Continuous.prodMk (by fun_prop) ?_)
    · exact continuous_pi fun l => (continuous_apply _).comp continuous_fst
    · exact continuous_pi fun l => (continuous_apply _).comp continuous_snd
  · exact Continuous.prodMk (Continuous.finInsertNth j continuous_const continuous_fst)
      (Continuous.finInsertNth j (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd))

private theorem continuous_phase (l : Fin (m + 1) → ℝ) : Continuous (delayPhase l) :=
  continuous_delayPhase.comp (f := fun s : Fin (m + 1) → ℝ => (l, s)) (by fun_prop)

/-- The trace integral of a weight with one mark fixed, before the splitting is integrated. -/
private theorem integrable_fixed (hf : OrthonormalModes f) {w : MarkedPoint (m + 1) → ℂ}
    (hw : JointTest w) (i : Fin (m + 1)) (p : Point) (n : Fin (m + 1) → ℕ)
    (l : Fin (m + 2) → ℝ) :
    Integrable (fun q : (Fin (m + 1) → Point) × (ℝ × (Fin (m + 1) → ℝ)) =>
      w (i.succ.insertNth p q.1, i.succ.insertNth q.2.1 q.2.2) *
        (modeKernel f n q.1 * delayPhase l (i.succ.insertNth q.2.1 q.2.2)))
      (volume.prod volume) := by
  have hins := isClosedEmbedding_insertPair (m := m) i.succ p
  exact integrable_weight_kernel (w := fun q : (Fin (m + 1) → Point) × (ℝ × (Fin (m + 1) → ℝ)) =>
    w (i.succ.insertNth p q.1, i.succ.insertNth q.2.1 q.2.2)) (hw.1.continuous.comp hins.continuous)
    (hw.2.comp_isClosedEmbedding hins) (modeKernel_integrable hf n)
    (φ := fun q : ℝ × (Fin (m + 1) → ℝ) => delayPhase l (i.succ.insertNth q.1 q.2))
    ((continuous_phase l).comp (Continuous.finInsertNth i.succ continuous_fst continuous_snd))
    (fun q => norm_delayPhase _ _)

/-- At fixed positions the integral over the delays joins the two gaps. -/
private theorem integral_delays {w : MarkedPoint (m + 1) → ℂ} (hw : JointTest w)
    (i : Fin (m + 1)) (p : Point) (x : Fin (m + 1) → Point) (K : ℂ) {l : Fin (m + 2) → ℝ}
    {l' : Fin (m + 1) → ℝ} (h1 : l i.succ = l' i) (h2 : ∀ j, l (i.succ.succAbove j) = l' j) :
    ∫ q : ℝ × (Fin (m + 1) → ℝ), w (i.succ.insertNth p x, i.succ.insertNth q.1 q.2) *
      (K * delayPhase l (i.succ.insertNth q.1 q.2)) =
      ∫ r, removeMark i p w (x, r) * (K * delayPhase l' r) := by
  have hc : Topology.IsClosedEmbedding fun q : (Fin (m + 1) → ℝ) × ℝ =>
      (((x, q.1), q.2) : MarkedPoint m × ℝ) :=
    Function.LeftInverse.isClosedEmbedding (f := fun q : MarkedPoint m × ℝ => (q.1.2, q.2))
      (fun q => rfl) (by fun_prop) (by fun_prop)
  have hW : Continuous fun q : MarkedPoint m × ℝ => w (insertMark i p q) :=
    (hw.1.comp (contDiff_insertMark i p)).continuous
  have hWs : HasCompactSupport fun q : MarkedPoint m × ℝ => w (insertMark i p q) :=
    hw.2.comp_isClosedEmbedding (isClosedEmbedding_insertMark i p)
  have hG : Integrable fun q : (Fin (m + 1) → ℝ) × ℝ =>
      w (i.succ.insertNth p x, splitDelay i q.1 q.2) *
        (K * delayPhase l (splitDelay i q.1 q.2)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hW.comp hc.continuous).mul (continuous_const.mul ((continuous_phase l).comp
        ((contDiff_insertMark i p).continuous.snd.comp hc.continuous)))
    · exact (hWs.comp_isClosedEmbedding hc).mul_right
  refine (integral_split i (fun s => w (i.succ.insertNth p x, s) * (K * delayPhase l s))
    hG).trans ?_
  congr 1
  funext r
  simp only [delayPhase_split i l l' r h1 h2]
  rw [integral_mul_const]
  rfl

/-- Two integrable functions on products with equal partial integrals have equal integrals. -/
private theorem integral_eq_of_partial {X V V' : Type*} [MeasureSpace X] [MeasureSpace V]
    [MeasureSpace V'] [SFinite (volume : Measure X)] [SFinite (volume : Measure V)]
    [SFinite (volume : Measure V')] {E : X × V → ℂ} {E' : X × V' → ℂ}
    (h : Integrable E (volume.prod volume)) (h' : Integrable E' (volume.prod volume))
    (he : ∀ x, ∫ s, E (x, s) = ∫ r, E' (x, r)) : ∫ q, E q = ∫ q, E' q := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod, integral_prod _ h, integral_prod _ h']
  simp only [he]

/-- The trace integral with one mark removed converges. -/
private theorem integrable_removed (hf : OrthonormalModes f) {u : MarkedPoint m → ℂ}
    (hu : JointTest u) (n : Fin (m + 1) → ℕ) (l' : Fin (m + 1) → ℝ) :
    Integrable (fun z : (Fin (m + 1) → Point) × (Fin (m + 1) → ℝ) =>
      u z * (modeKernel f n z.1 * delayPhase l' z.2)) (volume.prod volume) :=
  integrable_weight_kernel hu.1.continuous hu.2 (modeKernel_integrable hf n)
    (continuous_phase l') (norm_delayPhase l')

/-- The integral with one mark fixed is the trace integral of the weight with the mark removed. -/
private theorem integral_fixed (hf : OrthonormalModes f) {w : MarkedPoint (m + 1) → ℂ}
    (hw : JointTest w) (i : Fin (m + 1)) (p : Point) (n : Fin (m + 1) → ℕ)
    {l : Fin (m + 2) → ℝ} {l' : Fin (m + 1) → ℝ} (h1 : l i.succ = l' i)
    (h2 : ∀ j, l (i.succ.succAbove j) = l' j) :
    ∫ q : (Fin (m + 1) → Point) × (ℝ × (Fin (m + 1) → ℝ)),
      w (i.succ.insertNth p q.1, i.succ.insertNth q.2.1 q.2.2) *
        (modeKernel f n q.1 * delayPhase l (i.succ.insertNth q.2.1 q.2.2)) =
      ∫ z : MarkedPoint m, removeMark i p w z * (modeKernel f n z.1 * delayPhase l' z.2) :=
  integral_eq_of_partial (integrable_fixed hf hw i p n l)
    (integrable_removed hf (jointTest_removeMark i p hw) n l')
    fun x => integral_delays hw i p x (modeKernel f n x) h1 h2

/-- The position of the free mark factors out of the trace integral. -/
private theorem integral_free {U : Set Point} (hU : CarriedBy f U)
    {w : MarkedPoint (m + 1) → ℂ} (i : Fin (m + 1)) {p : Point}
    (h : ∀ z : MarkedPoint (m + 1), (∀ j, z.1 j ∈ U) →
      w z = w (i.succ.insertNth p (i.succ.removeNth z.1), z.2)) (a : ℕ)
    (n : Fin (m + 1) → ℕ) (l : Fin (m + 2) → ℝ) :
    (∫ z : MarkedPoint (m + 1), w z *
      (modeKernel f (i.succ.insertNth a n) z.1 * delayPhase l z.2)) =
      (∫ y, f (n i) y * conj (f a y)) *
        ∫ q : (Fin (m + 1) → Point) × (ℝ × (Fin (m + 1) → ℝ)),
          w (i.succ.insertNth p q.1, i.succ.insertNth q.2.1 q.2.2) *
            (restKernel f i a n q.1 * delayPhase l (i.succ.insertNth q.2.1 q.2.2)) := by
  have he : (∫ z : MarkedPoint (m + 1), w z *
      (modeKernel f (i.succ.insertNth a n) z.1 * delayPhase l z.2)) =
      ∫ z : MarkedPoint (m + 1), w (i.succ.insertNth p (i.succ.removeNth z.1), z.2) *
        (modeKernel f (i.succ.insertNth a n) z.1 * delayPhase l z.2) := by
    apply integral_congr_ae
    filter_upwards [hU.ae_marks (i.succ.insertNth a n)] with z hz
    by_cases hU : ∀ j, z.1 j ∈ U
    · rw [h z hU]
    · push Not at hU
      obtain ⟨j, hj⟩ := hU
      have h0 : modeKernel f (i.succ.insertNth a n) z.1 = 0 := by
        unfold modeKernel
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        rw [hz j hj]
        simp
      rw [h0]
      ring
  rw [he, integral_separate i.succ]
  refine Eq.trans ?_ (integral_prod_mul (fun y => f (n i) y * conj (f a y)) _)
  congr 1
  funext q
  simp only [modeKernel_insert, Fin.removeNth_insertNth]
  ring

/-- One term of the trace with a mark on which the weight does not depend. -/
private theorem cyclicMode_remove {U : Set Point} (hf : OrthonormalModes f) (hU : CarriedBy f U)
    {w : MarkedPoint (m + 1) → ℂ} (hw : JointTest w) (i : Fin (m + 1)) {p : Point}
    (h : ∀ z : MarkedPoint (m + 1), (∀ j, z.1 j ∈ U) →
      w z = w (i.succ.insertNth p (i.succ.removeNth z.1), z.2)) (k : ℝ) (a : ℕ)
    (n : Fin (m + 1) → ℕ) :
    cyclicMode f freq w k (i.succ.insertNth a n) =
      if n i = a then cyclicMode f freq (removeMark i p w) k n else 0 := by
  unfold cyclicMode
  rw [integral_free hU i h, hf.orth (n i) a]
  split_ifs with ha
  · subst ha
    simp only [restKernel_same]
    rw [one_mul, integral_fixed hf hw i p n (l' := fun j => k - freq (n j)) (by simp) (by simp)]
  · simp

/-- If the weight does not depend on the mark after the gap `i` when all marks lie in the set
that carries the modes, the mark can be removed. -/
theorem cyclicTrace_removeMark {U : Set Point} (hf : OrthonormalModes f) (hU : CarriedBy f U)
    {w : MarkedPoint (m + 1) → ℂ} (hw : JointTest w) (i : Fin (m + 1)) {p : Point}
    (h : ∀ z : MarkedPoint (m + 1), (∀ j, z.1 j ∈ U) →
      w z = w (i.succ.insertNth p (i.succ.removeNth z.1), z.2)) (k : ℝ) :
    cyclicTrace f freq w k = cyclicTrace f freq (removeMark i p w) k := by
  let e : (Fin (m + 1) → ℕ) → Fin (m + 2) → ℕ := fun n => i.succ.insertNth (n i) n
  have he : Function.Injective e := fun a b hab => by
    have := congrArg (i.succ.removeNth (α := fun _ => ℕ)) hab
    simpa [e] using this
  have hs : Function.support (cyclicMode f freq w k) ⊆ range e := by
    intro n hn
    have h1 := cyclicMode_remove (freq := freq) hf hU hw i h k (n i.succ) (i.succ.removeNth n)
    rw [Fin.insertNth_self_removeNth] at h1
    have h2 : i.succ.removeNth n i = n i.succ := by
      by_contra hc
      rw [if_neg hc] at h1
      exact hn h1
    exact ⟨i.succ.removeNth n, by simp only [e, h2, Fin.insertNth_self_removeNth]⟩
  rw [cyclicTrace, ← he.tsum_eq hs, cyclicTrace]
  congr 1
  funext n
  rw [cyclicMode_remove hf hU hw i h, if_pos rfl]

end HearingTetrahedra.Wave.ImageEvaluation
