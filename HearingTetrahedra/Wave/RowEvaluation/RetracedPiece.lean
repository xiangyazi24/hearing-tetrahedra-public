import HearingTetrahedra.Wave.RowEvaluation.RetracedTrace
import HearingTetrahedra.Wave.RowEvaluation.RotatedWeight

/-!
# The local models along a retraced perpendicular

If every gap has a local model that agrees with the tetrahedron in a ball that waves cannot
leave during the gap, then the Dirichlet trace with the weight of the chain agrees with the
trace of the chain up to rapid decay.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

namespace RetracedRay

variable {r : ℕ} {v : Fin 4 → Point} {L : ℝ} {D : RetracedRay r} {row : Row}

/-- The delays of all gaps of the chain at the centre. -/
def gapDelay (D : RetracedRay r) : Fin (r + 3) → ℝ :=
  Fin.cons (D.reach + D.start) (Fin.snoc (α := fun _ => ℝ) D.delay 0)

/-- Every gap has a local model in a ball that waves cannot leave. -/
def HasModels (v : Fin 4 → Point) (D : RetracedRay r) (row : Row) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ ∀ j : Fin (r + 3),
    (tetrahedronInterior v : Set Point) ∩ Metric.ball (D.markCenter j) (D.gapDelay j + μ) =
      (D.models row j).placedDomain (D.places j) ∩ Metric.ball (D.markCenter j) (D.gapDelay j + μ)

/-- The delays at the centre are the delays of the gaps. -/
theorem gapDelay_facts (D : RetracedRay r) : D.gapDelay 0 = D.reach + D.start ∧
    (∀ j : Fin (r + 1), D.gapDelay j.castSucc.succ = D.delay j) ∧
      D.gapDelay (Fin.last (r + 2)) = 0 := by
  refine ⟨rfl, fun j => ?_, ?_⟩
  · simp only [gapDelay, Fin.cons_succ, Fin.snoc_castSucc]
  · rw [← Fin.succ_last]
    simp only [gapDelay, Fin.cons_succ, Fin.snoc_last]

/-- The delays on the support of the laws are close to the delays at the centre and positive. -/
theorem Fits.delays (h : D.Fits row L) {δ ε η t : ℝ} (hδ : δ ≤ t) (hε : ε ≤ t) (hη : η ≤ t)
    (ht : 0 ≤ t) {κ : Fin (r + 1) → ℝ → ℝ} {ρ : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hl : DelayLaws D.delay L δ ε η κ ρ g) {s : Fin (r + 3) → ℝ}
    (hs : (s (Fin.last (r + 2)), ∑ j, s j) ∈ tsupport g)
    (hs' : ∀ j : Fin (r + 1), s j.castSucc.succ ∈ tsupport (κ j)) :
    0 < s (Fin.last (r + 2)) ∧ ∀ j, |s j - D.gapDelay j| ≤ (r + 3) * t := by
  obtain ⟨d1, d2, d3⟩ := D.gapDelay_facts
  obtain ⟨h3, h4⟩ := hl.joint_support hs
  have h5 := hl.window.support h4
  simp only [mem_Ioo] at h3 h5
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrt : 0 ≤ r * t := mul_nonneg hr ht
  have hmid (j : Fin (r + 1)) : |s j.castSucc.succ - D.delay j| ≤ t := by
    have h7 := hl.support j (hs' j)
    rw [Metric.mem_closedBall, Real.dist_eq] at h7
    exact h7.trans hδ
  have h6 : |∑ j : Fin (r + 1), s j.castSucc.succ - ∑ j, D.delay j| ≤ (r + 1) * t := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hmid j).trans_eq ?_)
    simp
  have h7 := sum_marks s
  have h8 := h.total
  have h9 := abs_le.mp h6
  refine ⟨h3.1, fun j => ?_⟩
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
  · rw [d1, abs_le]
    constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]
  · rw [Fin.succ_last, d3, sub_zero, abs_of_pos h3.1]
    linarith [h3.2]
  · rw [d2]
    exact (hmid j).trans (by linarith)

/-- The support of the weight of the chain. -/
theorem mem_tsupport_chainWeight {c : Fin (r + 3) → Point → ℝ} {κ : Fin (r + 1) → ℝ → ℝ}
    {g : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {z : MarkedPoint (r + 2)}
    (hz : z ∈ tsupport (D.chainWeight c κ g f)) :
    (z.2 (Fin.last (r + 2)), ∑ j, z.2 j) ∈ tsupport g ∧
      (∀ j : Fin (r + 1), z.2 j.castSucc.succ ∈ tsupport (κ j)) ∧ ∀ j, z.1 j ∈ tsupport (c j) := by
  have hc1 : IsClosed {z : MarkedPoint (r + 2) |
      (z.2 (Fin.last (r + 2)), ∑ j, z.2 j) ∈ tsupport g} :=
    (isClosed_tsupport g).preimage (by fun_prop)
  have hc2 : IsClosed {z : MarkedPoint (r + 2) |
      ∀ j : Fin (r + 1), z.2 j.castSucc.succ ∈ tsupport (κ j)} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun j => (isClosed_tsupport (κ j)).preimage (by fun_prop)
  have hc3 : IsClosed {z : MarkedPoint (r + 2) | ∀ j, z.1 j ∈ tsupport (c j)} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun j => (isClosed_tsupport (c j)).preimage (by fun_prop)
  refine closure_minimal (t := {z : MarkedPoint (r + 2) |
    (z.2 (Fin.last (r + 2)), ∑ j, z.2 j) ∈ tsupport g} ∩ ({z : MarkedPoint (r + 2) |
      ∀ j : Fin (r + 1), z.2 j.castSucc.succ ∈ tsupport (κ j)} ∩
        {z : MarkedPoint (r + 2) | ∀ j, z.1 j ∈ tsupport (c j)})) (fun z hz => ?_)
    (hc1.inter (hc2.inter hc3)) hz
  have h1 := left_ne_zero_of_mul hz
  have h2 := left_ne_zero_of_mul h1
  exact ⟨subset_tsupport g (left_ne_zero_of_mul h2), fun j => subset_tsupport _
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h2) j (Finset.mem_univ j)),
      fun j => subset_tsupport _
        (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) j (Finset.mem_univ j))⟩

/-- The weight of the chain is smooth. -/
theorem contDiff_chainWeight {c : Fin (r + 3) → Point → ℝ} (hc : ∀ j, ContDiff ℝ ∞ (c j))
    {κ : Fin (r + 1) → ℝ → ℝ} (hκ : ∀ j, ContDiff ℝ ∞ (κ j)) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (D.chainWeight c κ g f) := by
  have h1 (j : Fin (r + 3)) : ContDiff ℝ ∞ fun z : MarkedPoint (r + 2) => z.1 j :=
    (contDiff_apply ℝ Point j).comp contDiff_fst
  have h2 (j : Fin (r + 3)) : ContDiff ℝ ∞ fun z : MarkedPoint (r + 2) => z.2 j :=
    (contDiff_apply ℝ ℝ j).comp contDiff_snd
  have h3 (j : Fin (r + 3)) : ContDiff ℝ ∞ fun z : MarkedPoint (r + 2) =>
      f ⟪z.1 j - D.base, D.frame 0⟫ :=
    hf.comp (((h1 j).sub contDiff_const).inner ℝ contDiff_const)
  refine (((hg.comp ((h2 _).prodMk (ContDiff.sum fun j _ => h2 j))).mul
    (contDiff_prod fun j _ => (hκ j).comp (h2 _))).mul ((h3 _).sub (h3 _))).mul
      (contDiff_prod fun j _ => (hc j).comp (h1 j))

/-- The Dirichlet trace of the chain weight is the trace of the chain up to rapid decay, for small
apertures and concentrated laws. -/
theorem Fits.exists_piece (h : D.Fits row L) (hv : AffineIndependent ℝ v)
    (comparison : LocalComparison) (regular : ModelsRegular) (hm : HasModels v D row) :
    ∃ R' : ℝ, 0 < R' ∧ ∃ t : ℝ, 0 < t ∧ ∀ c : Fin (r + 3) → Point → ℝ,
      (∀ j, IsAperture (c j) (D.markCenter j) R') → ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ∀ δ ε η,
        δ ≤ t → ε ≤ t → η ≤ t → ∀ κ ρ g, DelayLaws D.delay L δ ε η κ ρ g →
          ∀ B : DirichletEigenbasis (tetrahedronInterior v), RapidDecay fun k =>
            dirichletTrace B (D.chainWeight c κ g f) k -
              chainTrace (fun j => (D.models row j).modes (D.places j))
                (fun z => ((D.chainWeight c κ g f z : ℝ) : ℂ)) k := by
  obtain ⟨μ, hμ, hagree⟩ := hm
  obtain ⟨d1, d2, d3⟩ := D.gapDelay_facts
  have hdelay : ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ D.reach + D.start ∧ ∀ j, a₀ ≤ D.delay j := by
    have hpos := UnfoldsTo.delay_pos h.unfolds
    obtain ⟨a₀, ha₀, h1⟩ := exists_pos_le_all hpos
    exact ⟨min a₀ (D.reach + D.start), lt_min ha₀ (add_pos h.reach_pos h.start_pos),
      min_le_right _ _, fun j => (min_le_left _ _).trans (h1 j)⟩
  obtain ⟨a₀, ha₀, ha1, ha2⟩ := hdelay
  let t := min (a₀ / 2) (μ / 4) / (r + 3)
  have hr : (0 : ℝ) < r + 3 := by positivity
  have ht : 0 < t := div_pos (lt_min (by positivity) (by positivity)) hr
  have ht1 : (r + 3) * t = min (a₀ / 2) (μ / 4) := mul_div_cancel₀ _ hr.ne'
  refine ⟨μ / 4, by positivity, t, ht, fun c hc f hf δ ε η hδ hε hη κ ρ g hl B => ?_⟩
  have hdelays {z : MarkedPoint (r + 2)} (hz : z ∈ tsupport (D.chainWeight c κ g f)) :=
    h.delays hδ hε hη ht.le hl (mem_tsupport_chainWeight hz).1 (mem_tsupport_chainWeight hz).2.1
  have hκc (j) : IsCompact (tsupport (κ j)) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hl.support j)
  let P : ModelPiece v (r + 2) :=
    { weight := D.chainWeight c κ g f
      smooth := contDiff_chainWeight (fun j => (hc j).1) hl.smooth hl.joint_smooth hf
      compact := by
        have hK : IsCompact ((univ.pi fun j => tsupport (c j)) ×ˢ (univ.pi fun j =>
            Metric.closedBall (D.gapDelay j) ((r + 3) * t))) :=
          (isCompact_univ_pi fun j => (hc j).2.1).prod
            (isCompact_univ_pi fun j => isCompact_closedBall _ _)
        refine hK.of_isClosed_subset (isClosed_tsupport _) fun z hz => ⟨fun j _ =>
          (mem_tsupport_chainWeight hz).2.2 j, fun j _ => ?_⟩
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact (hdelays hz).2 j
      positive := fun z hz j => by
        obtain ⟨h1, h2⟩ := hdelays hz
        have h3 := abs_le.mp (h2 j)
        rw [ht1] at h3
        have h4 := min_le_left (a₀ / 2) (μ / 4)
        revert h3
        refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
        · intro h3
          rw [d1] at h3
          linarith [h3.1]
        · intro _
          rwa [Fin.succ_last]
        · intro h3
          rw [d2] at h3
          linarith [h3.1, ha2 j]
      model := D.models row
      valid := D.models_valid (UnfoldsTo.byImages h.unfolds)
      place := D.places
      region := fun j => Metric.ball (D.markCenter j) (D.gapDelay j + μ)
      isOpen := fun j => Metric.isOpen_ball
      agree := hagree
      positions := fun j => Metric.closedBall (D.markCenter j) (μ / 4)
      isCompact := fun j => isCompact_closedBall _ _
      reach := fun j => D.gapDelay j + μ / 4
      support := fun z hz j => by
        have h1 := subset_tsupport (D.chainWeight c κ g f) hz
        have h2 := abs_le.mp ((hdelays h1).2 j)
        rw [ht1] at h2
        exact ⟨Metric.ball_subset_closedBall
          ((hc j).2.2.1 ((mem_tsupport_chainWeight h1).2.2 j)), by
            linarith [h2.2, min_le_right (a₀ / 2) (μ / 4)]⟩
      causal := fun j => by
        have h0 : 0 ≤ D.gapDelay j := by
          refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
          · rw [d1]
            linarith
          · rw [Fin.succ_last, d3]
          · rw [d2]
            linarith [ha2 j]
        refine (cthickening_closedBall (by positivity) (by positivity) _).subset.trans
          (Metric.closedBall_subset_ball (by linarith)) }
  exact P.rapidDecay hv comparison regular (by omega) B

end RetracedRay

end HearingTetrahedra.Wave.RowEvaluation
