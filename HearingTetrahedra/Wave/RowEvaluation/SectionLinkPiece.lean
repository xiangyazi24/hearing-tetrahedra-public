import HearingTetrahedra.Wave.RowEvaluation.SectionLink

/-!
# Local models along a closed ray

If every gap has a local model that agrees with the tetrahedron in a ball that waves cannot
leave during the gap, then the Dirichlet trace with the weight of a chain agrees with the trace
of the chain up to rapid decay. The local models are arbitrary.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {r : ℕ} {v : Fin 4 → Point} {L : ℝ} {p d : Point}

/-- The delays at the centre are the delays of the gaps. -/
theorem linkDelay_facts (a₀ : ℝ) (a : Fin (r + 1) → ℝ) : linkDelay a₀ a 0 = a₀ ∧
    (∀ j : Fin (r + 1), linkDelay a₀ a j.castSucc.succ = a j) ∧
      linkDelay a₀ a (Fin.last (r + 2)) = 0 := by
  refine ⟨rfl, fun j => ?_, ?_⟩
  · simp only [linkDelay, Fin.cons_succ, Fin.snoc_castSucc]
  · rw [← Fin.succ_last]
    simp only [linkDelay, Fin.cons_succ, Fin.snoc_last]

/-- The delays on the support of the laws are close to the delays at the centre and positive. -/
theorem linkDelay_near {a₀ : ℝ} {a : Fin (r + 1) → ℝ} (h8 : a₀ + ∑ j, a j = L)
    {δ ε η t : ℝ} (hδ : δ ≤ t) (hε : ε ≤ t) (hη : η ≤ t)
    (ht : 0 ≤ t) {κ : Fin (r + 1) → ℝ → ℝ} {ρ : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hl : DelayLaws a L δ ε η κ ρ g) {s : Fin (r + 3) → ℝ}
    (hs : (s (Fin.last (r + 2)), ∑ j, s j) ∈ tsupport g)
    (hs' : ∀ j : Fin (r + 1), s j.castSucc.succ ∈ tsupport (κ j)) :
    0 < s (Fin.last (r + 2)) ∧ ∀ j, |s j - linkDelay a₀ a j| ≤ (r + 3) * t := by
  obtain ⟨d1, d2, d3⟩ := linkDelay_facts a₀ a
  obtain ⟨h3, h4⟩ := hl.joint_support hs
  have h5 := hl.window.support h4
  simp only [mem_Ioo] at h3 h5
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrt : 0 ≤ r * t := mul_nonneg hr ht
  have hmid (j : Fin (r + 1)) : |s j.castSucc.succ - a j| ≤ t := by
    have h7 := hl.support j (hs' j)
    rw [Metric.mem_closedBall, Real.dist_eq] at h7
    exact h7.trans hδ
  have h6 : |∑ j : Fin (r + 1), s j.castSucc.succ - ∑ j, a j| ≤ (r + 1) * t := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hmid j).trans_eq ?_)
    simp
  have h7 := sum_marks s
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
theorem mem_tsupport_linkWeight {c : Fin (r + 3) → Point → ℝ} {κ : Fin (r + 1) → ℝ → ℝ}
    {g : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {z : MarkedPoint (r + 2)}
    (hz : z ∈ tsupport (linkWeight p d c κ g f)) :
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
theorem contDiff_linkWeight {c : Fin (r + 3) → Point → ℝ} (hc : ∀ j, ContDiff ℝ ∞ (c j))
    {κ : Fin (r + 1) → ℝ → ℝ} (hκ : ∀ j, ContDiff ℝ ∞ (κ j)) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (linkWeight p d c κ g f) := by
  have h1 (j : Fin (r + 3)) : ContDiff ℝ ∞ fun z : MarkedPoint (r + 2) => z.1 j :=
    (contDiff_apply ℝ Point j).comp contDiff_fst
  have h2 (j : Fin (r + 3)) : ContDiff ℝ ∞ fun z : MarkedPoint (r + 2) => z.2 j :=
    (contDiff_apply ℝ ℝ j).comp contDiff_snd
  have h3 (j : Fin (r + 3)) : ContDiff ℝ ∞ fun z : MarkedPoint (r + 2) =>
      f ⟪z.1 j - p, d⟫ :=
    hf.comp (((h1 j).sub contDiff_const).inner ℝ contDiff_const)
  refine (((hg.comp ((h2 _).prodMk (ContDiff.sum fun j _ => h2 j))).mul
    (contDiff_prod fun j _ => (hκ j).comp (h2 _))).mul ((h3 _).sub (h3 _))).mul
      (contDiff_prod fun j _ => (hc j).comp (h1 j))

/-- The gaps have local models: for every gap the tetrahedron agrees with the placed domain of the
model in a ball about the mark that waves cannot leave during the gap. -/
def HasLinkModels (v : Fin 4 → Point) (x : Fin (r + 3) → Point) (b : Fin (r + 3) → ℝ)
    (W : Fin (r + 3) → WaveModel) (e : Fin (r + 3) → Point ≃ᵃⁱ[ℝ] Point) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ ∀ j, (tetrahedronInterior v : Set Point) ∩ Metric.ball (x j) (b j + μ) =
    (W j).placedDomain (e j) ∩ Metric.ball (x j) (b j + μ)

/-- **Local models along a closed ray.** The Dirichlet trace with the weight of the chain is the
trace of the chain of the local models up to rapid decay, for small apertures and concentrated
laws. -/
theorem exists_link_piece {a₀ : ℝ} {a : Fin (r + 1) → ℝ} (hpos : 0 < a₀) (hpos' : ∀ j, 0 < a j)
    (htotal : a₀ + ∑ j, a j = L) (hv : AffineIndependent ℝ v)
    (comparison : LocalComparison) (regular : ModelsRegular) {x : Fin (r + 3) → Point}
    {W : Fin (r + 3) → WaveModel} (hW : ∀ j, (W j).Valid)
    {e : Fin (r + 3) → Point ≃ᵃⁱ[ℝ] Point} (hm : HasLinkModels v x (linkDelay a₀ a) W e)
    (p d : Point) : ∃ R' : ℝ, 0 < R' ∧ ∃ t : ℝ, 0 < t ∧ ∀ c : Fin (r + 3) → Point → ℝ,
      (∀ j, IsAperture (c j) (x j) R') → ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ∀ δ ε η,
        δ ≤ t → ε ≤ t → η ≤ t → ∀ κ ρ g, DelayLaws a L δ ε η κ ρ g →
          ∀ B : DirichletEigenbasis (tetrahedronInterior v), RapidDecay fun k =>
            dirichletTrace B (linkWeight p d c κ g f) k -
              chainTrace (fun j => (W j).modes (e j))
                (fun z => ((linkWeight p d c κ g f z : ℝ) : ℂ)) k := by
  obtain ⟨μ, hμ, hagree⟩ := hm
  obtain ⟨d1, d2, d3⟩ := linkDelay_facts a₀ a
  have hdelay : ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ ≤ a₀ ∧ ∀ j, b₀ ≤ a j := by
    obtain ⟨b₀, hb₀, h1⟩ := exists_pos_le_all hpos'
    exact ⟨min b₀ a₀, lt_min hb₀ hpos, min_le_right _ _, fun j => (min_le_left _ _).trans (h1 j)⟩
  obtain ⟨b₀, ha₀, ha1, ha2⟩ := hdelay
  let t := min (b₀ / 2) (μ / 4) / (r + 3)
  have hr : (0 : ℝ) < r + 3 := by positivity
  have ht : 0 < t := div_pos (lt_min (by positivity) (by positivity)) hr
  have ht1 : (r + 3) * t = min (b₀ / 2) (μ / 4) := mul_div_cancel₀ _ hr.ne'
  refine ⟨μ / 4, by positivity, t, ht, fun c hc f hf δ ε η hδ hε hη κ ρ g hl B => ?_⟩
  have hdelays {z : MarkedPoint (r + 2)} (hz : z ∈ tsupport (linkWeight p d c κ g f)) :=
    linkDelay_near htotal hδ hε hη ht.le hl (mem_tsupport_linkWeight hz).1
      (mem_tsupport_linkWeight hz).2.1
  have hκc (j) : IsCompact (tsupport (κ j)) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hl.support j)
  let Q : ModelPiece v (r + 2) :=
    { weight := linkWeight p d c κ g f
      smooth := contDiff_linkWeight (fun j => (hc j).1) hl.smooth hl.joint_smooth hf
      compact := by
        have hK : IsCompact ((univ.pi fun j => tsupport (c j)) ×ˢ (univ.pi fun j =>
            Metric.closedBall (linkDelay a₀ a j) ((r + 3) * t))) :=
          (isCompact_univ_pi fun j => (hc j).2.1).prod
            (isCompact_univ_pi fun j => isCompact_closedBall _ _)
        refine hK.of_isClosed_subset (isClosed_tsupport _) fun z hz => ⟨fun j _ =>
          (mem_tsupport_linkWeight hz).2.2 j, fun j _ => ?_⟩
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact (hdelays hz).2 j
      positive := fun z hz j => by
        obtain ⟨h1, h2⟩ := hdelays hz
        have h3 := abs_le.mp (h2 j)
        rw [ht1] at h3
        have h4 := min_le_left (b₀ / 2) (μ / 4)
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
      model := W
      valid := hW
      place := e
      region := fun j => Metric.ball (x j) (linkDelay a₀ a j + μ)
      isOpen := fun j => Metric.isOpen_ball
      agree := hagree
      positions := fun j => Metric.closedBall (x j) (μ / 4)
      isCompact := fun j => isCompact_closedBall _ _
      reach := fun j => linkDelay a₀ a j + μ / 4
      support := fun z hz j => by
        have h1 := subset_tsupport (linkWeight p d c κ g f) hz
        have h2 := abs_le.mp ((hdelays h1).2 j)
        rw [ht1] at h2
        exact ⟨Metric.ball_subset_closedBall
          ((hc j).2.2.1 ((mem_tsupport_linkWeight h1).2.2 j)), by
            linarith [h2.2, min_le_right (b₀ / 2) (μ / 4)]⟩
      causal := fun j => by
        have h0 : 0 ≤ linkDelay a₀ a j := by
          refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
          · rw [d1]
            linarith
          · rw [Fin.succ_last, d3]
          · rw [d2]
            linarith [ha2 j]
        refine (cthickening_closedBall (by positivity) (by positivity) _).subset.trans
          (Metric.closedBall_subset_ball (by linarith)) }
  exact Q.rapidDecay hv comparison regular (by omega) B

end HearingTetrahedra.Wave.RowEvaluation
