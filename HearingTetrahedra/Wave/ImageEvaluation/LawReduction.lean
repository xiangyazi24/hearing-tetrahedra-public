import HearingTetrahedra.Wave.ImageEvaluation.MarkMove

/-!
# Reduction to one mark in every window

A law of the delays with a mark in every one of `r` windows is split by a smooth partition of
unity according to a mark that is not needed. Removal of that mark lowers the number of marks.
After finitely many steps only the first two marks and `r` marks remain, and the joint law of
the first delay and the total delay is the same.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Manifold
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m n : ℕ} {v : Fin 4 → Point} {L : ℝ}

/-- Two laws of delays, possibly with different numbers of marks, give the same joint law of the
first delay and the total delay. -/
def SameEnds (Φ : (Fin (m + 2) → ℝ) → ℝ) (Ψ : (Fin (n + 2) → ℝ) → ℝ) : Prop :=
  ∀ F : ℝ → ℝ → ℂ, Continuous (fun p : ℝ × ℝ => F p.1 p.2) →
    ∫ s, (Φ s : ℂ) * F (s 0) (∑ l, s l) = ∫ s, (Ψ s : ℂ) * F (s 0) (∑ l, s l)

/-- The support of a finite sum lies in the union of the supports. -/
theorem exists_mem_tsupport_of_sum {E ι : Type*} [TopologicalSpace E] (T : Finset ι)
    (w : ι → E → ℝ) {z : E} (hz : z ∈ tsupport fun z => ∑ i ∈ T, w i z) :
    ∃ i ∈ T, z ∈ tsupport (w i) := by
  have h1 : tsupport (fun z => ∑ i ∈ T, w i z) ⊆ ⋃ i ∈ T, tsupport (w i) := by
    refine closure_minimal (fun u hu => ?_) (isClosed_biUnion_finset fun i _ => isClosed_tsupport _)
    obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    exact mem_biUnion hi (subset_tsupport _ h)
  simpa using h1 hz

/-- A finite sum of smooth functions with compact support has compact support. -/
theorem hasCompactSupport_sum {E ι : Type*} [TopologicalSpace E] (T : Finset ι)
    (w : ι → E → ℝ) (h : ∀ i ∈ T, HasCompactSupport (w i)) :
    HasCompactSupport fun z => ∑ i ∈ T, w i z := by
  refine IsCompact.of_isClosed_subset (T.isCompact_biUnion fun i hi => (h i hi).isCompact)
    (isClosed_tsupport _) fun z hz => ?_
  obtain ⟨i, hi, h1⟩ := exists_mem_tsupport_of_sum T w hz
  exact mem_biUnion hi h1

/-- Weights for finitely many laws add up to a weight for the sum of the laws. -/
theorem RaySection.Realizes.sum {X : RaySection v L} {ε : ℝ} {ι : Type*} (T : Finset ι)
    {Φ : ι → (Fin (m + 2) → ℝ) → ℝ} {w : ι → MarkedPoint (m + 1) → ℝ}
    (h : ∀ i ∈ T, X.Realizes ε (Φ i) (w i)) :
    X.Realizes ε (fun s => ∑ i ∈ T, Φ i s) (fun z => ∑ i ∈ T, w i z) := by
  refine ⟨ContDiff.sum fun i hi => (h i hi).smooth,
    hasCompactSupport_sum T w fun i hi => (h i hi).compact, fun z hz => ?_, fun z hz => ?_,
    fun z y hy hvis hT => ?_, fun z y hy hvis hT => ?_⟩
  · obtain ⟨i, hi, h1⟩ := exists_mem_tsupport_of_sum T w hz
    exact (h i hi).gap z h1
  · obtain ⟨i, hi, h1⟩ := exists_mem_tsupport_of_sum T w hz
    exact (h i hi).window z h1
  · have h1 : ∀ᶠ u in 𝓝 z, ∀ i ∈ T, w i u = Φ i u.2 * X.base (firstTwo u) :=
      (Filter.eventually_all_finset T).mpr fun i hi => (h i hi).passing z y hy hvis hT
    filter_upwards [h1] with u hu
    rw [Finset.sum_congr rfl hu, Finset.sum_mul]
  · have h1 : ∀ᶠ u in 𝓝 z, ∀ i ∈ T, w i u = 0 :=
      (Filter.eventually_all_finset T).mpr fun i hi => (h i hi).other z y hy hvis hT
    filter_upwards [h1] with u hu
    exact Finset.sum_eq_zero hu

/-- A smooth law with clear compact support has a weight. -/
theorem RaySection.exists_realizes (X : RaySection v L) {r : ℕ} {V : Fin r → Set ℝ} {η ε : ℝ}
    (hsep : X.Separates V η) {D : Set (ℝ × ℝ)} (hD : Admissible L η ε D)
    {Φ : (Fin (m + 2) → ℝ) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (h : Clear V D (tsupport Φ)) : ∃ w, X.Realizes ε Φ w := by
  obtain ⟨c, hcut⟩ := X.exists_cutoff hsep hD hc.isCompact h
  exact ⟨_, hcut.realizes hD h hΦ subset_rfl⟩

/-- The time of a mark depends continuously on the delays. -/
theorem continuous_markTime (j : Fin (m + 1)) :
    Continuous fun s : Fin (m + 1) → ℝ => markTime s j :=
  continuous_finsetSum _ fun i _ => continuous_apply i

/-- Among more than `r` marks after the first two, one is not needed to meet `r` windows. -/
private theorem exists_free_mark {r : ℕ} (hr : r ≤ m) {V : Fin r → Set ℝ}
    {s : Fin (m + 3) → ℝ} (h : ∀ k, ∃ j, markTime s j ∈ V k) :
    ∃ i : Fin (m + 2), i ≠ 0 ∧ ∀ k, ∃ j, j ≠ i.succ ∧ markTime s j ∈ V k := by
  choose f hf using h
  have h1 : ∃ i : Fin (m + 2), i ≠ 0 ∧ ∀ k, f k ≠ i.succ := by
    by_contra! hc
    have h2 (l : Fin (m + 1)) : ∃ k, f k = l.succ.succ := hc _ (Fin.succ_ne_zero l)
    choose g hg using h2
    have h3 : Function.Injective g := fun a b hab => by
      have := (hg a).symm.trans ((congrArg f hab).trans (hg b))
      exact Fin.succ_injective _ (Fin.succ_injective _ this)
    have h4 := Fintype.card_le_of_injective g h3
    simp only [Fintype.card_fin] at h4
    omega
  obtain ⟨i, hi, hk⟩ := h1
  exact ⟨i, hi, fun k => ⟨f k, hk k, hf k⟩⟩

/-- Every law with a mark in each of `r` open windows can be replaced by a law with exactly `r`
marks after the first two, which also has a mark in every window. The traces agree up to rapid
decay, and the joint law of the first delay and the total delay does not change. -/
theorem RaySection.exists_minimal_law (X : RaySection v L) (forbidden : ForbiddenTrace)
    (hv : AffineIndependent ℝ v) (B : DirichletEigenbasis (tetrahedronInterior v)) {ε : ℝ}
    (hiso : IsolatedPeriod v L ε) {r : ℕ} {V : Fin r → Set ℝ} (hV : ∀ i, IsOpen (V i)) {η : ℝ}
    (hsep : X.Separates V η) {D : Set (ℝ × ℝ)} (hD : Admissible L η ε D) {m : ℕ} (hm : r ≤ m) :
    ∀ Φ : (Fin (m + 2) → ℝ) → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → Clear V D (tsupport Φ) →
      ∃ Ψ : (Fin (r + 2) → ℝ) → ℝ, ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
        Clear V D (tsupport Ψ) ∧ SameEnds Φ Ψ ∧ ∀ w w', X.Realizes ε Φ w → X.Realizes ε Ψ w' →
          RapidDecay fun k => dirichletTrace B w k - dirichletTrace B w' k := by
  classical
  induction m, hm using Nat.le_induction with
  | base =>
    intro Φ hΦ hc hclear
    exact ⟨Φ, hΦ, hc, hclear, fun F _ => rfl, fun w w' h h' =>
      h.rapidDecay_sub forbidden hv B hiso h'⟩
  | succ m hm ih =>
    intro Φ hΦ hc hclear
    let ι := {i : Fin (m + 2) // i ≠ 0}
    let G : ι → Set (Fin (m + 3) → ℝ) := fun i =>
      {s | ∀ k, ∃ j, j ≠ i.val.succ ∧ markTime s j ∈ V k}
    have hG (i : ι) : IsOpen (G i) := by
      have h1 : G i = ⋂ k, ⋃ j, ⋃ (_ : j ≠ i.val.succ), {s | markTime s j ∈ V k} := by
        ext s
        simp [G]
      rw [h1]
      exact isOpen_iInter_of_finite fun k => isOpen_iUnion fun j => isOpen_iUnion fun _ =>
        (hV k).preimage (continuous_markTime j)
    have hcov : tsupport Φ ⊆ ⋃ i, G i := fun s hs => by
      obtain ⟨i, hi, h1⟩ := exists_free_mark hm (hclear s hs).2.2
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, h1⟩
    obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin (m + 3) → ℝ)
      (isClosed_tsupport Φ) G hG hcov
    let P : ι → (Fin (m + 3) → ℝ) → ℝ := fun i s => Φ s * f i s
    have hP (i) : ContDiff ℝ ∞ (P i) := hΦ.mul (f i).contMDiff.contDiff
    have hPc (i) : HasCompactSupport (P i) := hc.mul_right
    have hPs (i) : tsupport (P i) ⊆ tsupport Φ := tsupport_mul_subset_left
    have hPg (i) : tsupport (P i) ⊆ G i := tsupport_mul_subset_right.trans (hf i)
    have hsum : (fun s => ∑ i, P i s) = Φ := by
      funext s
      rw [← Finset.mul_sum]
      by_cases h0 : s ∈ tsupport Φ
      · have h1 := f.sum_eq_one h0
        rw [finsum_eq_sum_of_fintype] at h1
        rw [h1, mul_one]
      · rw [image_eq_zero_of_notMem_tsupport h0, zero_mul]
    have hPclear (i) : Clear V D (tsupport (P i)) := hclear.mono (hPs i)
    have hjoin (i : ι) : Clear V D (joinDelay i.val '' tsupport (P i)) := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨h1, h2, _⟩ := hPclear i s hs
      refine ⟨joinDelay_pos _ h1, ?_, fun k => ?_⟩
      · rw [joinDelay_zero i.2, sum_joinDelay]
        exact h2
      · obtain ⟨j, hj, hjk⟩ := hPg i hs k
        obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hj
        exact ⟨l, by rw [markTime_joinDelay, hl]; exact hjk⟩
    have hM (i : ι) := contDiff_mergeLaw i.val (hP i) (hPc i)
    have hMc (i : ι) := hasCompactSupport_mergeLaw i.val (hPc i)
    have hMclear (i : ι) : Clear V D (tsupport (mergeLaw i.val (P i))) :=
      (hjoin i).mono (tsupport_mergeLaw i.val (hPc i))
    choose Ψ g1 g2 g3 g4 g5 using fun i : ι => ih _ (hM i) (hMc i) (hMclear i)
    refine ⟨fun s => ∑ i, Ψ i s, ContDiff.sum fun i _ => g1 i,
      hasCompactSupport_sum _ _ fun i _ => g2 i, fun s hs => ?_, fun F hF => ?_,
      fun w w' h h' => ?_⟩
    · obtain ⟨i, _, h1⟩ := exists_mem_tsupport_of_sum _ _ hs
      exact g3 i s h1
    · have hint {q : ℕ} {Θ : (Fin (q + 2) → ℝ) → ℝ} (h1 : ContDiff ℝ ∞ Θ)
          (h2 : HasCompactSupport Θ) :
          Integrable fun s => (Θ s : ℂ) * F (s 0) (∑ l, s l) := by
        apply Continuous.integrable_of_hasCompactSupport
        · exact (Complex.continuous_ofReal.comp h1.continuous).mul
            (hF.comp (f := fun s : Fin (q + 2) → ℝ => (s 0, ∑ l, s l)) (by fun_prop))
        · exact (h2.comp_left (g := Complex.ofReal) rfl).mul_right
      rw [← hsum]
      simp only [Complex.ofReal_sum, Finset.sum_mul]
      rw [integral_finsetSum _ fun i _ => hint (hP i) (hPc i),
        integral_finsetSum _ fun i _ => hint (g1 i) (g2 i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← g4 i F hF, integral_mergeLaw i.2 (hP i).continuous (hPc i) hF]
    · choose u hu using fun i : ι => X.exists_realizes hsep hD (hP i) (hPc i) (hPclear i)
      choose u' hu' using fun i : ι => X.exists_realizes hsep hD (hM i) (hMc i) (hMclear i)
      choose u'' hu'' using fun i : ι => X.exists_realizes hsep hD (g1 i) (g2 i) (g3 i)
      have e1 := RaySection.Realizes.sum Finset.univ fun i _ => hu i
      rw [hsum] at e1
      have e2 := RaySection.Realizes.sum Finset.univ fun i _ => hu'' i
      have d1 := h.rapidDecay_sub forbidden hv B hiso e1
      have d2 := e2.rapidDecay_sub forbidden hv B hiso h'
      have d3 := RapidDecay.sum Finset.univ fun i _ =>
        (X.rapidDecay_removeMark forbidden hv B hiso hsep hD i.2 (hP i) (hPc i)
          (fun s hs => (hPclear i s hs).1) (hjoin i) (hu i) (hu' i)).add
          (g5 i _ _ (hu' i) (hu'' i))
      refine rapidDecay_of_eq ((d1.add d3).add d2) fun k => ?_
      rw [dirichletTrace_sum B Finset.univ (fun i _ => (hu i).smooth) fun i _ => (hu i).compact,
        dirichletTrace_sum B Finset.univ (fun i _ => (hu'' i).smooth) fun i _ => (hu'' i).compact]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring

end HearingTetrahedra.Wave.ImageEvaluation
