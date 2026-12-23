import HearingTetrahedra.Wave.ImageEvaluation.OrbitNormalForm

/-!
# The normal form at one section, summed over the marks

The realizations of a section for the relabelled laws of a fine sampling add up to one
realization of the summed law. Its trace agrees up to rapid decay with the trace of a law with
prescribed later delays. The first moment of the joint law of the first delay and the total
delay is the total delay times the window density.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m q : ℕ} {v : Fin 4 → Point} {L ε : ℝ}

/-- Realizations of finitely many laws add up to a realization of the sum. -/
theorem realizes_sum {X : RaySection v L} {ι : Type*} [Fintype ι]
    {Φ : ι → (Fin (m + 2) → ℝ) → ℝ} {w : ι → MarkedPoint (m + 1) → ℝ}
    (h : ∀ i, X.Realizes ε (Φ i) (w i)) :
    X.Realizes ε (fun s => ∑ i, Φ i s) fun z => ∑ i, w i z := by
  refine ⟨ContDiff.sum fun i _ => (h i).smooth, hasCompactSupport_sum _ _ fun i _ => (h i).compact,
    fun z hz => ?_, fun z hz => ?_, fun z y hy hvis hT => ?_, fun z y hy hvis hT => ?_⟩
  · obtain ⟨i, _, hi⟩ := exists_mem_tsupport_of_sum _ _ hz
    exact (h i).gap z hi
  · obtain ⟨i, _, hi⟩ := exists_mem_tsupport_of_sum _ _ hz
    exact (h i).window z hi
  · filter_upwards [Filter.eventually_all.mpr fun i => (h i).passing z y hy hvis hT] with u hu
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hu i
  · filter_upwards [Filter.eventually_all.mpr fun i => (h i).other z y hy hvis hT] with u hu
    exact Finset.sum_eq_zero fun i _ => hu i

/-- A weight in the positions alone that agrees with the base weight near the tuples of the passing
rays and vanishes near the tuples of the others gives a realization of the law. -/
theorem realizes_of_weight (X : RaySection v L) {r : ℕ} {V : Fin r → Set ℝ}
    {η : ℝ} {D : Set (ℝ × ℝ)} (hD : Admissible L η ε D) {Φ : (Fin (m + 2) → ℝ) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (hclear : Clear V D (tsupport Φ))
    {C : (Fin (m + 2) → Point) → ℝ} (hC : ContDiff ℝ ∞ C) (hCc : HasCompactSupport C)
    (h1 : ∀ (z : MarkedPoint (m + 1)) (y : Path), y ∈ X.passing → Visits y z →
      z.2 ∈ tsupport Φ → ∑ j, z.2 j = L → C =ᶠ[𝓝 z.1] fun x => X.base (x 0, x 1))
    (h0 : ∀ (z : MarkedPoint (m + 1)) (y : Path), y ∈ X.other → Visits y z →
      z.2 ∈ tsupport Φ → ∑ j, z.2 j = L → C =ᶠ[𝓝 z.1] 0) :
    X.Realizes ε Φ fun z => Φ z.2 * C z.1 := by
  have hsub : tsupport (fun z : MarkedPoint (m + 1) => Φ z.2 * C z.1) ⊆
      tsupport C ×ˢ tsupport Φ := by
    refine closure_minimal (fun z hz => ?_)
      ((isClosed_tsupport _).prod (isClosed_tsupport _))
    exact ⟨subset_tsupport _ (right_ne_zero_of_mul hz), subset_tsupport _ (left_ne_zero_of_mul hz)⟩
  refine ⟨(hΦ.comp contDiff_snd).mul (hC.comp contDiff_fst),
    (hCc.isCompact.prod hc.isCompact).of_isClosed_subset (isClosed_tsupport _) hsub,
    fun z hz => (hclear _ (hsub hz).2).1, fun z hz => (hD _ (hclear _ (hsub hz).2).2.1).2,
    fun z y hy hvis hT => ?_, fun z y hy hvis hT => ?_⟩
  · by_cases hz : z.2 ∈ tsupport Φ
    · filter_upwards [continuous_fst.continuousAt.eventually (h1 z y hy hvis hz hT)] with u hu
      rw [hu]
      rfl
    · filter_upwards [continuous_snd.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hz)] with u hu
      simp only [hu, Pi.zero_apply, zero_mul]
  · by_cases hz : z.2 ∈ tsupport Φ
    · filter_upwards [continuous_fst.continuousAt.eventually (h0 z y hy hvis hz hT)] with u hu
      simp only [hu, Pi.zero_apply, mul_zero]
    · filter_upwards [continuous_snd.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hz)] with u hu
      simp only [hu, Pi.zero_apply, zero_mul]

/-- The law of a fine sampling has nonempty support. -/
theorem sampling_nonempty {θ : (Fin (m + 1) → ℝ) → ℝ} {ρ : ℝ → ℝ} {η : ℝ}
    (hθ : Sampling θ ρ η) (hρ : WindowCutoff ρ L ε) : (tsupport θ).Nonempty := by
  by_contra hn
  have h0 : θ = 0 := tsupport_eq_empty_iff.mp (not_nonempty_iff_eq_empty.mp hn)
  have hρc : Continuous ρ := (hρ.smooth 0).continuous
  have h1 : 0 < ∫ t, ρ t * ρ t :=
    (hρc.mul hρc).integral_pos_of_hasCompactSupport_nonneg_nonzero (hρ.compact.mul_left)
      (fun t => mul_self_nonneg _) (x := L) (by rw [hρ.near_one.eq_of_nhds]; simp)
  have h2 := hθ.law (fun t => (ρ t : ℂ)) (Complex.continuous_ofReal.comp hρc)
  simp only [h0, Pi.zero_apply, Complex.ofReal_zero, zero_mul, integral_zero,
    ← Complex.ofReal_mul] at h2
  rw [integral_complex_ofReal] at h2
  exact h1.ne (by exact_mod_cast h2)

/-- **The normal form at one section.** The traces of the realizations for all marks add up to the
trace of a law with the prescribed laws `κ` of the later delays, up to rapid decay. -/
theorem section_normal_form (X : RaySection v L) (forbidden : ForbiddenTrace)
    (hv : AffineIndependent ℝ v) (B : DirichletEigenbasis (tetrahedronInterior v))
    (hiso : IsolatedPeriod v L ε) (W : WindowData q) (hsep : X.Separates W.U W.η)
    (hD : Admissible L W.η ε W.D) {κ : Fin q → ℝ → ℝ} (hκ : ∀ l, ContDiff ℝ ∞ (κ l))
    (hκc : ∀ l, HasCompactSupport (κ l)) (hκ1 : ∀ l, ∫ t, κ l t = 1)
    (hκJ : ∀ l, tsupport (κ l) ⊆ W.J l) {ρ : ℝ → ℝ} (hρ : WindowCutoff ρ L ε) {η : ℝ}
    (hfine : W.Fine η (tsupport ρ)) {θ : (Fin (m + 2) → ℝ) → ℝ} (hθ : Sampling θ ρ η)
    {w : Fin (m + 2) → MarkedPoint (m + 1) → ℝ}
    (hw : ∀ j, X.Realizes ε (rotatedLaw θ j) (w j)) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ W.D ∧
      HasCompactSupport (productLaw g κ) ∧ tsupport (productLaw g κ) ⊆ W.stage 0 ∧
      (∀ T, ∫ a, a * g (a, T) = T * ρ T) ∧
      ∀ w', X.Realizes ε (productLaw g κ) w' →
        RapidDecay fun k => ∑ j, dirichletTrace B (w j) k - dirichletTrace B w' k := by
  obtain ⟨s₀, hs₀⟩ := sampling_nonempty hθ hρ
  have hcl (j : Fin (m + 2)) := hfine.clear hθ j
  have hcyc : Clear W.V W.D (tsupport (cycleLaw θ)) := fun s hs => by
    obtain ⟨j, _, h1⟩ := exists_mem_tsupport_of_sum _ _ hs
    exact hcl j s h1
  have hC : ContDiff ℝ ∞ (cycleLaw θ) := ContDiff.sum fun j _ => contDiff_rotatedLaw hθ.smooth j
  have hCc : HasCompactSupport (cycleLaw θ) :=
    hasCompactSupport_sum _ _ fun j _ => hasCompactSupport_rotatedLaw hθ.compact j
  have hr : q ≤ m := by
    refine W.le_of_clear (hcl 0) ⟨s₀, ?_⟩
    have h1 : rotatedLaw θ 0 = θ := by
      funext s
      simp [rotatedLaw]
    rw [h1]
    exact hs₀
  obtain ⟨g, g1, g2, g3, g4, g5, g6, g7⟩ := X.normal_form forbidden hv B hiso W hsep hD hκ hκc hκ1
    hκJ hr hC hCc hcyc (realizes_sum hw)
  refine ⟨g, g1, g2, g3, g4, g5, first_moment_of_law hθ (hρ.smooth 0).continuous g1 g2
    fun F hF => ?_, fun w' hw' => rapidDecay_of_eq (g7 w' hw') fun k => ?_⟩
  · rw [← g6 F hF, integral_cycleLaw hθ.smooth hθ.compact hF]
  · rw [dirichletTrace_sum B Finset.univ (fun j _ => (hw j).smooth) fun j _ => (hw j).compact]

end HearingTetrahedra.Wave.RowEvaluation
