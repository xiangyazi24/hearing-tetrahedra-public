import HearingTetrahedra.Wave.ImageEvaluation.FreeChainDecay
import HearingTetrahedra.Wave.ImageEvaluation.IsolatedMatching
import HearingTetrahedra.Wave.RowEvaluation.FluxFubini
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A chain of free waves near an isolated closed line

The motions of a chain are assumed to have one closed line, up to parallel transport along itself.
If the weight is, near the tuples on this line, the difference of a step function of two marks
times a law of the delays, the trace of the chain is a constant multiple of the pure oscillation whose
length is the length of the line, up to rapid decay.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m : ℕ}

/-- The coordinate of the mark `i` along the closed line, from the base point `q`. -/
def lineCoord (ν : Fin (m + 1) → Point) (i : Fin (m + 1)) (q : Point) (x : Fin (m + 1) → Point) :
    ℝ := ⟪x i - q, ν i⟫

/-- The difference of a step function at the marks `i₁` and `i₀`. -/
def lineStep (ν : Fin (m + 1) → Point) (f : ℝ → ℝ) (i₀ i₁ : Fin (m + 1)) (q₀ q₁ : Point)
    (x : Fin (m + 1) → Point) : ℝ := f (lineCoord ν i₁ q₁ x) - f (lineCoord ν i₀ q₀ x)

private theorem contDiff_lineCoord (ν : Fin (m + 1) → Point) (i : Fin (m + 1)) (q : Point) :
    ContDiff ℝ ∞ (lineCoord ν i q) :=
  ((contDiff_apply ℝ Point i).sub contDiff_const).inner ℝ contDiff_const

/-- The integral of a step along the line. -/
private theorem integral_step {f : ℝ → ℝ} (hf : Continuous f) {r₁ A : ℝ} (h0 : ∀ z ≤ -r₁, f z = 0)
    (h1 : ∀ z, r₁ ≤ z → f z = 1) {l : ℝ → ℝ} (hl : ∀ z, |z| ≤ r₁ + 3 * A → l z = 1) {α₀ α₁ : ℝ}
    (hα₀ : |α₀| ≤ A) (hα₁ : |α₁| ≤ A) :
    ∫ t, l t * (f (t + α₁) - f (t + α₀)) = α₁ - α₀ := by
  have h2 := integral_step_sub (ρ := 2 * A) hf h0 h1 (l := fun z => (l (z - α₀) : ℂ))
    (fun z hz => by
      rw [hl _ ((abs_sub _ _).trans (by linarith)), Complex.ofReal_one])
    (c := α₁ - α₀) ((abs_sub _ _).trans (by linarith))
  have h3 (z : ℝ) : (l (z - α₀) : ℂ) * ((f z - f (z + (α₁ - α₀)) : ℝ) : ℂ) =
      ((l (z - α₀) * (f z - f (z + (α₁ - α₀))) : ℝ) : ℂ) := by push_cast; rfl
  simp only [h3] at h2
  rw [integral_complex_ofReal, Complex.ofReal_inj] at h2
  rw [← integral_sub_right_eq_self (fun t => l t * (f (t + α₁) - f (t + α₀))) α₀]
  have h4 : α₁ - α₀ = -∫ z, l (z - α₀) * (f z - f (z + (α₁ - α₀))) := by rw [h2, neg_neg]
  rw [h4, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  rw [sub_add_cancel, show z - α₀ + α₁ = z + (α₁ - α₀) by ring]
  ring

variable {M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point} {ν : Fin (m + 1) → Point}

/-- A tuple that unfolds along any direction unfolds along the closed line, in one of its two
orientations. -/
private theorem direction_eq (hν : ∀ j, ‖ν j‖ = 1)
    (hiso : ∀ x : Fin (m + 1) → Point, (∀ j, (M j).linearIsometryEquiv (x (j + 1)) = x j) →
      ∃ c : ℝ, x = c • ν) {ν' : Fin (m + 1) → Point} {z : MarkedPoint m}
    (h : UnfoldsAlong M ν' z) : ν' = ν ∨ ν' = -ν := by
  obtain ⟨c, rfl⟩ := hiso ν' fun j => (h j).2.2
  have h1 := (h 0).1
  rw [Pi.smul_apply, norm_smul, hν, mul_one, Real.norm_eq_abs] at h1
  rcases (abs_eq zero_le_one).mp h1 with h2 | h2
  · exact Or.inl (by rw [h2, one_smul])
  · exact Or.inr (by rw [h2, neg_one_smul])

/-- The transverse coordinate of the tuples on the line is bounded by the delays. -/
private theorem norm_transverse_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {E F : (W × ℝ) ≃L[ℝ] (Fin (m + 1) → Point)}
    (hEF : ∀ y t w u, ∑ j, ⟪F (w, u) j, (M j).linearIsometryEquiv (E (y, t) (j + 1)) - E (y, t) j⟫ =
      ⟪w, y⟫) {S : ℝ} {z : MarkedPoint m} (h : UnfoldsAlong M ν z) (hS : ∀ j, |z.2 j| ≤ S) :
    ‖(E.symm z.1).1‖ ≤ ∑ j : Fin (m + 1), ‖F.toContinuousLinearMap‖ * (S + ‖M j 0‖) := by
  let y := (E.symm z.1).1
  let t := (E.symm z.1).2
  have hz : E (y, t) = z.1 := E.apply_symm_apply z.1
  have h1 := hEF y t y 0
  rw [hz] at h1
  have h2 (j : Fin (m + 1)) : (M j).linearIsometryEquiv (z.1 (j + 1)) - z.1 j =
      z.2 j • ν j - M j 0 := by
    rw [← (h j).2.1, gapVector, motion_apply (M j)]
    abel
  have h3 (j : Fin (m + 1)) : ‖z.2 j • ν j - M j 0‖ ≤ S + ‖M j 0‖ := by
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul, (h j).1, mul_one, Real.norm_eq_abs]
    exact hS j
  have h4 (j : Fin (m + 1)) : ‖F (y, 0) j‖ ≤ ‖F.toContinuousLinearMap‖ * ‖y‖ := by
    refine (norm_le_pi_norm (F (y, 0)) j).trans
      ((F.toContinuousLinearMap.le_opNorm (y, 0)).trans_eq ?_)
    simp [Prod.norm_def]
  have h5 : ‖y‖ * ‖y‖ ≤
      ‖y‖ * ∑ j : Fin (m + 1), ‖F.toContinuousLinearMap‖ * (S + ‖M j 0‖) := by
    rw [← real_inner_self_eq_norm_mul_norm, ← h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [h2]
    refine (real_inner_le_norm _ _).trans ((mul_le_mul (h4 j) (h3 j) (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  rcases (norm_nonneg y).eq_or_lt with h6 | h6
  · change ‖y‖ ≤ _
    rw [← h6]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) ?_
    exact add_nonneg ((abs_nonneg _).trans (hS j)) (norm_nonneg _)
  · exact le_of_mul_le_mul_left h5 h6

/-- **The trace of a chain of free waves near an isolated closed line.** -/
theorem exists_isolated_chain (hν : ∀ j, ‖ν j‖ = 1)
    (hM : ∀ j, (M j).linearIsometryEquiv (ν (j + 1)) = ν j)
    (hiso : ∀ x : Fin (m + 1) → Point, (∀ j, (M j).linearIsometryEquiv (x (j + 1)) = x j) →
      ∃ c : ℝ, x = c • ν) (hL : 0 < lineLength M ν) {h : (Fin (m + 1) → ℝ) → ℂ}
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r₁ : ℝ}
    (h0 : ∀ z ≤ -r₁, f z = 0) (h1 : ∀ z, r₁ ≤ z → f z = 1) (i₀ i₁ : Fin (m + 1)) (q₀ q₁ : Point)
    {w : MarkedPoint m → ℂ} (hw : JointTest w) (hpos : ∀ z ∈ tsupport w, 0 < ∑ j, z.2 j)
    (hmodel : ∀ z, UnfoldsAlong M ν z →
      w =ᶠ[𝓝 z] fun z => (lineStep ν f i₀ i₁ q₀ q₁ z.1 : ℂ) * h z.2) :
    ∃ C : ℂ, RapidDecay fun k => freeChain M w k - C * wave k (lineLength M ν) := by
  obtain ⟨n, E, F, hE, hF, hEF⟩ :=
    exists_chain_coordinates (fun j => (M j).linearIsometryEquiv) hν hM hiso
  let W := EuclideanSpace ℝ (Fin n)
  obtain ⟨N, hN, hN1⟩ := exists_smooth_norm (V := Point)
  -- the cutoffs of the covectors
  have hFc (j : Fin (m + 1)) : Continuous fun p : W × ℝ => ‖F p j‖ :=
    ((continuous_apply j).comp F.continuous).norm
  have hev : ∀ᶠ p in 𝓝 ((0 : W), (1 : ℝ)), (∀ j, 1 / 2 < ‖F p j‖) ∧ 1 / 2 < p.2 := by
    refine (eventually_all.mpr fun j => ?_).and
      (continuous_snd.continuousAt.eventually (lt_mem_nhds (by norm_num)))
    refine (hFc j).continuousAt.eventually (lt_mem_nhds ?_)
    change 1 / 2 < ‖F ((0 : W), (1 : ℝ)) j‖
    rw [hF, one_smul, hν]
    norm_num
  obtain ⟨δ, hδ, hδ1⟩ := Metric.eventually_nhds_iff.mp hev
  let β : ContDiffBump (0 : W) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let β₁ : ContDiffBump (1 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hball (w : W) (u : ℝ) (h2 : ‖w‖ ≤ δ / 2) (h3 : |u - 1| ≤ δ / 2) :
      (∀ j, 1 / 2 < ‖F (w, u) j‖) ∧ 1 / 2 < u := by
    refine hδ1 (y := (w, u)) ?_
    rw [Prod.dist_eq, dist_zero_right, Real.dist_eq]
    exact max_lt (by linarith) (by linarith)
  have hβs (w : W) (h2 : w ∈ tsupport β) : ‖w‖ ≤ δ / 2 := by
    rw [β.tsupport_eq, mem_closedBall_zero_iff] at h2
    exact h2
  have hβ₁s (u : ℝ) (h2 : u ∈ tsupport β₁) : |u - 1| ≤ δ / 2 := by
    rw [β₁.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at h2
    exact h2
  have hβd : ContDiff ℝ ∞ β := β.contDiff
  have hβ₁d : ContDiff ℝ ∞ β₁ := β₁.contDiff
  have hβ0 : β =ᶠ[𝓝 0] 1 := β.eventuallyEq_one
  have hβ₁0 : β₁ =ᶠ[𝓝 1] 1 := β₁.eventuallyEq_one
  -- the size of the transverse positions
  obtain ⟨hG, hGc⟩ := covectorAmplitude_facts hβd β.hasCompactSupport hβ₁d β₁.hasCompactSupport
    hh hhc
  obtain ⟨r, hr⟩ := hGc.isCompact.exists_bound_of_continuousOn
    ((contDiff_linePhase (M := M) (F := F) hN).continuous_fderiv (by simp)).continuousOn
  obtain ⟨S, hS⟩ := hhc.isCompact.isBounded.exists_norm_le
  let R₀ : ℝ := ∑ j : Fin (m + 1), ‖F.toContinuousLinearMap‖ * (S + ‖M j 0‖)
  let R : ℝ := max (max r 0) R₀ + 1
  have hR0 : 0 < R := by
    have := (le_max_right r 0).trans (le_max_left _ R₀)
    simp only [R]
    linarith
  let a : ContDiffBump (0 : W) := ⟨R, R + 1, hR0, by linarith⟩
  have ha (y : W) (hy : ‖y‖ < R) : a =ᶠ[𝓝 y] 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with x hx
    exact a.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  -- the positions along the line
  let α (i : Fin (m + 1)) (q : Point) (y : W) : ℝ := ⟪E (y, 0) i - q, ν i⟫
  have hα (i : Fin (m + 1)) (q : Point) (y : W) (t : ℝ) :
      lineCoord ν i q (E (y, t)) = t + α i q y := by
    have h2 : E (y, t) = E (y, 0) + t • ν := by
      rw [← hE, ← map_add]
      simp
    simp only [lineCoord, α, h2, Pi.add_apply, Pi.smul_apply]
    rw [add_sub_right_comm, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
    ring
  have hαc (i : Fin (m + 1)) (q : Point) : Continuous (α i q) :=
    (((continuous_apply i).comp (E.continuous.comp (by fun_prop))).sub
      continuous_const).inner continuous_const
  obtain ⟨A₀, hA₀⟩ := (isCompact_closedBall (0 : W) (R + 1)).exists_bound_of_continuousOn
    (hαc i₀ q₀).continuousOn
  obtain ⟨A₁, hA₁⟩ := (isCompact_closedBall (0 : W) (R + 1)).exists_bound_of_continuousOn
    (hαc i₁ q₁).continuousOn
  let A : ℝ := max (max A₀ A₁) 0
  have has (y : W) (hy : a y ≠ 0) : |α i₀ q₀ y| ≤ A ∧ |α i₁ q₁ y| ≤ A := by
    have h2 : y ∈ Metric.closedBall (0 : W) (R + 1) := by
      rw [← a.tsupport_eq]
      exact subset_tsupport _ hy
    exact ⟨(hA₀ y h2).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hA₁ y h2).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hA : 0 ≤ A := le_max_right _ _
  let l : ContDiffBump (0 : ℝ) := ⟨|r₁| + 3 * A + 1, |r₁| + 3 * A + 2, by positivity, by linarith⟩
  have hl1 (z : ℝ) (hz : |z| ≤ r₁ + 3 * A) : l z = 1 := by
    refine l.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have := le_abs_self r₁
    change |z| ≤ |r₁| + 3 * A + 1
    linarith
  let step := lineStep ν f i₀ i₁ q₀ q₁
  have hstepc : ContDiff ℝ ∞ step :=
    (hf.comp (contDiff_lineCoord ν i₁ q₁)).sub (hf.comp (contDiff_lineCoord ν i₀ q₀))
  have hstepE (y : W) (t : ℝ) : step (E (y, t)) = f (t + α i₁ q₁ y) - f (t + α i₀ q₀ y) := by
    simp only [step, lineStep, hα]
  have hlstep (y : W) (hy : a y ≠ 0) (t : ℝ) : l t * step (E (y, t)) = step (E (y, t)) := by
    by_cases ht : |t| ≤ r₁ + 3 * A
    · rw [hl1 t ht, one_mul]
    · obtain ⟨h2, h3⟩ := has y hy
      obtain ⟨h4, h5⟩ := abs_le.mp h2
      obtain ⟨h6, h7⟩ := abs_le.mp h3
      rw [hstepE]
      rcases lt_abs.mp (not_le.mp ht) with h8 | h8
      · rw [h1 _ (by linarith), h1 _ (by linarith), sub_self, mul_zero]
      · rw [h0 _ (by linarith), h0 _ (by linarith), sub_self, mul_zero]
  -- the linear function of the transverse position
  let g : W →ₗ[ℝ] ℝ :=
    { toFun := fun y => ⟪E (y, 0) i₁, ν i₁⟫ - ⟪E (y, 0) i₀, ν i₀⟫
      map_add' := fun x y => by
        have h2 : ((x + y, 0) : W × ℝ) = (x, 0) + (y, 0) := by simp
        rw [h2, map_add, Pi.add_apply, Pi.add_apply, inner_add_left, inner_add_left]
        ring
      map_smul' := fun c x => by
        have h2 : ((c • x, 0) : W × ℝ) = c • (x, 0) := by simp
        rw [h2, map_smul, Pi.smul_apply, Pi.smul_apply, real_inner_smul_left, real_inner_smul_left,
          RingHom.id_apply, smul_eq_mul]
        ring }
  let e : W := (InnerProductSpace.toDual ℝ W).symm (LinearMap.toContinuousLinearMap g)
  have he (y : W) : ⟪y, e⟫ = g y := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hint (y : W) (hy : a y ≠ 0) : ∫ t, l t * step (E (y, t)) =
      (⟪q₀, ν i₀⟫ - ⟪q₁, ν i₁⟫) + ⟪y, e⟫ := by
    simp only [hstepE]
    rw [integral_step hf.continuous h0 h1 hl1 (has y hy).1 (has y hy).2, he]
    simp only [α, inner_sub_left]
    change _ = _ + (⟪E (y, 0) i₁, ν i₁⟫ - ⟪E (y, 0) i₀, ν i₀⟫)
    ring
  obtain ⟨C, hC⟩ := exists_model_asymptotics (M := M) (E := E) (F := F) (β := β) (β₁ := β₁)
    (a := a) (l := l) (step := step) hN hN1 hF hν hEF
    (fun w u hw hu => (hball w u (hβs w (subset_tsupport _ hw)) (hβ₁s u (subset_tsupport _ hu))).1)
    hβd β.hasCompactSupport hβ0 hβ₁d β₁.hasCompactSupport hβ₁0
    (fun u hu => (hball 0 u (by rw [norm_zero]; positivity) (hβ₁s u (subset_tsupport _ hu))).2)
    hh hhc a.contDiff a.hasCompactSupport (le_max_right r 0)
    ((le_max_left _ R₀).trans_lt (lt_add_one _)) (fun z hz => (hr z hz).trans (le_max_left _ _))
    (fun y hy => (ha y hy).self_of_nhds) l.contDiff l.hasCompactSupport hstepc hint
  obtain ⟨b, hb, hbc, hb0, hb1, _⟩ := exists_covector_cutoff m
  let model := modelAmplitude E F β β₁ h a l step
  obtain ⟨hm, hmc⟩ := modelAmplitude_facts (E := E) (F := F) hβd β.hasCompactSupport hβ₁d
    β₁.hasCompactSupport hh hhc a.contDiff a.hasCompactSupport l.contDiff l.hasCompactSupport hstepc
  have hms (p) (hp : p ∈ tsupport model) : (∀ j, 1 / 2 < ‖p.1 j‖) ∧ 1 / 2 < (F.symm p.1).2 := by
    have h2 : tsupport model ⊆
        {p | (F.symm p.1).1 ∈ tsupport β ∧ (F.symm p.1).2 ∈ tsupport β₁} := by
      refine closure_minimal (fun q hq => ?_) (((isClosed_tsupport _).preimage
        (continuous_fst.comp (F.symm.continuous.comp continuous_fst))).inter
          ((isClosed_tsupport _).preimage
            (continuous_snd.comp (F.symm.continuous.comp continuous_fst))))
      have h3 := mul_ne_zero_iff.mp (Complex.ofReal_ne_zero.mp
        (left_ne_zero_of_mul (left_ne_zero_of_mul hq)))
      exact ⟨subset_tsupport _ h3.1, subset_tsupport _ h3.2⟩
    have h4 := hball _ _ (hβs _ (h2 hp).1) (hβ₁s _ (h2 hp).2)
    rw [Prod.mk.eta, F.apply_symm_apply] at h4
    exact h4
  have hbC : ContDiff ℝ ∞ fun ξ : Fin (m + 1) → Point => (b ξ : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hb
  have hbCc : HasCompactSupport fun ξ : Fin (m + 1) → Point => (b ξ : ℂ) :=
    hbc.comp_left Complex.ofReal_zero
  have hbs : tsupport (fun ξ : Fin (m + 1) → Point => (b ξ : ℂ)) ⊆ tsupport b :=
    tsupport_comp_subset Complex.ofReal_zero b
  obtain ⟨hbw, hbwc, hbws⟩ := cutoff_weight_facts hw hbC hbCc
  let D : (Fin (m + 1) → Point) × MarkedPoint m → ℂ := fun p => (b p.1 : ℂ) * w p.2 - model p
  have hDs (p) (hp : p ∈ tsupport D) : p ∈ tsupport b ×ˢ tsupport w ∨ p ∈ tsupport model :=
    (tsupport_sub _ _ hp).imp (fun h => ⟨hbs (hbws h).1, (hbws h).2⟩) id
  have hdecay : RapidDecay fun k => ∫ p, wave k (chainPhase M p) * D p := by
    refine rapidDecay_chain_integral M (hbw.sub hm) (hbwc.sub hmc) (fun p hp j hj => ?_)
      fun p hp hunf => ?_
    · rcases hDs p hp with h2 | h2
      · exact hb0 _ h2.1 j hj
      · have h3 := (hms p h2).1 j
        rw [hj, norm_zero] at h3
        norm_num at h3
    obtain ⟨ξ, z⟩ := p
    simp only at hunf
    rcases direction_eq hν hiso hunf with h2 | h2
    · subst h2
      refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hp
      have hF1 : F.symm ξ = (0, 1) := by
        rw [F.symm_apply_eq, hF, one_smul]
      have hsymm : Tendsto (fun p : (Fin (m + 1) → Point) × MarkedPoint m => F.symm p.1)
          (𝓝 (ξ, z)) (𝓝 ((0 : W), (1 : ℝ))) := by
        have h3 : Continuous fun p : (Fin (m + 1) → Point) × MarkedPoint m => F.symm p.1 := by
          fun_prop
        have h4 := h3.tendsto (ξ, z)
        rwa [hF1] at h4
      have e1 : ∀ᶠ p : (Fin (m + 1) → Point) × MarkedPoint m in 𝓝 (ξ, z), β (F.symm p.1).1 = 1 :=
        ((continuous_fst.tendsto _).comp hsymm).eventually hβ0
      have e2 : ∀ᶠ p : (Fin (m + 1) → Point) × MarkedPoint m in 𝓝 (ξ, z), β₁ (F.symm p.1).2 = 1 :=
        ((continuous_snd.tendsto _).comp hsymm).eventually hβ₁0
      have e3 : ∀ᶠ p : (Fin (m + 1) → Point) × MarkedPoint m in 𝓝 (ξ, z), b p.1 = 1 := by
        have h3 : ∀ᶠ p : (Fin (m + 1) → Point) × MarkedPoint m in 𝓝 (ξ, z),
            ∀ j, |1 - ‖p.1 j‖| < 1 / 2 := by
          refine eventually_all.mpr fun j => ?_
          have h4 : Continuous fun p : (Fin (m + 1) → Point) × MarkedPoint m =>
              |1 - ‖p.1 j‖| := by fun_prop
          refine h4.continuousAt.eventually (gt_mem_nhds ?_)
          change |1 - ‖ξ j‖| < 1 / 2
          rw [hν]
          norm_num
        filter_upwards [h3] with p hp1
        by_contra h4
        obtain ⟨j, hj⟩ := hb1 _ h4
        exact absurd (hp1 j) (not_lt.mpr hj)
      have e4 := (continuous_snd.tendsto (ξ, z)).eventually (hmodel z hunf)
      by_cases hz : z.2 ∈ tsupport h
      · have h3 : ‖(E.symm z.1).1‖ < R :=
          ((norm_transverse_le hEF hunf fun j => (norm_le_pi_norm z.2 j).trans (hS _ hz)).trans
            (le_max_right _ _)).trans_lt (lt_add_one _)
        have h4 : Continuous fun p : (Fin (m + 1) → Point) × MarkedPoint m =>
            (E.symm p.2.1).1 := by fun_prop
        have e5 := (h4.tendsto (ξ, z)).eventually (ha _ h3)
        filter_upwards [e1, e2, e3, e4, e5] with p h5 h6 h7 h8 h9
        have h10 := hlstep (E.symm p.2.1).1 (by rw [h9]; exact one_ne_zero) (E.symm p.2.1).2
        rw [Prod.mk.eta, E.apply_symm_apply] at h10
        simp only [D, model, modelAmplitude, covectorAmplitude, h5, h6, h7, h8, h9, h10, step,
          Pi.one_apply, Pi.zero_apply, one_mul, Complex.ofReal_one]
        ring
      · have e5 := ((continuous_snd.comp continuous_snd).tendsto (ξ, z)).eventually
          (notMem_tsupport_iff_eventuallyEq.mp hz)
        filter_upwards [e4, e5] with p h5 h6
        simp only [Function.comp_apply, Pi.zero_apply] at h6
        simp only [D, model, modelAmplitude, covectorAmplitude, h5, h6, mul_zero, zero_mul,
          sub_zero,
          Pi.zero_apply]
    · rcases hDs _ hp with h3 | h3
      · have h4 := hpos z h3.2
        rw [sum_delay_eq_length hunf, h2] at h4
        have h5 : lineLength M (-ν) = -lineLength M ν := by
          simp [lineLength]
        linarith
      · have h4 := (hms _ h3).2
        have h5 : F.symm ξ = (0, -1) := by
          rw [F.symm_apply_eq, hF, h2, neg_one_smul]
        simp only [h5] at h4
        norm_num at h4
  let c : ℂ := (1 / (2 * Real.pi) : ℂ) * (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ ^ (m + 1)
  refine ⟨c * C, ?_⟩
  refine (congrArg RapidDecay (funext fun k => ?_)).mp
    (((rapidDecay_freeChain_sub_local M hw hb hbc hb1).add (rapidDecay_const_mul c
      (rapidDecay_pow_mul (finrank ℝ (Fin (m + 1) → Point)) hdecay))).add
        (rapidDecay_const_mul c hC))
  have hwave : Continuous fun p => wave k (chainPhase M p) :=
    (contDiff_wave k).continuous.comp (continuous_chainPhase M)
  have hvol := isAddHaarMeasure_markedTuples m
  have h2 : ∫ p, wave k (chainPhase M p) * D p =
      (∫ p : (Fin (m + 1) → Point) × MarkedPoint m, wave k (chainPhase M p) *
        ((b p.1 : ℂ) * w p.2)) - ∫ p, wave k (chainPhase M p) * model p := by
    have i1 : Integrable fun p : (Fin (m + 1) → Point) × MarkedPoint m =>
        wave k (chainPhase M p) * ((b p.1 : ℂ) * w p.2) :=
      (hwave.mul hbw.continuous).integrable_of_hasCompactSupport hbwc.mul_left
    have i2 : Integrable fun p => wave k (chainPhase M p) * model p :=
      (hwave.mul hm.continuous).integrable_of_hasCompactSupport hmc.mul_left
    refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans (integral_sub i1 i2)
    simp only [D]
    ring
  rw [h2]
  simp only [c, model]
  ring

end HearingTetrahedra.Wave.ImageEvaluation
