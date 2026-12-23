import HearingTetrahedra.Wave.RowEvaluation.BandPieceMoment
import HearingTetrahedra.Wave.RowEvaluation.BandPieceRemoval

/-!
# One mark less in an unfolded chain

At fixed covectors of the other gaps, the integral over the last covector and the last mark is a
free half-wave of a plane wave with a large plateau. Its replacement by the moved plane wave gives
the chain with one mark less. The weight may depend jointly on the other positions and on all
delays. Read backwards, the theorem restores a mark together with the original law of the delays.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ}

/-- The positions of the marks that stay, the delays before them and the last delay. -/
abbrev StepPoint (m : ℕ) := (Fin (m + 1) → Point) × ((Fin (m + 1) → ℝ) × ℝ)

/-- The weight with the last mark: a cutoff `χ` at its position. -/
def restoreWeight (χ : Point → ℂ) (u : KeptWeight m) (z : MarkedPoint (m + 1)) : ℂ :=
  χ (z.1 (Fin.last (m + 1))) * u (fun j => z.1 j.castSucc, z.2)

/-- The weight without the last mark: the last two delays are joined, and the weight is integrated
over the splittings. -/
def mergeWeight (u : KeptWeight m) (z : MarkedPoint m) : ℂ :=
  ∫ t, u (z.1, splitDelay (Fin.last m) z.2 t)

/-- The weight with the last mark is a joint weight. -/
theorem jointTest_restoreWeight {χ : Point → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {u : KeptWeight m} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    JointTest (restoreWeight χ u) := by
  constructor
  · exact (hχ.comp (by fun_prop)).mul (hu.comp (by fun_prop))
  · let g : Point × ((Fin (m + 1) → Point) × (Fin (m + 2) → ℝ)) → MarkedPoint (m + 1) :=
      fun q => (Fin.snoc (α := fun _ => Point) q.2.1 q.1, q.2.2)
    have hg : Continuous g :=
      (continuous_appendLast.comp (f := fun q : Point × ((Fin (m + 1) → Point) ×
        (Fin (m + 2) → ℝ)) => (q.2.1, q.1)) (by fun_prop)).prodMk (by fun_prop)
    refine HasCompactSupport.intro ((hχc.isCompact.prod hc.isCompact).image hg) fun z hz => ?_
    by_contra hne
    exact hz ⟨(z.1 (Fin.last (m + 1)), (fun j => z.1 j.castSucc, z.2)),
      ⟨subset_tsupport _ (left_ne_zero_of_mul hne), subset_tsupport _ (right_ne_zero_of_mul hne)⟩,
      Prod.ext (Fin.snoc_init_self z.1) rfl⟩

/-- The weight without the last mark is a joint weight. -/
theorem jointTest_mergeWeight {u : KeptWeight m} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : JointTest (mergeWeight u) := by
  let g : MarkedPoint m × ℝ → (Fin (m + 1) → Point) × (Fin (m + 2) → ℝ) :=
    fun q => (q.1.1, splitDelay (Fin.last m) q.1.2 q.2)
  have hg : ContDiff ℝ ∞ g := ContDiff.prodMk (by fun_prop)
    ((contDiff_splitDelay (Fin.last m)).comp (by fun_prop :
      ContDiff ℝ ∞ fun q : MarkedPoint m × ℝ => (q.1.2, q.2)))
  have hge : Topology.IsClosedEmbedding g := by
    refine Function.LeftInverse.isClosedEmbedding
      (f := fun q : (Fin (m + 1) → Point) × (Fin (m + 2) → ℝ) =>
        (((q.1, joinDelay (Fin.last m) q.2), q.2 (Fin.last m).succ) : MarkedPoint m × ℝ)) ?_ ?_
      hg.continuous
    · rintro ⟨⟨x, r⟩, t⟩
      exact Prod.ext (Prod.ext rfl (joinDelay_splitDelay _ r t)) (by simp [g, splitDelay])
    · exact (continuous_fst.prodMk ((continuous_joinDelay _).comp continuous_snd)).prodMk
        (by fun_prop)
  exact ⟨contDiff_fiberIntegral (hu.comp hg) (hc.comp_isClosedEmbedding hge),
    hasCompactSupport_fiberIntegral (hc.comp_isClosedEmbedding hge)⟩

/-- The factor of the integrand that does not depend on the last covector. -/
def stepWeight (u : KeptWeight m) (k : ℝ) (ξ : Fin (m + 1) → Point) (q : StepPoint m) : ℂ :=
  chainWaves ξ q.1 0 * (u (q.1, Fin.snoc (α := fun _ => ℝ) q.2.1 q.2.2) *
    (delayPhase (fun j => k - ‖ξ j‖) q.2.1 * wave 1 (k * q.2.2)))

/-- The factor is continuous with compact support. -/
theorem stepWeight_facts {u : KeptWeight m} (hu : Continuous u) (hc : HasCompactSupport u) (k : ℝ)
    (ξ : Fin (m + 1) → Point) :
    Continuous (stepWeight u k ξ) ∧ HasCompactSupport (stepWeight u k ξ) := by
  constructor
  · refine ((continuous_chainWaves ξ 0).comp continuous_fst).mul
      ((hu.comp (continuous_fst.prodMk (continuous_appendLast.comp continuous_snd))).mul
        ((continuous_delayPhase.comp (continuous_const.prodMk
          (continuous_fst.comp continuous_snd))).mul ((contDiff_wave 1).continuous.comp ?_)))
    fun_prop
  · have hK : IsCompact ((fun q : (Fin (m + 1) → Point) × (Fin (m + 2) → ℝ) =>
        ((q.1, (fun j : Fin (m + 1) => q.2 j.castSucc, q.2 (Fin.last (m + 1)))) : StepPoint m)) ''
          tsupport u) := hc.isCompact.image (by fun_prop)
    refine HasCompactSupport.intro hK fun q hq => ?_
    by_contra hne
    exact hq ⟨_, subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hne)), by simp⟩

/-- The weight at fixed positions is continuous with compact support in the delays. -/
theorem kept_slice {u : KeptWeight m} (hu : Continuous u) (hc : HasCompactSupport u)
    (x : Fin (m + 1) → Point) :
    Continuous (fun t => u (x, t)) ∧ HasCompactSupport fun t => u (x, t) :=
  ⟨hu.comp (Continuous.prodMk_right x), HasCompactSupport.intro (hc.isCompact.image continuous_snd)
    fun _ ht => image_eq_zero_of_notMem_tsupport fun h => ht ⟨_, h, rfl⟩⟩

/-- The kernel of the last covector. -/
def lastKernel (χ : Point → ℂ) (ξ : Point) (b : Point) (s : ℝ) (η : Point) : ℂ :=
  (((2 * Real.pi) ^ finrank ℝ Point : ℝ) : ℂ)⁻¹ *
    (wave 1 (⟪η, b⟫ - ‖η‖ * s) * apertureTransform χ 1 (ξ - η))

/-- The integral of the kernel is the free half-wave of the cut-off plane wave. -/
theorem integral_lastKernel (χ : Point → ℂ) (ξ b : Point) (s : ℝ) :
    ∫ η, lastKernel χ ξ b s η = freeWave s (fun y => χ y * planeWave ξ y) b := by
  simp only [lastKernel, freeWave, cutoff_transform]
  exact integral_const_mul _ _

/-- The position integral with one more covector. -/
theorem chainPosition_snoc (G : Point ≃ᵃⁱ[ℝ] Point) {χ : Point → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {u : KeptWeight m} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (k : ℝ) (ξ : Fin (m + 1) → Point) (η : Point) :
    chainPosition (closedMotions (m + 1) G) (restoreWeight χ u) k
      (Fin.snoc (α := fun _ => Point) ξ η) = ∫ q : StepPoint m,
        stepWeight u k ξ q * lastKernel χ (ξ (Fin.last m)) (G (q.1 0)) q.2.2 η := by
  have hw := jointTest_restoreWeight hχ hχc hu hc
  let l : Fin (m + 1) → ℝ := fun j => k - ‖ξ j‖
  have hl : (fun j => k - ‖(Fin.snoc (α := fun _ => Point) ξ η : Fin (m + 2) → Point) j‖) =
      Fin.snoc (α := fun _ => ℝ) l (k - ‖η‖) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc, l]
  let Λ : (Fin (m + 1) → Point) → ℂ := fun x =>
    ∫ t, u (x, t) * delayPhase (Fin.snoc (α := fun _ => ℝ) l (k - ‖η‖)) t
  let F : (Fin (m + 2) → Point) → ℂ := fun x =>
    chainWaves (Fin.snoc (α := fun _ => Point) ξ η : Fin (m + 2) → Point) x (G (x 0)) *
      (χ (x (Fin.last (m + 1))) * Λ fun j => x j.castSucc)
  have hFeq (x : Fin (m + 2) → Point) :
      (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave
        ((Fin.snoc (α := fun _ => Point) ξ η : Fin (m + 2) → Point) j)
          (gapVector (closedMotions (m + 1) G) x j)) *
        delayTransform (restoreWeight χ u) (fun j => k -
          ‖(Fin.snoc (α := fun _ => Point) ξ η : Fin (m + 2) → Point) j‖) x = F x := by
    rw [chainWaves_closed, hl]
    simp only [F, Λ, delayTransform, restoreWeight, mul_assoc]
    rw [integral_const_mul]
  have hFi : Integrable F :=
    (integrable_chainIntegrand (closedMotions (m + 1) G) hw k _).congr (ae_of_all _ hFeq)
  have e1 : chainPosition (closedMotions (m + 1) G) (restoreWeight χ u) k
      (Fin.snoc (α := fun _ => Point) ξ η) = ∫ x, F x :=
    integral_congr_ae (ae_of_all _ hFeq)
  let c₃ : ℂ := (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹
  have e2 (x : Fin (m + 1) → Point) : ∫ y, F (Fin.snoc (α := fun _ => Point) x y) =
      chainWaves ξ x 0 * (c₃ * planeWave η (G (x 0)) *
        apertureTransform χ 1 (ξ (Fin.last m) - η)) * Λ x := by
    have h2 (y : Point) : F (Fin.snoc (α := fun _ => Point) x y) =
        chainWaves ξ x 0 * (c₃ * planeWave η (G (x 0))) * Λ x *
          (wave 1 (-⟪η, y⟫) * (χ y * planeWave (ξ (Fin.last m)) y)) := by
      have h0 : (Fin.snoc (α := fun _ => Point) x y : Fin (m + 2) → Point) 0 = x 0 := by
        rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      have h3 : planeWave η (G (x 0) - y) = planeWave η (G (x 0)) * wave 1 (-⟪η, y⟫) := by
        simp only [planeWave, wave, ← Complex.exp_add]
        congr 1
        rw [inner_sub_right]
        push_cast
        ring
      simp only [F, h0, Fin.snoc_last, Fin.snoc_castSucc]
      rw [chainWaves_snoc, chainWaves_end ξ x y, h3]
      ring
    simp only [h2]
    rw [integral_const_mul, cutoff_transform]
    ring
  have hfin : finrank ℝ Point = 3 := by simp [Point]
  obtain ⟨w1, w2⟩ := stepWeight_facts hu.continuous hc k ξ
  have hvol : (volume : Measure (StepPoint m)) = volume.prod volume := rfl
  have hi : Integrable (fun q : StepPoint m => stepWeight u k ξ q *
      lastKernel χ (ξ (Fin.last m)) (G (q.1 0)) q.2.2 η) (volume.prod volume) := by
    rw [← hvol]
    refine Continuous.integrable_of_hasCompactSupport (w1.mul ?_) w2.mul_right
    have h1 : Continuous G := G.continuous
    unfold lastKernel wave
    fun_prop
  rw [e1, integral_snoc hFi, hvol, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  obtain ⟨g1, g2⟩ := kept_slice hu.continuous hc x
  beta_reduce
  rw [e2]
  simp only [Λ]
  rw [integral_phase_snoc g1 g2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have h5 : wave 1 (⟪η, G (x 0)⟫ - ‖η‖ * q.2) * wave 1 (k * q.2) =
      planeWave η (G (x 0)) * wave 1 ((k - ‖η‖) * q.2) := by
    simp only [planeWave, wave, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [stepWeight, lastKernel, hfin, l]
  linear_combination (-(chainWaves ξ x 0 * c₃ * apertureTransform χ 1 (ξ (Fin.last m) - η) *
    u (x, Fin.snoc (α := fun _ => ℝ) q.1 q.2) * delayPhase (fun j => k - ‖ξ j‖) q.1)) * h5

/-- The integral over the last covector. -/
theorem integral_last_covector (G : Point ≃ᵃⁱ[ℝ] Point) {χ : Point → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {u : KeptWeight m} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (k : ℝ) (ξ : Fin (m + 1) → Point) :
    Integrable (fun q : StepPoint m => stepWeight u k ξ q *
        freeWave q.2.2 (fun y => χ y * planeWave (ξ (Fin.last m)) y) (G (q.1 0))) ∧
      ∫ η, chainPosition (closedMotions (m + 1) G) (restoreWeight χ u) k
        (Fin.snoc (α := fun _ => Point) ξ η) = ∫ q : StepPoint m, stepWeight u k ξ q *
          freeWave q.2.2 (fun y => χ y * planeWave (ξ (Fin.last m)) y) (G (q.1 0)) := by
  obtain ⟨w1, w2⟩ := stepWeight_facts hu.continuous hc k ξ
  have h1 : Continuous G := G.continuous
  have hap : Integrable fun η => apertureTransform χ 1 (ξ (Fin.last m) - η) :=
    (integrable_cutoff_transform hχ hχc).comp_sub_left _
  have hi : Integrable (fun p : Point × StepPoint m => stepWeight u k ξ p.2 *
      lastKernel χ (ξ (Fin.last m)) (G (p.2.1 0)) p.2.2.2 p.1) (volume.prod volume) := by
    have w3 : Integrable (stepWeight u k ξ) := w1.integrable_of_hasCompactSupport w2
    have h2 := (hap.mul_prod w3).mul_bdd
      (g := fun p : Point × StepPoint m => (((2 * Real.pi) ^ finrank ℝ Point : ℝ) : ℂ)⁻¹ *
        wave 1 (⟪p.1, G (p.2.1 0)⟫ - ‖p.1‖ * p.2.2.2))
      (c := ‖(((2 * Real.pi) ^ finrank ℝ Point : ℝ) : ℂ)⁻¹‖)
      (Continuous.aestronglyMeasurable (by unfold wave; fun_prop))
      (ae_of_all _ fun p => by rw [norm_mul, norm_wave, mul_one])
    refine h2.congr (ae_of_all _ fun p => ?_)
    simp only [lastKernel]
    ring
  have h3 (q : StepPoint m) : ∫ η, stepWeight u k ξ q *
      lastKernel χ (ξ (Fin.last m)) (G (q.1 0)) q.2.2 η = stepWeight u k ξ q *
        freeWave q.2.2 (fun y => χ y * planeWave (ξ (Fin.last m)) y) (G (q.1 0)) := by
    rw [integral_const_mul, integral_lastKernel]
  constructor
  · refine hi.integral_prod_right.congr (ae_of_all _ fun q => ?_)
    exact h3 q
  · simp only [chainPosition_snoc G hχ hχc hu hc]
    rw [integral_integral_swap hi]
    simp only [h3]

/-- The position integral of the chain with one mark less and joined delays. -/
theorem chainPosition_merge (G : Point ≃ᵃⁱ[ℝ] Point) {u : KeptWeight m} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (k : ℝ) (ξ : Fin (m + 1) → Point) :
    Integrable (fun q : StepPoint m => stepWeight u k ξ q *
        (planeWave (ξ (Fin.last m)) (G (q.1 0)) * wave 1 (-(‖ξ (Fin.last m)‖ * q.2.2)))) ∧
      chainPosition (closedMotions m G) (mergeWeight u) k ξ =
        ∫ q : StepPoint m, stepWeight u k ξ q *
          (planeWave (ξ (Fin.last m)) (G (q.1 0)) * wave 1 (-(‖ξ (Fin.last m)‖ * q.2.2))) := by
  obtain ⟨w1, w2⟩ := stepWeight_facts hu.continuous hc k ξ
  have h1 : Continuous G := G.continuous
  let l : Fin (m + 1) → ℝ := fun j => k - ‖ξ j‖
  have hi : Integrable (fun q : StepPoint m => stepWeight u k ξ q *
      (planeWave (ξ (Fin.last m)) (G (q.1 0)) * wave 1 (-(‖ξ (Fin.last m)‖ * q.2.2)))) :=
    Continuous.integrable_of_hasCompactSupport (w1.mul (by unfold planeWave wave; fun_prop))
      w2.mul_right
  refine ⟨hi, ?_⟩
  have hvol : (volume : Measure (StepPoint m)) = volume.prod volume := rfl
  rw [hvol] at hi ⊢
  rw [integral_prod _ hi, chainPosition]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  obtain ⟨g1, g2⟩ := kept_slice hu.continuous hc x
  beta_reduce
  have h6 : delayTransform (mergeWeight u) l x = _ := integral_phase_merge g1 g2 l
  change _ * delayTransform (mergeWeight u) l x = _
  rw [chainWaves_closed, chainWaves_end, h6, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have h5 : wave 1 (k * q.2) * wave 1 (-(‖ξ (Fin.last m)‖ * q.2)) =
      wave 1 ((k - ‖ξ (Fin.last m)‖) * q.2) := by
    simp only [wave, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [stepWeight, l]
  linear_combination (-(chainWaves ξ x 0 * u (x, Fin.snoc (α := fun _ => ℝ) q.1 q.2) *
    delayPhase (fun j => k - ‖ξ j‖) q.1 * planeWave (ξ (Fin.last m)) (G (x 0)))) * h5

/-- The error of the removal at fixed covectors. -/
theorem exists_step_bound (G : Point ≃ᵃⁱ[ℝ] Point) {χ : Point → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {u : KeptWeight m} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) {o : Point} {r₀ S R : ℝ} (hr₀ : 0 ≤ r₀) (hS : 0 ≤ S)
    (hR : r₀ + S < R)
    (hone : ∀ y, ‖y - o‖ < R → χ y = 1) (hur : ∀ x t, u (x, t) ≠ 0 → ‖G (x 0) - o‖ ≤ r₀)
    (hus : ∀ x t, u (x, t) ≠ 0 → |t (Fin.last (m + 1))| ≤ S)
    (P N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ) (ξ : Fin (m + 1) → Point),
      ‖(∫ η, chainPosition (closedMotions (m + 1) G) (restoreWeight χ u) k
          (Fin.snoc (α := fun _ => Point) ξ η)) -
        chainPosition (closedMotions m G) (mergeWeight u) k ξ‖ ≤
          C * ((∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ P)⁻¹) * ((1 + ‖ξ (Fin.last m)‖ ^ 2) ^ N)⁻¹) := by
  obtain ⟨D, hD, h₁⟩ := exists_plateau_bound hχ hχc hr₀ hS hR hone N
  obtain ⟨C, hC, h₂⟩ := exists_partial_bound hu hc P
  let κ : ℝ := ‖(((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹‖ ^ (m + 1)
  have hκ : 0 ≤ κ := by positivity
  let K : Set (Fin (m + 1) → Point) := Prod.fst '' tsupport u
  have hK : IsCompact K := hc.isCompact.image continuous_fst
  let β : ℝ := volume.real K
  have hβ : 0 ≤ β := measureReal_nonneg
  refine ⟨κ * β * (2 * S * (C * D)), by positivity, fun k ξ => ?_⟩
  obtain ⟨i1, e1⟩ := integral_last_covector G hχ hχc hu hc k ξ
  obtain ⟨i2, e2⟩ := chainPosition_merge G hu hc k ξ
  let η₀ := ξ (Fin.last m)
  let W : ℝ := ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ P)⁻¹
  let V : ℝ := ((1 + ‖η₀‖ ^ 2) ^ N)⁻¹
  have hW : 0 ≤ W := Finset.prod_nonneg fun _ _ => by positivity
  have hV : 0 ≤ V := by positivity
  let e : Point → ℝ → ℂ := fun b s => freeWave s (fun y => χ y * planeWave η₀ y) b -
    planeWave η₀ b * wave 1 (-(‖η₀‖ * s))
  have i3 : Integrable (fun q : StepPoint m => stepWeight u k ξ q * e (G (q.1 0)) q.2.2) :=
    (i1.sub i2).congr (ae_of_all _ fun q => by simp only [e, η₀, Pi.sub_apply]; ring)
  have e3 : (∫ q : StepPoint m, stepWeight u k ξ q *
      freeWave q.2.2 (fun y => χ y * planeWave (ξ (Fin.last m)) y) (G (q.1 0))) -
        (∫ q : StepPoint m, stepWeight u k ξ q * (planeWave (ξ (Fin.last m)) (G (q.1 0)) *
          wave 1 (-(‖ξ (Fin.last m)‖ * q.2.2)))) =
      ∫ q : StepPoint m, stepWeight u k ξ q * e (G (q.1 0)) q.2.2 := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [e, η₀]
    ring
  rw [e1, e2, e3]
  have hvol : (volume : Measure (StepPoint m)) = volume.prod volume := rfl
  have hvol' : (volume : Measure ((Fin (m + 1) → ℝ) × ℝ)) = volume.prod volume := rfl
  rw [hvol] at i3 ⊢
  rw [integral_prod _ i3]
  have hin (x : Fin (m + 1) → Point) : ‖∫ q : (Fin (m + 1) → ℝ) × ℝ,
      stepWeight u k ξ (x, q) * e (G (x 0)) q.2‖ ≤
        K.indicator (fun _ => κ * (2 * S * (C * D)) * (W * V)) x := by
    by_cases hx : ∃ t, u (x, t) ≠ 0
    swap
    · have h0 (t : Fin (m + 2) → ℝ) : u (x, t) = 0 := by
        by_contra h
        exact hx ⟨t, h⟩
      simp only [stepWeight, h0, zero_mul, mul_zero, integral_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) x
    obtain ⟨t₀, ht₀⟩ := hx
    have hxK : x ∈ K := ⟨(x, t₀), subset_tsupport _ ht₀, rfl⟩
    rw [indicator_of_mem hxK]
    have hcont : Integrable (fun q : (Fin (m + 1) → ℝ) × ℝ =>
        stepWeight u k ξ (x, q) * e (G (x 0)) q.2) (volume.prod volume) := by
      have hpw : ContDiff ℝ ∞ (planeWave η₀) := by
        unfold planeWave
        exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (innerSL ℝ η₀).contDiff)).cexp
      have hfw : Continuous fun s => freeWave s (fun y => χ y * planeWave η₀ y) (G (x 0)) :=
        continuous_freeWave_time (hχ.mul hpw) hχc.mul_right _
      obtain ⟨w1, w2⟩ := stepWeight_facts hu.continuous hc k ξ
      rw [← hvol']
      refine Continuous.integrable_of_hasCompactSupport ((w1.comp (Continuous.prodMk_right x)).mul
        ((hfw.comp continuous_snd).sub (continuous_const.mul ((contDiff_wave 1).continuous.comp
          (by fun_prop))))) ?_
      refine HasCompactSupport.intro (w2.isCompact.image continuous_snd) fun q hq => ?_
      by_contra hne
      exact hq ⟨(x, q), subset_tsupport _ (left_ne_zero_of_mul hne), rfl⟩
    rw [hvol', integral_prod_symm _ hcont]
    have hs (s : ℝ) : ‖∫ t : Fin (m + 1) → ℝ, stepWeight u k ξ (x, (t, s)) * e (G (x 0)) s‖ ≤
        (Icc (-S) S).indicator (fun _ => κ * (C * D) * (W * V)) s := by
      have h3 : ∫ t : Fin (m + 1) → ℝ, stepWeight u k ξ (x, (t, s)) * e (G (x 0)) s =
          chainWaves ξ x 0 * wave 1 (k * s) * e (G (x 0)) s *
            ∫ t : Fin (m + 1) → ℝ, u (x, Fin.snoc (α := fun _ => ℝ) t s) *
              delayPhase (fun j => k - ‖ξ j‖) t := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only [stepWeight]
        ring
      by_cases hs : s ∈ Icc (-S) S
      · rw [indicator_of_mem hs, h3, norm_mul, norm_mul, norm_mul, norm_wave, mul_one,
          norm_chainWaves]
        have h4 : ‖e (G (x 0)) s‖ ≤ D * V := h₁ η₀ (G (x 0)) s (hur _ _ ht₀) (abs_le.mpr hs)
        have h5 := h₂ (fun j => k - ‖ξ j‖) x s
        calc _ ≤ κ * (D * V) * (C * W) := by gcongr
          _ = _ := by ring
      · have h6 (t : Fin (m + 1) → ℝ) : u (x, Fin.snoc (α := fun _ => ℝ) t s) = 0 := by
          by_contra h7
          have h8 := hus _ _ h7
          rw [Fin.snoc_last] at h8
          exact hs (abs_le.mp h8)
        rw [indicator_of_notMem hs, h3]
        simp [h6]
    refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by simp))) (ae_of_all _ hs)).trans_eq ?_
    rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul,
      max_eq_left (by linarith)]
    ring
  refine (norm_integral_le_of_norm_le ((integrable_indicator_iff hK.measurableSet).mpr
    (integrableOn_const hK.measure_lt_top.ne)) (ae_of_all _ hin)).trans_eq ?_
  rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul]
  simp only [β, W, V, η₀]
  ring

/-- **Removal and restoration of the last mark.** Let `u` be a joint weight of the marks that stay
and of all delays, and let the cutoff `χ` be one on a ball that contains the reach of the last
gap. Then the chain with the last mark and the weight `χ u` agrees with the chain without this mark
and with the joined delays, up to rapid decay. -/
theorem rapidDecay_removeLast (G : Point ≃ᵃⁱ[ℝ] Point) {χ : Point → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {u : KeptWeight m} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) {o : Point} {r₀ S R : ℝ} (hr₀ : 0 ≤ r₀) (hS : 0 ≤ S)
    (hR : r₀ + S < R)
    (hone : ∀ y, ‖y - o‖ < R → χ y = 1) (hur : ∀ x t, u (x, t) ≠ 0 → ‖G (x 0) - o‖ ≤ r₀)
    (hus : ∀ x t, u (x, t) ≠ 0 → |t (Fin.last (m + 1))| ≤ S) :
    RapidDecay fun k => freeChain (closedMotions (m + 1) G) (restoreWeight χ u) k -
      freeChain (closedMotions m G) (mergeWeight u) k := by
  intro N₀
  let N := N₀ + 3 * (m + 1)
  obtain ⟨C, hC, h⟩ := exists_step_bound G hχ hχc hu hc hr₀ hS hR hone hur hus (N + 3) N
  have hw := jointTest_restoreWeight hχ hχc hu hc
  have hw' := jointTest_mergeWeight hu hc
  let I := ∫ ξ : Fin (m + 1) → Point, ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹
  have hI : 0 ≤ I := integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
  refine ⟨‖(1 / (2 * Real.pi) : ℂ)‖ * (C * 2 ^ N * 8 ^ (m + 1) * I), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  have hk0 : 0 < k := one_pos.trans_le hk
  have hint := integrable_chainPosition (closedMotions (m + 1) G) hw k
  rw [freeChain_eq_position, freeChain_eq_position, integral_snoc hint, ← mul_sub,
    ← integral_sub (integrable_snoc hint) (integrable_chainPosition _ hw' k), norm_mul,
    mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hpt (ξ : Fin (m + 1) → Point) :
      (∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ (N + 3))⁻¹) * ((1 + ‖ξ (Fin.last m)‖ ^ 2) ^ N)⁻¹ ≤
        2 ^ N * 8 ^ (m + 1) * (k ^ N₀)⁻¹ * ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹ := by
    have g1 : ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ (N + 3))⁻¹ =
        (∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ N)⁻¹) * ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ 3)⁻¹ := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [pow_add, mul_inv]
    have g2 : ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ N)⁻¹ ≤ ((1 + (k - ‖ξ (Fin.last m)‖) ^ 2) ^ N)⁻¹ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.last m))]
      refine mul_le_of_le_one_right (by positivity) (Finset.prod_le_one (fun j _ => by positivity)
        fun j _ => inv_le_one_of_one_le₀ (one_le_pow₀ ?_))
      linarith [sq_nonneg (k - ‖ξ j‖)]
    have g3 := centered_weights_le k ‖ξ (Fin.last m)‖ N
    have g4 := chainWeights_le k ξ
    have g5 : 0 ≤ ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ 3)⁻¹ :=
      Finset.prod_nonneg fun _ _ => by positivity
    have g6 : 0 ≤ ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹ := Finset.prod_nonneg fun _ _ => by positivity
    have g7 : ((1 + k ^ 2) ^ N)⁻¹ * ((1 + k ^ 2) ^ 3) ^ (m + 1) ≤ (k ^ N₀)⁻¹ := by
      have g8 : (1 + k ^ 2) ^ N = (1 + k ^ 2) ^ N₀ * ((1 + k ^ 2) ^ 3) ^ (m + 1) := by
        rw [← pow_mul, ← pow_add]
      rw [g8, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hk0.le (by nlinarith) N₀)
    calc _ = (∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ N)⁻¹) * ((1 + ‖ξ (Fin.last m)‖ ^ 2) ^ N)⁻¹ *
          ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ 3)⁻¹ := by rw [g1]; ring
      _ ≤ (((1 + ‖ξ (Fin.last m)‖ ^ 2) ^ N)⁻¹ * ((1 + (k - ‖ξ (Fin.last m)‖) ^ 2) ^ N)⁻¹) *
          ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ 3)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ g5
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left g2 (by positivity)
      _ ≤ (2 ^ N * ((1 + k ^ 2) ^ N)⁻¹) * ((8 * (1 + k ^ 2) ^ 3) ^ (m + 1) *
          ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹) := mul_le_mul g3 g4 g5 (by positivity)
      _ = 2 ^ N * 8 ^ (m + 1) * (((1 + k ^ 2) ^ N)⁻¹ * ((1 + k ^ 2) ^ 3) ^ (m + 1)) *
          ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹ := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  refine (norm_integral_le_of_norm_le ((integrable_chainWeights m).const_mul
    (C * (2 ^ N * 8 ^ (m + 1) * (k ^ N₀)⁻¹))) (ae_of_all _ fun ξ => (h k ξ).trans ?_)).trans_eq ?_
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpt ξ) hC
  · rw [integral_const_mul, div_eq_mul_inv]
    simp only [I]
    ring

end HearingTetrahedra.Wave.RowEvaluation
