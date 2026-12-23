import HearingTetrahedra.Wave.ImageEvaluation.DelayMerge
import HearingTetrahedra.Wave.RowEvaluation.BandPieceChain
import HearingTetrahedra.Wave.RowEvaluation.GapStep
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Removal of the marks of an unfolded chain

If the cutoff of the last mark is one on a large ball, the free half-wave carries the plane wave of
the gap before this mark to a plane wave, in all directions and up to every power of the frequency.
So the last mark can be removed, and the last two delays are joined.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ}

/-- Integration over tuples, with the last entry as inner variable. -/
theorem integral_snoc {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)] {n : ℕ}
    {F : (Fin (n + 1) → X) → ℂ} (hF : Integrable F) :
    ∫ x, F x = ∫ x' : Fin n → X, ∫ y, F (Fin.snoc (α := fun _ => X) x' y) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => X) (Fin.last n)).symm
  have h1 (q : X × (Fin n → X)) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X)
      (Fin.last n)).symm q = Fin.snoc (α := fun _ => X) q.2 q.1 := by
    change (Fin.last n).insertNth (α := fun _ => X) q.1 q.2 = _
    exact Fin.insertNth_last' q.1 q.2
  have h2 := h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.mpr hF
  have h3 := h.integral_comp (MeasurableEquiv.measurableEmbedding _) F
  rw [← h3]
  simp only [Function.comp_def, h1] at h2 ⊢
  exact integral_prod_symm _ h2

/-- An integrable function of tuples is integrable in the last entry, and its integral over the last
entry is integrable. -/
theorem integrable_snoc {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)] {n : ℕ}
    {F : (Fin (n + 1) → X) → ℂ} (hF : Integrable F) :
    Integrable fun x' : Fin n → X => ∫ y, F (Fin.snoc (α := fun _ => X) x' y) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => X) (Fin.last n)).symm
  have h1 (q : X × (Fin n → X)) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X)
      (Fin.last n)).symm q = Fin.snoc (α := fun _ => X) q.2 q.1 := by
    change (Fin.last n).insertNth (α := fun _ => X) q.1 q.2 = _
    exact Fin.insertNth_last' q.1 q.2
  have h2 := h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.mpr hF
  simp only [Function.comp_def, h1] at h2
  exact Integrable.integral_prod_right h2

/-- The product of the plane waves of the gaps between the marks and of a last gap that ends at
`b`. -/
def chainWaves (ξ x : Fin (m + 1) → Point) (b : Point) : ℂ :=
  (∏ j : Fin m, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
    planeWave (ξ j.castSucc) (x j.succ - x j.castSucc)) *
      ((((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave (ξ (Fin.last m)) (b - x (Fin.last m)))

/-- The plane waves of the unfolded chain. -/
theorem chainWaves_closed (G : Point ≃ᵃⁱ[ℝ] Point) (ξ x : Fin (m + 1) → Point) :
    ∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave (ξ j) (gapVector (closedMotions m G) x j) =
      chainWaves ξ x (G (x 0)) := by
  rw [Fin.prod_univ_castSucc, chainWaves]
  simp only [gapVector, closedMotions_last, Fin.last_add_one, closedMotions_castSucc,
    Fin.coeSucc_eq_succ, AffineIsometryEquiv.coe_refl, id_eq]

/-- The plane waves with one more mark. -/
theorem chainWaves_snoc (ξ x : Fin (m + 1) → Point) (η y b : Point) :
    chainWaves (Fin.snoc (α := fun _ => Point) ξ η : Fin (m + 2) → Point)
      (Fin.snoc (α := fun _ => Point) x y) b =
        chainWaves ξ x y * ((((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave η (b - y)) := by
  rw [chainWaves, Fin.prod_univ_castSucc, chainWaves]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_castSucc, Fin.succ_last]

/-- The plane waves depend on the end point by one plane wave. -/
theorem chainWaves_end (ξ x : Fin (m + 1) → Point) (b : Point) :
    chainWaves ξ x b = chainWaves ξ x 0 * planeWave (ξ (Fin.last m)) b := by
  have h : planeWave (ξ (Fin.last m)) (b - x (Fin.last m)) =
      planeWave (ξ (Fin.last m)) (0 - x (Fin.last m)) * planeWave (ξ (Fin.last m)) b := by
    simp only [planeWave, ← Complex.exp_add]
    congr 1
    rw [inner_sub_right, inner_sub_right, inner_zero_right]
    push_cast
    ring
  rw [chainWaves, chainWaves, h]
  ring

/-- The plane waves are bounded. -/
theorem norm_chainWaves (ξ x : Fin (m + 1) → Point) (b : Point) :
    ‖chainWaves ξ x b‖ = ‖(((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹‖ ^ (m + 1) := by
  simp only [chainWaves, norm_mul, norm_prod, norm_spaceWave, mul_one, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact (pow_succ _ _).symm

/-- The plane waves are continuous in the marks. -/
theorem continuous_chainWaves (ξ : Fin (m + 1) → Point) (b : Point) :
    Continuous fun x => chainWaves ξ x b := by
  unfold chainWaves planeWave
  fun_prop

/-- The weight of an unfolded chain: a function of the first mark, one cutoff for all other marks
and a law of the delays. -/
def plateauWeight (A χ : Point → ℂ) (Θ : (Fin (m + 1) → ℝ) → ℝ) (z : MarkedPoint m) : ℂ :=
  A (z.1 0) * (∏ j : Fin m, χ (z.1 j.succ)) * (Θ z.2 : ℂ)

/-- The weight is a joint weight. -/
theorem jointTest_plateauWeight {A χ : Point → ℂ} (hA : ContDiff ℝ ∞ A) (hAc : HasCompactSupport A)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {Θ : (Fin (m + 1) → ℝ) → ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘc : HasCompactSupport Θ) : JointTest (plateauWeight A χ Θ) := by
  constructor
  · exact ((hA.comp (by fun_prop)).mul (contDiff_prod fun j _ => hχ.comp (by fun_prop))).mul
      (Complex.ofRealCLM.contDiff.comp (hΘ.comp contDiff_snd))
  · refine HasCompactSupport.intro ((isCompact_univ_pi fun j : Fin (m + 1) =>
      (Fin.cases hAc.isCompact (fun _ => hχc.isCompact) j :
        IsCompact (Fin.cases (motive := fun _ => Set Point) (tsupport A)
          (fun _ => tsupport χ) j))).prod
          hΘc.isCompact) fun z hz => ?_
    by_contra hne
    have h1 := left_ne_zero_of_mul hne
    refine hz ⟨fun j _ => ?_, subset_tsupport _ fun h => right_ne_zero_of_mul hne (by simp [h])⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · exact subset_tsupport _ (left_ne_zero_of_mul h1)
    · exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h1) j
        (Finset.mem_univ j))

/-- The transform of a law of the delays. -/
def lawPhase (Θ : (Fin (m + 1) → ℝ) → ℝ) (l : Fin (m + 1) → ℝ) : ℂ :=
  ∫ t, (Θ t : ℂ) * delayPhase l t

/-- The delay transform of the weight. -/
theorem delayTransform_plateauWeight (A χ : Point → ℂ) (Θ : (Fin (m + 1) → ℝ) → ℝ)
    (l : Fin (m + 1) → ℝ) (x : Fin (m + 1) → Point) :
    delayTransform (plateauWeight A χ Θ) l x =
      A (x 0) * (∏ j : Fin m, χ (x j.succ)) * lawPhase Θ l := by
  simp only [delayTransform, plateauWeight, lawPhase, mul_assoc]
  rw [integral_const_mul, integral_const_mul]

/-- Appending an entry to a tuple is continuous. -/
theorem continuous_appendLast {X : Type*} [TopologicalSpace X] {n : ℕ} :
    Continuous fun q : (Fin n → X) × X =>
      (Fin.snoc (α := fun _ => X) q.1 q.2 : Fin (n + 1) → X) := by
  refine continuous_pi fun j => Fin.lastCases ?_ (fun j => ?_) j
  · simp only [Fin.snoc_last]
    fun_prop
  · simp only [Fin.snoc_castSucc]
    fun_prop

/-- A continuous function of the delays with compact support, with the last delay separated. -/
theorem integrable_appendLast {n : ℕ} {θ : (Fin (n + 1) → ℝ) → ℂ} (hθ : Continuous θ)
    (hc : HasCompactSupport θ) {g : (Fin n → ℝ) × ℝ → ℂ} (hg : Continuous g) :
    Integrable fun q : (Fin n → ℝ) × ℝ => θ (Fin.snoc (α := fun _ => ℝ) q.1 q.2) * g q := by
  refine Continuous.integrable_of_hasCompactSupport
    ((hθ.comp continuous_appendLast).mul hg) ?_
  have hK : IsCompact ((fun t : Fin (n + 1) → ℝ =>
      ((fun j : Fin n => t j.castSucc, t (Fin.last n)) : (Fin n → ℝ) × ℝ)) '' tsupport θ) :=
    hc.isCompact.image (by fun_prop)
  refine HasCompactSupport.intro hK fun q hq => ?_
  by_contra hne
  exact hq ⟨_, subset_tsupport _ (left_ne_zero_of_mul hne), by simp⟩

/-- The integral over the delays with the last delay separated. -/
theorem integral_phase_snoc {θ : (Fin (m + 2) → ℝ) → ℂ} (hθ : Continuous θ)
    (hc : HasCompactSupport θ) (l : Fin (m + 1) → ℝ) (r : ℝ) :
    ∫ t, θ t * delayPhase (Fin.snoc (α := fun _ => ℝ) l r) t = ∫ q : (Fin (m + 1) → ℝ) × ℝ,
      θ (Fin.snoc (α := fun _ => ℝ) q.1 q.2) * (delayPhase l q.1 * wave 1 (r * q.2)) := by
  have h1 (t : Fin (m + 1) → ℝ) (s : ℝ) : delayPhase (Fin.snoc (α := fun _ => ℝ) l r)
      (Fin.snoc (α := fun _ => ℝ) t s) = delayPhase l t * wave 1 (r * s) := by
    simp only [delayPhase, wave, ← Complex.exp_add]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    congr 1
    push_cast
    ring
  have h2 : Integrable fun t : Fin (m + 2) → ℝ => θ t *
      delayPhase (Fin.snoc (α := fun _ => ℝ) l r) t :=
    (hθ.mul (continuous_delayPhase.comp
      (Continuous.prodMk_right _))).integrable_of_hasCompactSupport hc.mul_right
  have h3 : Integrable (fun q : (Fin (m + 1) → ℝ) × ℝ =>
      θ (Fin.snoc (α := fun _ => ℝ) q.1 q.2) * (delayPhase l q.1 * wave 1 (r * q.2)))
        (volume.prod volume) :=
    integrable_appendLast hθ hc ((continuous_delayPhase.comp (continuous_const.prodMk
      continuous_fst)).mul ((contDiff_wave 1).continuous.comp (by fun_prop)))
  have hvol : (volume : Measure ((Fin (m + 1) → ℝ) × ℝ)) = volume.prod volume := rfl
  rw [integral_snoc h2, hvol, integral_prod _ h3]
  simp only [h1]

/-- The integral over the joined delays. -/
theorem integral_phase_merge {θ : (Fin (m + 2) → ℝ) → ℂ} (hθ : Continuous θ)
    (hc : HasCompactSupport θ) (l : Fin (m + 1) → ℝ) :
    ∫ r, (∫ t, θ (splitDelay (Fin.last m) r t)) * delayPhase l r =
      ∫ q : (Fin (m + 1) → ℝ) × ℝ, θ (Fin.snoc (α := fun _ => ℝ) q.1 q.2) *
        (delayPhase l q.1 * wave 1 (l (Fin.last m) * q.2)) := by
  let F : (Fin (m + 2) → ℝ) → ℂ := fun t => θ t * delayPhase l (joinDelay (Fin.last m) t)
  have hF : Continuous F := hθ.mul
    ((continuous_delayPhase.comp (Continuous.prodMk_right l)).comp (continuous_joinDelay _))
  have hFc : HasCompactSupport F := hc.mul_right
  have h1 : ∫ r, (∫ t, θ (splitDelay (Fin.last m) r t)) * delayPhase l r = ∫ t, F t := by
    rw [integral_splitDelay (Fin.last m) hF hFc]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    beta_reduce
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [F, joinDelay_splitDelay]
  have h3 : Integrable (fun q : (Fin (m + 1) → ℝ) × ℝ =>
      θ (Fin.snoc (α := fun _ => ℝ) q.1 q.2) *
        (delayPhase l q.1 * wave 1 (l (Fin.last m) * q.2))) (volume.prod volume) :=
    integrable_appendLast hθ hc ((continuous_delayPhase.comp (continuous_const.prodMk
      continuous_fst)).mul ((contDiff_wave 1).continuous.comp (by fun_prop)))
  have hvol : (volume : Measure ((Fin (m + 1) → ℝ) × ℝ)) = volume.prod volume := rfl
  rw [h1, integral_snoc (hF.integrable_of_hasCompactSupport hFc), hvol, integral_prod _ h3]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have h2 : joinDelay (Fin.last m) (Fin.snoc (α := fun _ => ℝ) t s) =
      t + Pi.single (Fin.last m) s := by
    rw [joinDelay, Fin.succ_last, Fin.snoc_last]
    congr 1
    funext j
    rw [Fin.removeNth_last, Fin.init_snoc]
  simp only [F, h2]
  congr 1
  simp only [delayPhase, wave, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  push_cast
  ring

/-- A weight of the marks that stay and of all delays. The position of the last mark does not
occur. -/
abbrev KeptWeight (m : ℕ) := (Fin (m + 1) → Point) × (Fin (m + 2) → ℝ) → ℂ

/-- The integral over the first delays at a given last delay decays, uniformly in the positions and
in the last delay. -/
theorem exists_partial_bound {u : KeptWeight m} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (P : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Fin (m + 1) → ℝ) (x : Fin (m + 1) → Point) (s : ℝ),
      ‖∫ t : Fin (m + 1) → ℝ, u (x, Fin.snoc (α := fun _ => ℝ) t s) * delayPhase l t‖ ≤
        C * ∏ j, ((1 + l j ^ 2) ^ P)⁻¹ := by
  obtain ⟨S, hS⟩ := (hc.isCompact.image (f := fun q : (Fin (m + 1) → Point) × (Fin (m + 2) → ℝ) =>
    q.2 (Fin.last (m + 1))) (by fun_prop)).isBounded.exists_norm_le
  let S' := max S 0
  have hS' : 0 ≤ S' := le_max_right _ _
  let e : Point := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let X : ContDiffBump (0 : Point) := ⟨S' + 1, S' + 2, by positivity, by linarith⟩
  let B : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let b : ℝ → ℂ := fun r => (B.normed volume r : ℂ)
  have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp B.contDiff_normed
  have hbc : HasCompactSupport b := B.hasCompactSupport_normed.comp_left (g := Complex.ofReal) rfl
  have hb1 : ∫ r, b r = 1 := by
    simp only [b]
    rw [integral_complex_ofReal, B.integral_normed, Complex.ofReal_one]
  let w : MarkedPoint (m + 1) → ℂ := fun z => b (z.2 (Fin.last (m + 1))) *
    ((X (z.1 (Fin.last (m + 1))) : ℂ) * u (fun j => z.1 j.castSucc,
      Fin.snoc (α := fun _ => ℝ) (fun j => z.2 j.castSucc) ⟪z.1 (Fin.last (m + 1)), e⟫))
  have hmap : ContDiff ℝ ∞ fun z : MarkedPoint (m + 1) =>
      ((fun j => z.1 j.castSucc, Fin.snoc (α := fun _ => ℝ) (fun j => z.2 j.castSucc)
        ⟪z.1 (Fin.last (m + 1)), e⟫) : (Fin (m + 1) → Point) × (Fin (m + 2) → ℝ)) := by
    refine ContDiff.prodMk (by fun_prop) (contDiff_pi.mpr fun j => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last]
      exact ContDiff.inner ℝ (by fun_prop) contDiff_const
    · simp only [Fin.snoc_castSucc]
      fun_prop
  have hw : JointTest w := by
    refine ⟨(hb.comp (by fun_prop)).mul ((Complex.ofRealCLM.contDiff.comp
      (X.contDiff.comp (by fun_prop))).mul (hu.comp hmap)), ?_⟩
    let g : ℝ × (Point × ((Fin (m + 1) → Point) × (Fin (m + 2) → ℝ))) → MarkedPoint (m + 1) :=
      fun q => (Fin.snoc (α := fun _ => Point) q.2.2.1 q.2.1,
        Fin.snoc (α := fun _ => ℝ) (fun j => q.2.2.2 j.castSucc) q.1)
    have hg : Continuous g := by
      refine (continuous_appendLast.comp (f := fun q : ℝ × (Point × ((Fin (m + 1) → Point) ×
        (Fin (m + 2) → ℝ))) => (q.2.2.1, q.2.1)) (by fun_prop)).prodMk ?_
      exact continuous_appendLast.comp (f := fun q : ℝ × (Point × ((Fin (m + 1) → Point) ×
        (Fin (m + 2) → ℝ))) => ((fun j : Fin (m + 1) => q.2.2.2 j.castSucc), q.1)) (by fun_prop)
    refine HasCompactSupport.intro ((hbc.isCompact.prod
      (X.hasCompactSupport.isCompact.prod hc.isCompact)).image hg) fun z hz => ?_
    by_contra hne
    have h1 := right_ne_zero_of_mul hne
    refine hz ⟨(z.2 (Fin.last (m + 1)), (z.1 (Fin.last (m + 1)), (fun j => z.1 j.castSucc,
      Fin.snoc (α := fun _ => ℝ) (fun j => z.2 j.castSucc) ⟪z.1 (Fin.last (m + 1)), e⟫))),
      ⟨subset_tsupport _ (left_ne_zero_of_mul hne), subset_tsupport _ fun h =>
        left_ne_zero_of_mul h1 (by simp [h]), subset_tsupport _ (right_ne_zero_of_mul h1)⟩, ?_⟩
    simp only [g, Fin.snoc_castSucc]
    exact Prod.ext (Fin.snoc_init_self z.1) (Fin.snoc_init_self z.2)
  obtain ⟨C, hC, h⟩ := delayTransform_decay hw P
  refine ⟨C, hC, fun l x s => ?_⟩
  by_cases hs : |s| ≤ S'
  · have h2 : X (s • e) = 1 := by
      refine X.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
      rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      change |s| ≤ S' + 1
      linarith
    have h3 : ⟪s • e, e⟫ = s := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]
      ring
    let y : Fin (m + 2) → Point := Fin.snoc (α := fun _ => Point) x (s • e)
    have h4 : delayTransform w (Fin.snoc (α := fun _ => ℝ) l 0) y =
        ∫ t : Fin (m + 1) → ℝ, u (x, Fin.snoc (α := fun _ => ℝ) t s) * delayPhase l t := by
      have hθ : Continuous fun t => w (y, t) := hw.1.continuous.comp (Continuous.prodMk_right y)
      have hθc : HasCompactSupport fun t => w (y, t) :=
        HasCompactSupport.intro (hw.2.isCompact.image continuous_snd) fun t ht =>
          image_eq_zero_of_notMem_tsupport fun h5 => ht ⟨_, h5, rfl⟩
      have h5 := integral_phase_snoc hθ hθc l 0
      have h6 := integral_prod_mul (μ := (volume : Measure (Fin (m + 1) → ℝ)))
        (ν := (volume : Measure ℝ))
        (fun t => u (x, Fin.snoc (α := fun _ => ℝ) t s) * delayPhase l t) b
      rw [hb1, mul_one] at h6
      rw [delayTransform, h5, ← h6]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [w, y, Fin.snoc_last, Fin.snoc_castSucc, h2, h3, zero_mul, wave,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, one_mul, mul_one]
      ring
    have h5 := h (Fin.snoc (α := fun _ => ℝ) l 0) y
    rw [h4, Fin.prod_univ_castSucc] at h5
    simpa only [Fin.snoc_castSucc, Fin.snoc_last, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, one_pow, inv_one, mul_one] using h5
  · have h4 (t : Fin (m + 1) → ℝ) : u (x, Fin.snoc (α := fun _ => ℝ) t s) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h5 => hs ?_
      have h6 := hS _ ⟨_, h5, rfl⟩
      simp only [Fin.snoc_last, Real.norm_eq_abs] at h6
      exact h6.trans (le_max_left _ _)
    simp only [h4, zero_mul, integral_zero, norm_zero]
    positivity

/-- A plane wave at a covector different from zero is an oscillation with the length of the covector
as frequency. -/
theorem planeWave_eq_wave {ξ : Point} (h : ξ ≠ 0) (y : Point) :
    planeWave ξ y = wave ‖ξ‖ ⟪‖ξ‖⁻¹ • ξ, y⟫ := by
  have h1 : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr h
  rw [planeWave, wave, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]

/-- The transform of a cutoff times a plane wave. -/
theorem cutoff_transform (χ : Point → ℂ) (ξ η : Point) :
    ∫ y, wave 1 (-⟪η, y⟫) * (χ y * planeWave ξ y) = apertureTransform χ 1 (ξ - η) := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h : wave 1 ⟪ξ - η, y⟫ = wave 1 (-⟪η, y⟫) * planeWave ξ y := by
    simp only [wave, planeWave, ← Complex.exp_add]
    congr 1
    rw [inner_sub_left]
    push_cast
    ring
  beta_reduce
  rw [h]
  ring

/-- The transform of a cutoff is integrable. -/
theorem integrable_cutoff_transform {χ : Point → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : Integrable (apertureTransform χ 1) :=
  (integral_planeWave hχ hc one_pos).1

/-- **The large plateau.** The free half-wave of a plane wave that is cut off outside a large ball
is the moved plane wave, uniformly in all covectors. -/
theorem exists_plateau_bound {χ : Point → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {o : Point} {r₀ S R : ℝ} (hr₀ : 0 ≤ r₀) (hS : 0 ≤ S) (hR : r₀ + S < R)
    (hone : ∀ y, ‖y - o‖ < R → χ y = 1) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ξ y : Point) (s : ℝ), ‖y - o‖ ≤ r₀ → |s| ≤ S →
      ‖freeWave s (fun y => χ y * planeWave ξ y) y - planeWave ξ y * wave 1 (-(‖ξ‖ * s))‖ ≤
        D * ((1 + ‖ξ‖ ^ 2) ^ N)⁻¹ := by
  obtain ⟨D₁, hD₁, h₁⟩ := exists_freeWave_local hχ hc (ε := 1) (Or.inr rfl) (p := o)
    (add_nonneg hr₀ hS) hR hone S (2 * N)
  let c₀ : ℝ := ‖(((2 * Real.pi) ^ finrank ℝ Point : ℝ) : ℂ)⁻¹‖ *
    ∫ η, ‖apertureTransform χ 1 η‖
  have hc₀ : 0 ≤ c₀ := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨(D₁ + c₀ + 1) * 2 ^ N, by positivity, fun ξ y s hy hs => ?_⟩
  rcases le_total 1 ‖ξ‖ with h | h
  · have h0 : ξ ≠ 0 := norm_pos_iff.mp (one_pos.trans_le h)
    have hν : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    have h2 := h₁ (‖ξ‖⁻¹ • ξ) s y 0 hν hs (by
      rw [sub_right_comm]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hν, mul_one]
      exact add_le_add hy hs) ‖ξ‖ h
    have h3 : wave ‖ξ‖ (⟪‖ξ‖⁻¹ • ξ, y⟫ + 0 - s) = planeWave ξ y * wave 1 (-(‖ξ‖ * s)) := by
      rw [planeWave_eq_wave h0]
      simp only [wave, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [add_zero, ← planeWave_eq_wave h0] at h2
    rw [add_zero] at h3
    rw [one_mul, h3] at h2
    refine h2.trans ?_
    have h4 : (1 + ‖ξ‖ ^ 2) ^ N ≤ 2 ^ N * ‖ξ‖ ^ (2 * N) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) N
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ D₁ * (2 ^ N * ‖ξ‖ ^ (2 * N)) := mul_le_mul_of_nonneg_left h4 hD₁
      _ ≤ (D₁ + c₀ + 1) * (2 ^ N * ‖ξ‖ ^ (2 * N)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
      _ = _ := by ring
  · have h5 : ‖freeWave s (fun y => χ y * planeWave ξ y) y‖ ≤ c₀ := by
      rw [freeWave, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [cutoff_transform, norm_mul, norm_wave, one_mul]
      exact integral_sub_left_eq_self (fun η => ‖apertureTransform χ 1 η‖) volume ξ
    have h6 : ‖planeWave ξ y * wave 1 (-(‖ξ‖ * s))‖ = 1 := by
      rw [norm_mul, norm_spaceWave, norm_wave, one_mul]
    refine (norm_sub_le _ _).trans ((add_le_add h5 h6.le).trans ?_)
    have h7 : (1 + ‖ξ‖ ^ 2) ^ N ≤ 2 ^ N :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg ξ]) N
    rw [mul_assoc, ← div_eq_mul_inv]
    refine (by linarith : c₀ + 1 ≤ D₁ + c₀ + 1).trans
      (le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr h7))

end HearingTetrahedra.Wave.RowEvaluation
