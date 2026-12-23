import HearingTetrahedra.Wave.ImageEvaluation.FiberIntegral
import HearingTetrahedra.Wave.RowEvaluation.BandPieceChain
import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-!
# Averages over the translations of a band

The displacements in the gaps of an unfolded glide chain do not change when all marks move by one
vector in the plane of the band. So the chain sees only the average of the weight over these
translations. The reflections of the transverse and the normal coordinate commute with the glide as
well.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ} {G : Point ≃ᵃⁱ[ℝ] Point} {E : OrthonormalBasis (Fin 3) ℝ Point} {p : Point}
  {L : ℝ}

/-- An isometry at a translated point. -/
theorem isometry_add (G : Point ≃ᵃⁱ[ℝ] Point) (x u : Point) :
    G (x + u) = G x + G.linearIsometryEquiv u := by
  have h := G.map_vadd x u
  simp only [vadd_eq_add] at h
  rw [add_comm x u, h, add_comm]

/-- An isometry at a point translated back. -/
theorem isometry_sub (G : Point ≃ᵃⁱ[ℝ] Point) (x u : Point) :
    G (x - u) = G x - G.linearIsometryEquiv u := by
  rw [sub_eq_add_neg, isometry_add, map_neg, ← sub_eq_add_neg]

/-- The translations in the plane of the band depend continuously on the coordinates. -/
theorem continuous_bandShift (E : OrthonormalBasis (Fin 3) ℝ Point) : Continuous (bandShift E) := by
  unfold bandShift
  fun_prop

/-- The coordinates in the plane of the band. -/
def bandCoord (E : OrthonormalBasis (Fin 3) ℝ Point) (p x : Point) : ℝ × ℝ :=
  (⟪x - p, E 0⟫, ⟪x - p, E 1⟫)

/-- The coordinates in the plane are smooth. -/
theorem contDiff_bandCoord (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) :
    ContDiff ℝ ∞ (bandCoord E p) := by
  unfold bandCoord
  exact ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).prodMk
    ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)

/-- The scalar products of the frame. -/
theorem frame_inner (E : OrthonormalBasis (Fin 3) ℝ Point) (i j : Fin 3) :
    ⟪E i, E j⟫ = if i = j then 1 else 0 := by
  simpa using E.inner_eq_ite i j

/-- The coordinates of a translated point. -/
theorem bandCoord_add (E : OrthonormalBasis (Fin 3) ℝ Point) (p x : Point) (v : ℝ × ℝ) :
    bandCoord E p (x + bandShift E v) = bandCoord E p x + v := by
  have h : x + bandShift E v - p = (x - p) + (v.1 • E 0 + v.2 • E 1) := by
    simp only [bandShift]
    abel
  refine Prod.ext ?_ ?_
  · change ⟪x + bandShift E v - p, E 0⟫ = ⟪x - p, E 0⟫ + v.1
    rw [h, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, frame_inner,
      frame_inner]
    simp
  · change ⟪x + bandShift E v - p, E 1⟫ = ⟪x - p, E 1⟫ + v.2
    rw [h, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, frame_inner,
      frame_inner]
    simp

/-- The glide commutes with the translations in the plane. -/
theorem IsGlide.apply_shift (h : IsGlide G E p L) (x : Point) (v : ℝ × ℝ) :
    G (x + bandShift E v) = G x + bandShift E v := by
  rw [isometry_add]
  simp only [bandShift, map_add, map_smul, h.along, h.across]

/-- The displacements in the gaps are invariant under the translations in the plane. -/
theorem IsGlide.gapVector_shift (h : IsGlide G E p L) (x : Fin (m + 1) → Point) (v : ℝ × ℝ)
    (j : Fin (m + 1)) : gapVector (closedMotions m G) (fun j => x j + bandShift E v) j =
      gapVector (closedMotions m G) x j := by
  simp only [gapVector]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [closedMotions_last, h.apply_shift]
    abel
  · rw [closedMotions_castSucc]
    simp

/-- The tuple with all marks moved by a translation in the plane. -/
def shiftTuple (E : OrthonormalBasis (Fin 3) ℝ Point) (x : Fin (m + 1) → Point) (v : ℝ × ℝ) :
    Fin (m + 1) → Point := fun j => x j + bandShift E v

private theorem continuous_shiftTuple (E : OrthonormalBasis (Fin 3) ℝ Point) :
    Continuous fun q : (Fin (m + 1) → Point) × (ℝ × ℝ) => shiftTuple E q.1 q.2 := by
  unfold shiftTuple
  have := continuous_bandShift E
  fun_prop

/-- The integral over the translations of the weight. -/
def shiftIntegral (E : OrthonormalBasis (Fin 3) ℝ Point) (W : MarkedPoint m → ℂ)
    (z : MarkedPoint m) : ℂ := ∫ v : ℝ × ℝ, W (shiftTuple E z.1 v, z.2)

/-- The weight on the pairs of a tuple and a translation, with a cutoff of the coordinates of the
first mark, has compact support. -/
theorem compact_shifted {X : Type*} [TopologicalSpace X] [T2Space X] {a : ℝ × ℝ → ℂ}
    (ha : HasCompactSupport a) {H : (Fin (m + 1) → Point) × X → ℂ} (hH : HasCompactSupport H)
    (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) :
    HasCompactSupport fun q : ((Fin (m + 1) → Point) × X) × (ℝ × ℝ) =>
      a (bandCoord E p (q.1.1 0)) * H (shiftTuple E q.1.1 q.2, q.1.2) := by
  let F : (ℝ × ℝ) × ((Fin (m + 1) → Point) × X) → ((Fin (m + 1) → Point) × X) × (ℝ × ℝ) :=
    fun q => ((shiftTuple E q.2.1 (q.1 - bandCoord E p (q.2.1 0)), q.2.2),
      bandCoord E p (q.2.1 0) - q.1)
  have hF : Continuous F := by
    have h1 := (contDiff_bandCoord E p).continuous
    have h2 : Continuous fun q : (ℝ × ℝ) × ((Fin (m + 1) → Point) × X) =>
        q.1 - bandCoord E p (q.2.1 0) :=
      continuous_fst.sub (h1.comp ((continuous_apply 0).comp (continuous_fst.comp continuous_snd)))
    have h3 : Continuous fun q : (ℝ × ℝ) × ((Fin (m + 1) → Point) × X) =>
        bandCoord E p (q.2.1 0) - q.1 :=
      (h1.comp ((continuous_apply 0).comp (continuous_fst.comp continuous_snd))).sub continuous_fst
    exact (((continuous_shiftTuple E).comp ((continuous_fst.comp continuous_snd).prodMk h2)).prodMk
      (continuous_snd.comp continuous_snd)).prodMk h3
  refine HasCompactSupport.intro ((ha.isCompact.prod hH.isCompact).image hF) fun q hq => ?_
  by_contra hne
  refine hq ⟨(bandCoord E p (q.1.1 0), (shiftTuple E q.1.1 q.2, q.1.2)),
    ⟨subset_tsupport _ (left_ne_zero_of_mul hne), subset_tsupport _ (right_ne_zero_of_mul hne)⟩, ?_⟩
  have h4 : bandCoord E p (shiftTuple E q.1.1 q.2 0) = bandCoord E p (q.1.1 0) + q.2 :=
    bandCoord_add E p _ _
  simp only [F, h4]
  refine Prod.ext (Prod.ext (funext fun j => ?_) rfl) (by simp)
  have h5 : bandShift E (bandCoord E p (q.1.1 0) - (bandCoord E p (q.1.1 0) + q.2)) =
      -bandShift E q.2 := by
    rw [sub_add_cancel_left]
    simp only [bandShift, Prod.fst_neg, Prod.snd_neg, neg_smul]
    abel
  simp only [shiftTuple, h5]
  abel

/-- The averaged weight with a cutoff of the coordinates of the first mark is a joint weight. -/
theorem jointTest_shiftIntegral {a : ℝ × ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    {W : MarkedPoint m → ℂ} (h : JointTest W) (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) :
    JointTest fun z => a (bandCoord E p (z.1 0)) * shiftIntegral E W z := by
  let F : (MarkedPoint m × ℝ) × ℝ → ℂ := fun q => a (bandCoord E p (q.1.1.1 0)) *
    W (shiftTuple E q.1.1.1 (q.1.2, q.2), q.1.1.2)
  have hshift : ContDiff ℝ ∞ fun q : (MarkedPoint m × ℝ) × ℝ =>
      ((shiftTuple E q.1.1.1 (q.1.2, q.2), q.1.1.2) : MarkedPoint m) := by
    refine ContDiff.prodMk (contDiff_pi.mpr fun j => ?_) (by fun_prop)
    simp only [shiftTuple, bandShift]
    fun_prop
  have hF : ContDiff ℝ ∞ F :=
    (ha.comp ((contDiff_bandCoord E p).comp (by fun_prop))).mul (h.1.comp hshift)
  have hFc : HasCompactSupport F :=
    (compact_shifted hac h.2 E p).comp_homeomorph (Homeomorph.prodAssoc (MarkedPoint m) ℝ ℝ)
  have h1 := contDiff_fiberIntegral hF hFc
  have h2 : HasCompactSupport fun q : MarkedPoint m × ℝ => ∫ t, F (q, t) :=
    HasCompactSupport.intro (hFc.isCompact.image continuous_fst) fun q hq => by
      refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
      exact image_eq_zero_of_notMem_tsupport fun h3 => hq ⟨_, h3, rfl⟩
  have h3 := contDiff_fiberIntegral h1 h2
  have h4 : HasCompactSupport fun z : MarkedPoint m => ∫ s, ∫ t, F ((z, s), t) :=
    HasCompactSupport.intro (h2.isCompact.image continuous_fst) fun q hq => by
      refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
      exact image_eq_zero_of_notMem_tsupport (f := fun q : MarkedPoint m × ℝ => ∫ t, F (q, t))
        fun h3 => hq ⟨_, h3, rfl⟩
  have h5 : (fun z : MarkedPoint m => a (bandCoord E p (z.1 0)) * shiftIntegral E W z) =
      fun z => ∫ s, ∫ t, F ((z, s), t) := by
    funext z
    have h6 : Integrable (fun v : ℝ × ℝ => F ((z, v.1), v.2)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      refine Continuous.integrable_of_hasCompactSupport (hF.continuous.comp (by fun_prop)) ?_
      refine HasCompactSupport.intro (hFc.isCompact.image
        (f := fun q : (MarkedPoint m × ℝ) × ℝ => (q.1.2, q.2)) (by fun_prop)) fun v hv => ?_
      exact image_eq_zero_of_notMem_tsupport fun h7 => hv ⟨_, h7, rfl⟩
    rw [shiftIntegral, ← integral_const_mul, Measure.volume_eq_prod, integral_prod _ h6]
  rw [h5]
  exact ⟨h3, h4⟩

/-- **The chain of a glide sees only the average.** -/
theorem IsGlide.freeChain_average (hG : IsGlide G E p L) {a : ℝ × ℝ → ℂ} (ha : Continuous a)
    (hac : HasCompactSupport a) (ha1 : ∫ v, a v = 1) {W : MarkedPoint m → ℂ} (h : JointTest W)
    (k : ℝ) : freeChain (closedMotions m G) W k =
      freeChain (closedMotions m G)
        (fun z => a (bandCoord E p (z.1 0)) * shiftIntegral E W z) k := by
  rw [freeChain_eq_position, freeChain_eq_position]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  let l : Fin (m + 1) → ℝ := fun j => k - ‖ξ j‖
  let P : (Fin (m + 1) → Point) → ℂ := fun x =>
    ∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave (ξ j) (gapVector (closedMotions m G) x j)
  let H : (Fin (m + 1) → Point) → ℂ := fun x => delayTransform W l x
  have hP : Continuous P := by
    refine continuous_finsetProd _ fun j _ => continuous_const.mul ?_
    have := continuous_chainGap (closedMotions m G) j
    unfold planeWave
    fun_prop
  have hPs (x : Fin (m + 1) → Point) (v : ℝ × ℝ) : P (shiftTuple E x v) = P x := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : gapVector (closedMotions m G) (shiftTuple E x v) j =
        gapVector (closedMotions m G) x j := hG.gapVector_shift x v j
    rw [h1]
  have hH : Continuous H := (continuous_delayTransform h).comp (Continuous.prodMk_right l)
  have hHc : HasCompactSupport H := compact_delayTransform h l
  have hac' : Continuous fun x : Fin (m + 1) → Point => a (bandCoord E p (x 0)) :=
    ha.comp ((contDiff_bandCoord E p).continuous.comp (continuous_apply 0))
  -- the delay transform of the averaged weight
  have e1 (x : Fin (m + 1) → Point) :
      delayTransform (fun z => a (bandCoord E p (z.1 0)) * shiftIntegral E W z) l x =
        ∫ v, a (bandCoord E p (x 0)) * H (shiftTuple E x v) := by
    simp only [delayTransform, H, shiftIntegral]
    have h1 : Integrable (fun q : (Fin (m + 1) → ℝ) × (ℝ × ℝ) =>
        a (bandCoord E p (x 0)) * (W (shiftTuple E x q.2, q.1) * delayPhase l q.1))
          (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · refine continuous_const.mul ((h.1.continuous.comp ?_).mul ?_)
        · exact ((continuous_shiftTuple E).comp (continuous_const.prodMk continuous_snd)).prodMk
            continuous_fst
        · exact continuous_delayPhase.comp (continuous_const.prodMk continuous_fst)
      · refine HasCompactSupport.intro ((compact_shifted hac h.2 E p).isCompact.image
          (f := fun q => (q.1.2, q.2)) (by fun_prop)) fun q hq => ?_
        by_contra hne
        refine hq ⟨((x, q.1), q.2), subset_tsupport _ ?_, rfl⟩
        exact mul_ne_zero (left_ne_zero_of_mul hne)
          (left_ne_zero_of_mul (right_ne_zero_of_mul hne))
    calc _ = ∫ s, ∫ v, a (bandCoord E p (x 0)) * (W (shiftTuple E x v, s) * delayPhase l s) := by
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          beta_reduce
          rw [integral_const_mul, integral_mul_const]
          ring
      _ = ∫ v, ∫ s, a (bandCoord E p (x 0)) * (W (shiftTuple E x v, s) * delayPhase l s) :=
          integral_integral_swap h1
      _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun v => ?_)
          exact integral_const_mul _ _
  -- the two orders of integration
  have i1 : Integrable (fun q : (Fin (m + 1) → Point) × (ℝ × ℝ) =>
      P q.1 * (a (bandCoord E p (q.1 0)) * H (shiftTuple E q.1 q.2))) (volume.prod volume) := by
    have hvol : (volume : Measure ((Fin (m + 1) → Point) × (ℝ × ℝ))) = volume.prod volume := rfl
    rw [← hvol]
    have h2 : HasCompactSupport fun q : (Fin (m + 1) → Point) × (ℝ × ℝ) =>
        a (bandCoord E p (q.1 0)) * H (shiftTuple E q.1 q.2) := by
      have h3 : HasCompactSupport fun x : (Fin (m + 1) → Point) × Unit => H x.1 :=
        HasCompactSupport.intro (hHc.isCompact.prod isCompact_univ) fun x hx =>
          image_eq_zero_of_notMem_tsupport fun h4 => hx ⟨h4, mem_univ _⟩
      have h5 := compact_shifted hac h3 E p
      refine HasCompactSupport.intro (h5.isCompact.image (f := fun q => (q.1.1, q.2))
        (by fun_prop)) fun q hq => ?_
      by_contra hne
      exact hq ⟨((q.1, ()), q.2), subset_tsupport _ hne, rfl⟩
    exact ((hP.comp continuous_fst).mul ((hac'.comp continuous_fst).mul
      (hH.comp (continuous_shiftTuple E)))).integrable_of_hasCompactSupport h2.mul_left
  have i2 : Integrable (fun q : (ℝ × ℝ) × (Fin (m + 1) → Point) =>
      P q.2 * (a (bandCoord E p (q.2 0) - q.1) * H q.2)) (volume.prod volume) := by
    have hvol : (volume : Measure ((ℝ × ℝ) × (Fin (m + 1) → Point))) = volume.prod volume := rfl
    rw [← hvol]
    have hc1 : Continuous fun q : (ℝ × ℝ) × (Fin (m + 1) → Point) =>
        bandCoord E p (q.2 0) - q.1 :=
      ((contDiff_bandCoord E p).continuous.comp ((continuous_apply 0).comp continuous_snd)).sub
        continuous_fst
    refine Continuous.integrable_of_hasCompactSupport ((hP.comp continuous_snd).mul
      ((ha.comp hc1).mul (hH.comp continuous_snd))) ?_
    refine HasCompactSupport.intro ((hac.isCompact.prod hHc.isCompact).image
      (f := fun q : (ℝ × ℝ) × (Fin (m + 1) → Point) => (bandCoord E p (q.2 0) - q.1, q.2))
      (hc1.prodMk continuous_snd)) fun q hq => ?_
    by_contra hne
    have h6 := right_ne_zero_of_mul hne
    exact hq ⟨(bandCoord E p (q.2 0) - q.1, q.2), ⟨subset_tsupport _ (left_ne_zero_of_mul h6),
      subset_tsupport _ (right_ne_zero_of_mul h6)⟩, by simp⟩
  have hinv : (volume : Measure (Fin (m + 1) → Point)).IsAddHaarMeasure := isAddHaarMeasure_tuples m
  symm
  calc chainPosition (closedMotions m G)
        (fun z => a (bandCoord E p (z.1 0)) * shiftIntegral E W z) k ξ
      = ∫ x, ∫ v, P x * (a (bandCoord E p (x 0)) * H (shiftTuple E x v)) := by
        simp only [chainPosition]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change P x * delayTransform _ l x = _
        rw [e1, ← integral_const_mul]
    _ = ∫ v, ∫ x, P x * (a (bandCoord E p (x 0)) * H (shiftTuple E x v)) :=
        integral_integral_swap i1
    _ = ∫ v, ∫ x, P x * (a (bandCoord E p (x 0) - v) * H x) := by
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        beta_reduce
        rw [← integral_add_right_eq_self (fun x : Fin (m + 1) → Point =>
          P x * (a (bandCoord E p (x 0) - v) * H x)) (fun _ => bandShift E v)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have h7 : (x + fun _ => bandShift E v) = shiftTuple E x v := rfl
        have h8 : bandCoord E p (shiftTuple E x v 0) - v = bandCoord E p (x 0) := by
          rw [shiftTuple, bandCoord_add, add_sub_cancel_right]
        beta_reduce
        rw [h7, hPs, h8]
    _ = ∫ x, ∫ v, P x * (a (bandCoord E p (x 0) - v) * H x) := integral_integral_swap i2
    _ = chainPosition (closedMotions m G) W k ξ := by
        simp only [chainPosition]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        beta_reduce
        rw [integral_const_mul, integral_mul_const,
          integral_sub_left_eq_self (fun v => a v) volume (bandCoord E p (x 0)), ha1, one_mul]

/-- The reflection of one coordinate as an isometry. -/
def bandMirrorIso (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (i : Fin 3) :
    Point ≃ᵃⁱ[ℝ] Point :=
  ((AffineIsometryEquiv.vaddConst ℝ p).symm.trans
    ((ℝ ∙ E i)ᗮ.reflection).toAffineIsometryEquiv).trans (AffineIsometryEquiv.vaddConst ℝ p)

/-- The reflection of one coordinate. -/
theorem bandMirrorIso_apply (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (i : Fin 3)
    (x : Point) : bandMirrorIso E p i x = bandMirror E p i x := by
  change (ℝ ∙ E i)ᗮ.reflection (x - p) + p = _
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, bandMirror]
  rw [real_inner_comm, E.norm_eq_one]
  simp only [Real.ringHom_apply, one_pow, div_one, two_smul, two_mul, add_smul]
  abel

/-- The glide commutes with the reflection of a coordinate that it keeps or reverses. -/
theorem IsGlide.apply_mirror (h : IsGlide G E p L) {i : Fin 3} (hi : i ≠ 0) {σ : ℝ}
    (hσ : σ * σ = 1) (hE : G.linearIsometryEquiv (E i) = σ • E i) (x : Point) :
    G (bandMirror E p i x) = bandMirror E p i (G x) := by
  have h1 : G x = G p + G.linearIsometryEquiv (x - p) := by
    rw [← isometry_add, add_sub_cancel]
  have h4 : E i = σ • G.linearIsometryEquiv (E i) := by
    rw [hE, smul_smul, hσ, one_smul]
  have h2 : ⟪G x - p, E i⟫ = σ * ⟪x - p, E i⟫ := by
    have h3 : G x - p = L • E 0 + G.linearIsometryEquiv (x - p) := by
      rw [h1, h.base]
      abel
    rw [h3, inner_add_left, real_inner_smul_left, frame_inner, if_neg hi.symm, mul_zero, zero_add]
    conv_lhs => rw [h4]
    rw [real_inner_smul_right, G.linearIsometryEquiv.inner_map_map]
  simp only [bandMirror, h2]
  rw [isometry_sub, map_smul, hE, smul_smul]
  congr 2
  ring

/-- The average with a reflection is a joint weight with the same chain. -/
theorem mirrorAverage_facts {W : MarkedPoint m → ℂ} (h : JointTest W)
    (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (i : Fin 3) :
    JointTest (mirrorAverage E p i W) ∧ ∀ (G : Point ≃ᵃⁱ[ℝ] Point),
      (∀ x, G (bandMirror E p i x) = bandMirror E p i (G x)) → ∀ k,
        freeChain (closedMotions m G) W k =
          freeChain (closedMotions m G) (mirrorAverage E p i W) k := by
  let W₁ : MarkedPoint m → ℂ := fun z => W (fun j => bandMirror E p i (z.1 j), z.2)
  have hW₁ : JointTest W₁ := by
    simpa only [bandMirrorIso_apply] using jointTest_move h fun _ => bandMirrorIso E p i
  have hS : JointTest (mirrorAverage E p i W) := jointTest_const_mul _ (jointTest_add h hW₁)
  refine ⟨hS, fun G hG k => ?_⟩
  have h1 : freeChain (closedMotions m G) W k = freeChain (closedMotions m G) W₁ k := by
    have h2 := freeChain_move (M := closedMotions m G) (M' := closedMotions m G)
      (C := fun _ => bandMirrorIso E p i) (fun j x => by
        simp only [bandMirrorIso_apply]
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [closedMotions_last]
          exact hG x
        · rw [closedMotions_castSucc]
          rfl) W k
    simpa only [bandMirrorIso_apply] using h2
  have h3 : freeChain (closedMotions m G) (mirrorAverage E p i W) k =
      (1 / 2 : ℂ) * (freeChain (closedMotions m G) W k + freeChain (closedMotions m G) W₁ k) := by
    rw [← freeChain_add _ h hW₁, ← freeChain_const_mul]
    rfl
  rw [h3, ← h1]
  ring

/-- The average over the translations and the reflections is the average over the translations of a
weight with the same chain. -/
theorem exists_shiftIntegral (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point)
    {W : MarkedPoint m → ℂ} (h : JointTest W) : ∃ S : MarkedPoint m → ℂ, JointTest S ∧
      (∀ z, shiftIntegral E S z = bandAverage E p W z) ∧
        ∀ (G : Point ≃ᵃⁱ[ℝ] Point) (L : ℝ), IsGlide G E p L → ∀ k,
          freeChain (closedMotions m G) W k = freeChain (closedMotions m G) S k := by
  obtain ⟨h1, h2⟩ := mirrorAverage_facts h E p 2
  obtain ⟨h3, h4⟩ := mirrorAverage_facts h1 E p 1
  refine ⟨_, h3, fun z => rfl, fun G L hG k => ?_⟩
  rw [h2 G (hG.apply_mirror (σ := -1) (by decide) (by norm_num)
      (by rw [hG.normal, neg_one_smul])) k,
    h4 G (hG.apply_mirror (σ := 1) (by decide) (by norm_num) (by rw [hG.across, one_smul])) k]

/-- **The chain of a glide sees only the average over translations and reflections.** -/
theorem IsGlide.freeChain_bandAverage (hG : IsGlide G E p L) {a : ℝ × ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (ha1 : ∫ v, a v = 1)
    {W : MarkedPoint m → ℂ} (h : JointTest W) :
    JointTest (fun z => a (bandCoord E p (z.1 0)) * bandAverage E p W z) ∧
      ∀ k, freeChain (closedMotions m G) W k = freeChain (closedMotions m G)
        (fun z => a (bandCoord E p (z.1 0)) * bandAverage E p W z) k := by
  obtain ⟨S, hS, h3, h1⟩ := exists_shiftIntegral E p h
  have h5 := hG.freeChain_average ha.continuous hac ha1 hS
  have h6 := jointTest_shiftIntegral ha hac hS E p
  simp only [h3] at h5 h6
  exact ⟨h6, fun k => (h1 G L hG k).trans (h5 k)⟩

/-- The average does not change when all marks move by one translation in the plane. -/
theorem bandAverage_shift (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point)
    {W : MarkedPoint m → ℂ} (h : JointTest W) (z : MarkedPoint m) (v : ℝ × ℝ) :
    bandAverage E p W (shiftTuple E z.1 v, z.2) = bandAverage E p W z := by
  obtain ⟨S, _, h3, _⟩ := exists_shiftIntegral E p h
  rw [← h3, ← h3, shiftIntegral, shiftIntegral,
    ← integral_add_left_eq_self (fun u : ℝ × ℝ => S (shiftTuple E z.1 u, z.2)) v]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have h4 : shiftTuple E (shiftTuple E z.1 v) u = shiftTuple E z.1 (v + u) := by
    funext j
    simp only [shiftTuple, bandShift, Prod.fst_add, Prod.snd_add, add_smul]
    abel
  beta_reduce
  rw [h4]

end HearingTetrahedra.Wave.RowEvaluation
