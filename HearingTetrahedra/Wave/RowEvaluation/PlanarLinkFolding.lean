import HearingTetrahedra.Wave.PeriodicTrace.ChainTrace

/-!
# Folding a chain along a ray in a face

The chain of the models of a chamber along a ray in one of its faces is half of the chain of the
doubled models, with the odd extension in the first gap only. The factor one half occurs once,
for the whole chain.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ}

/-- A family of modes minus its reflection by an isometry. -/
def mirrorDifference (F : GapModes) (S : Point ≃ᵃⁱ[ℝ] Point) : GapModes where
  measure := F.measure
  sigmaFinite := F.sigmaFinite
  mode a x := F.mode a x - F.mode a (S x)
  frequency := F.frequency
  measurable_mode := by
    have h : Measurable fun q : ModeIndex × Point => (q.1, S q.2) :=
      measurable_fst.prodMk (S.continuous.measurable.comp measurable_snd)
    exact F.measurable_mode.sub (F.measurable_mode.comp h)
  measurable_frequency := F.measurable_frequency
  frequency_nonneg := F.frequency_nonneg

/-- An isometry preserves the volume and is a measurable embedding. -/
private theorem isometry_preserves (S : Point ≃ᵃⁱ[ℝ] Point) :
    MeasurePreserving S ∧ MeasurableEmbedding S := by
  refine ⟨?_, S.toHomeomorph.measurableEmbedding⟩
  have h : (S : Point → Point) = fun x => S 0 + S.linearIsometryEquiv x := by
    funext x
    have := S.map_vadd 0 x
    simpa [vadd_eq_add, add_comm] using this
  rw [h]
  exact (measurePreserving_add_left volume (S 0)).comp S.linearIsometryEquiv.measurePreserving

/-- The mirror difference of a regular family is regular. -/
theorem mirrorDifference_regular {F : GapModes} (h : F.Regular) (S : Point ≃ᵃⁱ[ℝ] Point) :
    (mirrorDifference F S).Regular := by
  obtain ⟨hS, hE⟩ := isometry_preserves S
  have hball (R : ℝ) : Metric.closedBall (0 : Point) R ⊆
      S ⁻¹' Metric.closedBall 0 (R + ‖S 0‖) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_preimage, mem_closedBall_zero_iff]
    have h1 : dist (S x) (S 0) = ‖x‖ := by rw [S.dist_map, dist_zero_right]
    have h2 := norm_le_norm_add_norm_sub' (S x) (S 0)
    rw [← dist_eq_norm, h1] at h2
    linarith
  have hpre (a : ModeIndex) (R : ℝ) : IntegrableOn (fun x => ‖F.mode a (S x)‖ ^ 2)
      (S ⁻¹' Metric.closedBall 0 (R + ‖S 0‖)) :=
    (hS.integrableOn_comp_preimage hE).mpr (h.local_sq a (R + ‖S 0‖))
  have hsq (a : ModeIndex) (R : ℝ) :
      IntegrableOn (fun x => ‖F.mode a (S x)‖ ^ 2) (Metric.closedBall 0 R) :=
    (hpre a R).mono_set (hball R)
  have hmeas (a : ModeIndex) : Measurable (F.mode a) := F.measurable_apply a
  have hbound (a : ModeIndex) (x : Point) : ‖(mirrorDifference F S).mode a x‖ ^ 2 ≤
      2 * (‖F.mode a x‖ ^ 2 + ‖F.mode a (S x)‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le
  have hint (a : ModeIndex) (R : ℝ) : IntegrableOn
      (fun x => ‖(mirrorDifference F S).mode a x‖ ^ 2) (Metric.closedBall 0 R) := by
    refine (((h.local_sq a R).add (hsq a R)).const_mul 2).mono'
      (((mirrorDifference F S).measurable_apply a).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound a x
  have hmass (R : ℝ) (a : ModeIndex) : (mirrorDifference F S).mass R a ≤
      2 * F.mass R a + 2 * F.mass (R + ‖S 0‖) a := by
    have h1 : ∫ x in Metric.closedBall (0 : Point) R, ‖F.mode a (S x)‖ ^ 2 ≤
        F.mass (R + ‖S 0‖) a := by
      refine (setIntegral_mono_set (hpre a R) (ae_of_all _ fun x => sq_nonneg _)
        (hball R).eventuallyLE).trans_eq ?_
      exact hS.setIntegral_preimage_emb hE (fun x => ‖F.mode a x‖ ^ 2) _
    have h2 := integral_mono (hint a R) (((h.local_sq a R).add (hsq a R)).const_mul 2) (hbound a)
    simp only [Pi.add_apply] at h2
    rw [integral_const_mul, integral_add (h.local_sq a R) (hsq a R)] at h2
    unfold GapModes.mass at h1 ⊢
    linarith
  refine ⟨hint, fun R => ?_, fun u hu hs => ?_⟩
  · have hm : Measurable ((mirrorDifference F S).mass R) :=
      (StronglyMeasurable.integral_prod_right
        (f := fun a x => ‖(mirrorDifference F S).mode a x‖ ^ 2)
        ((mirrorDifference F S).measurable_mode.norm.pow_const 2).stronglyMeasurable).measurable
    refine (((h.trace R).const_mul 2).add ((h.trace (R + ‖S 0‖)).const_mul 2)).mono'
      (hm.mul (((F.measurable_frequency.pow_const 2).const_add 1).pow_const 3).inv
        ).aestronglyMeasurable (ae_of_all _ fun a => ?_)
    have h0 : (0 : ℝ) ≤ ((1 + F.frequency a ^ 2) ^ 3)⁻¹ := by positivity
    change ‖(mirrorDifference F S).mass R a * ((1 + F.frequency a ^ 2) ^ 3)⁻¹‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg ((mirrorDifference F S).mass_nonneg R a) h0)]
    refine (mul_le_mul_of_nonneg_right (hmass R a) h0).trans_eq ?_
    simp only [Pi.add_apply]
    ring
  obtain ⟨R, hR⟩ := hs
  have hS' := isometry_preserves S.symm
  have hu' : MemLp (fun y => u (S.symm y)) 2 volume := hu.comp_measurePreserving hS'.1
  have hR' : support (fun y => u (S.symm y)) ⊆ Metric.closedBall 0 (R + ‖S 0‖) := fun y hy => by
    have h1 := hball R (hR hy)
    rwa [mem_preimage, S.apply_symm_apply] at h1
  have hprod (a : ModeIndex) (v : Point → ℂ) (hv : MemLp v 2 volume) (r : ℝ)
      (hvs : support v ⊆ Metric.closedBall 0 r) :
      Integrable fun y => conj (F.mode a y) * v y := by
    have h1 : MemLp ((Metric.closedBall (0 : Point) r).indicator
        fun y => conj (F.mode a y)) 2 volume := by
      rw [memLp_indicator_iff_restrict measurableSet_closedBall]
      exact (h.memLp a r).star
    refine (h1.integrable_mul hv).congr (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ Metric.closedBall (0 : Point) r
    · simp [hy]
    · have : v y = 0 := by
        by_contra h0
        exact hy (hvs h0)
      simp [this]
  have hcoef (a : ModeIndex) : ∫ y, conj ((mirrorDifference F S).mode a y) * u y =
      (∫ y, conj (F.mode a y) * u y) - ∫ y, conj (F.mode a y) * u (S.symm y) := by
    have i1 := hprod a u hu R hR
    have i2 := (hS.integrable_comp_emb hE).mpr (hprod a _ hu' _ hR')
    have e := hS.integral_comp hE (fun y => conj (F.mode a y) * u (S.symm y))
    simp only [comp_def, S.symm_apply_apply] at i2 e
    rw [← e]
    refine Eq.trans ?_ (integral_sub i1 i2)
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change conj (F.mode a y - F.mode a (S y)) * u y = _
    rw [map_sub, sub_mul]
  have b1 := h.bessel u hu ⟨R, hR⟩
  have b2 := h.bessel _ hu' ⟨_, hR'⟩
  have hm : AEStronglyMeasurable
      (fun a => ‖∫ y, conj ((mirrorDifference F S).mode a y) * u y‖ ^ 2)
      (mirrorDifference F S).measure := by
    have h1 : AEStronglyMeasurable
        (fun q : ModeIndex × Point => conj ((mirrorDifference F S).mode q.1 q.2) * u q.2)
        ((mirrorDifference F S).measure.prod volume) :=
      (Complex.continuous_conj.measurable.comp
        (mirrorDifference F S).measurable_mode).aestronglyMeasurable.mul
        hu.aestronglyMeasurable.comp_snd
    exact h1.integral_prod_right'.norm.pow 2
  refine ((b1.add b2).const_mul 2).mono' hm (ae_of_all _ fun a => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), hcoef]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le

/-- The reflection of one position. -/
private def reflectAt (S : Point ≃ᵃⁱ[ℝ] Point) (i : Fin (m + 1)) (x : Fin (m + 1) → Point) :
    Fin (m + 1) → Point := Function.update x i (S (x i))

/-- The reflection of one position preserves the volume. -/
private theorem reflectAt_preserves (S : Point ≃ᵃⁱ[ℝ] Point) (i : Fin (m + 1)) :
    MeasurePreserving (reflectAt S i) ∧ MeasurableEmbedding (reflectAt S i) := by
  let e : (Fin (m + 1) → Point) ≃ᵐ (Fin (m + 1) → Point) :=
    MeasurableEquiv.piCongrRight fun j =>
      if j = i then S.toHomeomorph.toMeasurableEquiv else MeasurableEquiv.refl Point
  have he : (e : (Fin (m + 1) → Point) → Fin (m + 1) → Point) = reflectAt S i := by
    funext x j
    by_cases hj : j = i
    · subst hj
      simp [e, reflectAt, MeasurableEquiv.piCongrRight]
    · simp [e, reflectAt, MeasurableEquiv.piCongrRight, hj]
  have hp : MeasurePreserving (fun x : Fin (m + 1) → Point => fun j =>
      (if j = i then (S : Point → Point) else id) (x j)) := by
    refine volume_preserving_pi fun j => ?_
    split_ifs
    · exact (isometry_preserves S).1
    · exact MeasurePreserving.id _
  have h2 : reflectAt S i = fun x : Fin (m + 1) → Point => fun j =>
      (if j = i then (S : Point → Point) else id) (x j) := by
    funext x j
    by_cases hj : j = i
    · subst hj
      simp [reflectAt]
    · simp [reflectAt, hj]
  exact ⟨h2 ▸ hp, he ▸ e.measurableEmbedding⟩

/-- An integral of a function that is even in each position, over positions on one side of a
face, is a power of one half of the whole integral. -/
private theorem integral_side {S : Point ≃ᵃⁱ[ℝ] Point} {H : Set Point} (hH : MeasurableSet H)
    (hside : ∀ᵐ y : Point, S y ∈ H ↔ y ∉ H) {f : (Fin (m + 1) → Point) → ℂ}
    (hf : Integrable f) (heven : ∀ i x, f (reflectAt S i x) = f x)
    (J : Finset (Fin (m + 1))) :
    ∫ x, {x : Fin (m + 1) → Point | ∀ j ∈ J, x j ∈ H}.indicator f x =
      (1 / 2) ^ J.card * ∫ x, f x := by
  have hC (I : Finset (Fin (m + 1))) :
      MeasurableSet {x : Fin (m + 1) → Point | ∀ j ∈ I, x j ∈ H} := by
    simp only [Set.ofPred_forall]
    exact I.measurableSet_biInter fun j _ => measurable_pi_apply j hH
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    set C : Set (Fin (m + 1) → Point) := {x | ∀ j ∈ J, x j ∈ H}
    set D : Set (Fin (m + 1) → Point) := {x | ∀ j ∈ insert i J, x j ∈ H} with hD
    have hDm : MeasurableSet D := hC _
    have hsplit : ∀ x, C.indicator f x = D.indicator f x + (C \ D).indicator f x := by
      intro x
      have hsub : D ⊆ C := fun y hy j hj => hy j (Finset.mem_insert_of_mem hj)
      have h1 := Set.indicator_union_of_disjoint (s := D) (t := C \ D) disjoint_sdiff_right f
      rw [union_sdiff_cancel hsub] at h1
      exact congrFun h1 x
    obtain ⟨hp, hemb⟩ := reflectAt_preserves S i
    have hrefl : ∫ x, (C \ D).indicator f x = ∫ x, D.indicator f x := by
      rw [← hp.integral_comp hemb ((C \ D).indicator f)]
      refine integral_congr_ae ?_
      have h1 : ∀ᵐ x : Fin (m + 1) → Point, S (x i) ∈ H ↔ x i ∉ H :=
        (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (m + 1) => (volume : Measure Point))
          (i := i)).eventually hside
      filter_upwards [h1] with x hx
      have hC' : reflectAt S i x ∈ C ↔ x ∈ C := by
        have h2 (j : Fin (m + 1)) (hj : j ∈ J) : reflectAt S i x j = x j :=
          update_of_ne (fun h : j = i => hi (by rw [← h]; exact hj)) _ _
        exact forall₂_congr fun j hj => by rw [h2 j hj]
      have hDC (y : Fin (m + 1) → Point) : y ∈ D ↔ y i ∈ H ∧ y ∈ C := Finset.forall_mem_insert ..
      have hi' : reflectAt S i x i = S (x i) := update_self ..
      have hiff : reflectAt S i x ∈ C \ D ↔ x ∈ D := by
        rw [Set.mem_sdiff, hDC, hDC, hC', hi', hx]
        tauto
      by_cases hxD : x ∈ D
      · rw [indicator_of_mem (hiff.mpr hxD), indicator_of_mem hxD, heven]
      · rw [indicator_of_notMem (mt hiff.mp hxD), indicator_of_notMem hxD]
    have hsum : ∫ x, C.indicator f x = (∫ x, D.indicator f x) + ∫ x, (C \ D).indicator f x := by
      simp only [hsplit]
      exact integral_add (hf.indicator hDm) (hf.indicator ((hC J).diff hDm))
    rw [hrefl, ih] at hsum
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    linear_combination (-1 / 2 : ℂ) * hsum

/-- The chain kernel times the transform of the weight is integrable over the positions. -/
private theorem integrable_chain {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {w : MarkedPoint m → ℂ} (hw : JointTest w) (l : Fin (m + 1) → ℝ)
    (n : Fin (m + 1) → ModeIndex) :
    Integrable fun x => chainKernel F n x * delayTransform w l x := by
  obtain ⟨R, -, hR⟩ := hw.exists_box
  obtain ⟨C, -, hb⟩ := delayTransform_decay hw 0
  have h1 : IntegrableOn (fun x => chainKernel F n x * delayTransform w l x)
      (positionBox m R) := by
    refine (integrableOn_chainKernel hF n R).mul_bdd (c := C * ∏ j : Fin (m + 1),
      ((1 + l j ^ 2) ^ 0)⁻¹) ?_ (ae_of_all _ (hb l))
    exact ((continuous_delayTransform hw).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  refine h1.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  rw [delayTransform_eq_zero hR l hx, mul_zero]

/-- The families with the mirror difference in the gaps strictly between zero and `q`. -/
private def mixed (F : Fin (m + 1) → GapModes) (S : Point ≃ᵃⁱ[ℝ] Point) (q : ℕ) :
    Fin (m + 1) → GapModes :=
  fun i => if 0 < i.val ∧ i.val < q then mirrorDifference (F i) S else F i

/-- **The folding identity.** The chain of the true models along a ray in a face is half of the
chain of the doubled models, the first of which is odd. The reflection `S` fixes the face, `H`
is the side of the chamber, `σ j` moves the reflection to the indices, and the weight is
invariant under the reflection of each single position. -/
theorem chainTrace_fold {F T : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {S : Point ≃ᵃⁱ[ℝ] Point} (hSS : ∀ x, S (S x) = x) {H : Set Point} (hH : MeasurableSet H)
    (hside : ∀ᵐ y : Point, S y ∈ H ↔ y ∉ H)
    (hodd : ∀ a x, (F 0).mode a (S x) = -(F 0).mode a x)
    (σ : Fin (m + 1) → ModeIndex ≃ᵐ ModeIndex)
    (hσ : ∀ j, j ≠ 0 → MeasurePreserving (σ j) (F j).measure (F j).measure)
    (hfreq : ∀ j, j ≠ 0 → ∀ a, (F j).frequency (σ j a) = (F j).frequency a)
    (hmode : ∀ j, j ≠ 0 → ∀ a x, (F j).mode (σ j a) x = (F j).mode a (S x))
    (hTm : ∀ j, (T j).measure = (F j).measure)
    (hTf : ∀ j, (T j).frequency = (F j).frequency)
    (hT0 : ∀ a x, (T 0).mode a x = H.indicator ((F 0).mode a) x)
    (hT : ∀ j, j ≠ 0 → ∀ a x, (T j).mode a x = H.indicator
      (fun y => ((Real.sqrt 2)⁻¹ : ℂ) * ((F j).mode a y - (F j).mode a (S y))) x)
    {w : MarkedPoint m → ℂ} (hw : JointTest w)
    (hinv : ∀ i x s, w (Function.update x i (S (x i)), s) = w (x, s)) (k : ℝ) :
    chainTrace T w k = (1 / 2) * chainTrace F w k := by
  let l : (Fin (m + 1) → ModeIndex) → Fin (m + 1) → ℝ := signedFrequency F ∅ k
  let I : (Fin (m + 1) → GapModes) → (Fin (m + 1) → ModeIndex) → ℂ := fun G n =>
    ∫ x, chainKernel G n x * delayTransform w (l n) x
  have hW (n : Fin (m + 1) → ModeIndex) (i : Fin (m + 1)) (x : Fin (m + 1) → Point) :
      delayTransform w (l n) (reflectAt S i x) = delayTransform w (l n) x := by
    unfold delayTransform reflectAt
    simp only [hinv]
  have hreg (q : ℕ) (j : Fin (m + 1)) : (mixed F S q j).Regular := by
    unfold mixed
    split_ifs
    · exact mirrorDifference_regular (hF j) S
    · exact hF j
  have hmm (q : ℕ) : chainMeasure (mixed F S q) = chainMeasure F := by
    unfold chainMeasure
    congr 1
    funext j
    unfold mixed
    split_ifs <;> rfl
  have hml (q : ℕ) : signedFrequency (mixed F S q) ∅ k = l := by
    funext n j
    unfold l signedFrequency mixed
    split_ifs <;> rfl
  have htrace (q : ℕ) : chainTrace (mixed F S q) w k =
      (1 / (2 * Real.pi) : ℂ) * ∫ n, I (mixed F S q) n ∂chainMeasure F := by
    unfold chainTrace signedTrace chainMode
    rw [hmm, hml, integral_const_mul]
  have hI (q : ℕ) : Integrable (I (mixed F S q)) (chainMeasure F) := by
    have h1 := integrable_chainMode (hreg q) hw ∅ k
    rw [hmm, hml] at h1
    unfold chainMode at h1
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by
      have := Real.pi_ne_zero
      exact one_div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr this)))) _).mp h1
  have hone : mixed F S 1 = F := by
    funext i
    exact if_neg (by omega)
  -- one more gap with the mirror difference gives a factor four
  have hstep (p : Fin (m + 1)) (hp : p ≠ 0) :
      ∫ n, I (mixed F S (p.val + 1)) n ∂chainMeasure F =
        4 * ∫ n, I (mixed F S p.val) n ∂chainMeasure F := by
    have hp0 : 0 < p.val := Nat.pos_of_ne_zero fun h => hp (Fin.ext h)
    have hm : m ≠ 0 := fun h => by
      have := p.isLt
      omega
    have h1m : (1 : Fin (m + 1)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hsucc : p + 1 ≠ p := fun h => h1m (by simpa using h)
    have hpred : p - 1 ≠ p := fun h => h1m (by simpa [sub_eq_self] using h)
    set d := (F p).mode with hd
    let o : ModeIndex → Point → ℂ := fun a x => d a x - d a (S x)
    have hdσ (a : ModeIndex) (x : Point) : d (σ p a) x = d a (S x) := hmode p hp a x
    have hoσ (a : ModeIndex) (x : Point) : o (σ p a) x = -o a x := by
      simp only [o, hdσ, hSS, neg_sub]
    let τ : (Fin (m + 1) → ModeIndex) ≃ᵐ (Fin (m + 1) → ModeIndex) :=
      MeasurableEquiv.piCongrRight fun j => if j = p then σ p else MeasurableEquiv.refl _
    have hτp (n : Fin (m + 1) → ModeIndex) : τ n p = σ p (n p) := by
      simp [τ, MeasurableEquiv.piCongrRight]
    have hτj (n : Fin (m + 1) → ModeIndex) (j : Fin (m + 1)) (hj : j ≠ p) : τ n j = n j := by
      simp [τ, MeasurableEquiv.piCongrRight, hj]
    have hτ : MeasurePreserving τ (chainMeasure F) (chainMeasure F) := by
      have h1 : (τ : (Fin (m + 1) → ModeIndex) → Fin (m + 1) → ModeIndex) =
          fun n j => (if j = p then (σ p : ModeIndex → ModeIndex) else id) (n j) := by
        funext n j
        by_cases hj : j = p
        · subst hj
          simp [hτp]
        · simp [hτj n j hj, hj]
      rw [h1]
      refine measurePreserving_pi _ _ fun j => ?_
      split_ifs with hj
      · subst hj
        exact hσ j hp
      · exact MeasurePreserving.id _
    have hlτ (n : Fin (m + 1) → ModeIndex) : l (τ n) = l n := by
      funext j
      simp only [l, signedFrequency, Finset.notMem_empty, if_false]
      by_cases hj : j = p
      · subst hj
        rw [hτp, hfreq j hp]
      · rw [hτj n j hj]
    let A : (Fin (m + 1) → ModeIndex) → (Fin (m + 1) → Point) → ℂ := fun n x =>
      ∏ j ∈ Finset.univ.erase p, (mixed F S p.val j).mode (n j) (x (j + 1)) *
        conj ((mixed F S p.val j).mode (n j) (x j))
    let Φ : (Fin (m + 1) → ModeIndex) → ℂ := fun n =>
      ∫ x, A n x * (d (n p) (x (p + 1)) * conj (o (n p) (x p))) * delayTransform w (l n) x
    have hsplit (G : Fin (m + 1) → GapModes) (n : Fin (m + 1) → ModeIndex)
        (x : Fin (m + 1) → Point) (hG : ∀ j, j ≠ p → G j = mixed F S p.val j) :
        chainKernel G n x = A n x * ((G p).mode (n p) (x (p + 1)) *
          conj ((G p).mode (n p) (x p))) := by
      unfold chainKernel
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p)]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [hG j (Finset.ne_of_mem_erase hj)]
    have hAτ (n : Fin (m + 1) → ModeIndex) (x : Fin (m + 1) → Point) : A (τ n) x = A n x :=
      Finset.prod_congr rfl fun j hj => by rw [hτj n j (Finset.ne_of_mem_erase hj)]
    have hsame (j : Fin (m + 1)) (hj : j ≠ p) :
        mixed F S (p.val + 1) j = mixed F S p.val j := by
      have : j.val ≠ p.val := fun h => hj (Fin.ext h)
      unfold mixed
      exact if_congr (by omega) rfl rfl
    have hG1 : mixed F S (p.val + 1) p = mirrorDifference (F p) S :=
      if_pos ⟨hp0, Nat.lt_succ_self _⟩
    have hG0 : mixed F S p.val p = F p := if_neg (by omega)
    have hprev (a : ModeIndex) (x : Point) : (mixed F S p.val (p - 1)).mode a (S x) =
        -(mixed F S p.val (p - 1)).mode a x := by
      have hv : (p - 1).val = p.val - 1 := Fin.val_sub_one_of_ne_zero hp
      unfold mixed
      split_ifs with h
      · change (F (p - 1)).mode a (S x) - (F (p - 1)).mode a (S (S x)) =
          -((F (p - 1)).mode a x - (F (p - 1)).mode a (S x))
        rw [hSS, neg_sub]
      · have h0 : p - 1 = 0 := by
          refine Fin.ext ?_
          rw [Fin.val_zero]
          omega
        rw [h0]
        exact hodd a x
    have hAodd (n : Fin (m + 1) → ModeIndex) (x : Fin (m + 1) → Point) :
        A n (reflectAt S p x) = -A n x := by
      have hmem : p - 1 ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpred, Finset.mem_univ _⟩
      have hx (j : Fin (m + 1)) (hj : j ≠ p) : reflectAt S p x j = x j := update_of_ne hj _ _
      have hself : reflectAt S p x p = S (x p) := update_self ..
      simp only [A]
      rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem, ← neg_mul]
      congr 1
      · rw [sub_add_cancel, hself, hx _ hpred, hprev, neg_mul]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hj1 : j ≠ p - 1 := Finset.ne_of_mem_erase hj
        have hj2 : j ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        have hj3 : j + 1 ≠ p := fun h => hj1 (eq_sub_of_add_eq h)
        rw [hx _ hj2, hx _ hj3]
    have hK (n : Fin (m + 1) → ModeIndex) : Integrable fun x =>
        chainKernel (mixed F S p.val) n x * delayTransform w (l n) x :=
      integrable_chain (hreg _) hw _ _
    have hΦ (n : Fin (m + 1) → ModeIndex) : Φ n = 2 * I (mixed F S p.val) n := by
      obtain ⟨hr, hemb⟩ := reflectAt_preserves S p
      have hker (x : Fin (m + 1) → Point) : chainKernel (mixed F S p.val) n x =
          A n x * (d (n p) (x (p + 1)) * conj (d (n p) (x p))) := by
        rw [hsplit _ n x fun _ _ => rfl, hG0]
      let g : (Fin (m + 1) → Point) → ℂ := fun x =>
        A n x * (d (n p) (x (p + 1)) * conj (d (n p) (S (x p)))) * delayTransform w (l n) x
      have hg (x : Fin (m + 1) → Point) : g (reflectAt S p x) =
          -(chainKernel (mixed F S p.val) n x * delayTransform w (l n) x) := by
        have h1 : reflectAt S p x (p + 1) = x (p + 1) := update_of_ne hsucc _ _
        have h2 : reflectAt S p x p = S (x p) := update_self ..
        simp only [g]
        rw [hAodd, hW, h1, h2, hSS, hker]
        ring
      have hgi : Integrable g := by
        refine (hr.integrable_comp_emb hemb).mp ?_
        exact (hK n).neg.congr (ae_of_all _ fun x => (hg x).symm)
      have hgv : ∫ x, g x = -I (mixed F S p.val) n := by
        rw [← hr.integral_comp hemb g]
        simp only [hg, integral_neg, I]
      have h3 : Φ n = I (mixed F S p.val) n - ∫ x, g x := by
        simp only [Φ, I]
        rw [← integral_sub (hK n) hgi]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [g, o, hker, map_sub]
        ring
      rw [h3, hgv]
      ring
    have hsum (n : Fin (m + 1) → ModeIndex) : I (mixed F S (p.val + 1)) n = Φ n + Φ (τ n) := by
      have hint (n' : Fin (m + 1) → ModeIndex) : Integrable fun x =>
          A n' x * (d (n' p) (x (p + 1)) * conj (o (n' p) (x p))) * delayTransform w (l n') x := by
        have h1 := (hK n')
        have h2 : Integrable fun x => chainKernel (mixed F S p.val) n' x *
            delayTransform w (l n') x := h1
        obtain ⟨hr, hemb⟩ := reflectAt_preserves S p
        have h3 := (hr.integrable_comp_emb hemb).mpr h2
        refine (h2.add h3).congr (ae_of_all _ fun x => ?_)
        have e1 : reflectAt S p x (p + 1) = x (p + 1) := update_of_ne hsucc _ _
        have e2 : reflectAt S p x p = S (x p) := update_self ..
        simp only [Pi.add_apply, comp_apply]
        rw [hsplit _ n' x fun _ _ => rfl, hsplit _ n' (reflectAt S p x) fun _ _ => rfl, hG0,
          hAodd, hW, e1, e2, ← hd]
        simp only [o, map_sub]
        ring
      simp only [I, Φ]
      have e : ∫ x, A (τ n) x * (d (τ n p) (x (p + 1)) * conj (o (τ n p) (x p))) *
            delayTransform w (l (τ n)) x =
          ∫ x, A n x * (-(d (n p) (S (x (p + 1))) * conj (o (n p) (x p)))) *
            delayTransform w (l n) x := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [hAτ, hτp, hlτ, hoσ, hdσ, map_neg, mul_neg]
      have i2 : Integrable fun x => A n x *
          (-(d (n p) (S (x (p + 1))) * conj (o (n p) (x p)))) * delayTransform w (l n) x := by
        refine (hint (τ n)).congr (ae_of_all _ fun x => ?_)
        simp only [hAτ, hτp, hlτ, hoσ, hdσ, map_neg, mul_neg]
      rw [e, ← integral_add (hint n) i2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [hsplit (mixed F S (p.val + 1)) n x hsame, hG1]
      change A n x * (o (n p) (x (p + 1)) * conj (o (n p) (x p))) * _ = _
      simp only [o]
      ring
    have hΦi : Integrable Φ (chainMeasure F) :=
      ((hI p.val).const_mul 2).congr (ae_of_all _ fun n => (hΦ n).symm)
    have hΦτ : Integrable (fun n => Φ (τ n)) (chainMeasure F) :=
      (hτ.integrable_comp_emb τ.measurableEmbedding).mpr hΦi
    simp only [hsum]
    rw [integral_add hΦi hΦτ, hτ.integral_comp τ.measurableEmbedding Φ]
    simp only [hΦ, integral_const_mul]
    ring
  have hall (q : ℕ) (hq : q ≤ m) : ∫ n, I (mixed F S (q + 1)) n ∂chainMeasure F =
      4 ^ q * ∫ n, I F n ∂chainMeasure F := by
    induction q with
    | zero => rw [zero_add, hone, pow_zero, one_mul]
    | succ q ih =>
      have h := hstep ⟨q + 1, by omega⟩ (by simp [Fin.ext_iff])
      simp only at h
      rw [h, ih (by omega), pow_succ]
      ring
  -- the true chain
  let G : Fin (m + 1) → GapModes := mixed F S (m + 1)
  have hGodd (j : Fin (m + 1)) (a : ModeIndex) (x : Point) :
      (G j).mode a (S x) = -(G j).mode a x := by
    simp only [G, mixed]
    split_ifs with h
    · change (F j).mode a (S x) - (F j).mode a (S (S x)) =
        -((F j).mode a x - (F j).mode a (S x))
      rw [hSS, neg_sub]
    · have hj : j = 0 := by
        have := j.isLt
        exact Fin.ext (by rw [Fin.val_zero]; omega)
      subst hj
      exact hodd a x
  let c : Fin (m + 1) → ℂ := fun j => if j = 0 then 1 else ((Real.sqrt 2)⁻¹ : ℂ)
  have hTG (j : Fin (m + 1)) (a : ModeIndex) (x : Point) :
      (T j).mode a x = c j * H.indicator ((G j).mode a) x := by
    by_cases hj : j = 0
    · subst hj
      have h0 : G 0 = F 0 := if_neg (by simp)
      rw [hT0, h0]
      simp [c]
    · have h1 : G j = mirrorDifference (F j) S :=
        if_pos ⟨Nat.pos_of_ne_zero fun h => hj (Fin.ext h), j.isLt⟩
      rw [hT j hj, h1]
      by_cases hx : x ∈ H <;> simp [c, hj, hx, mirrorDifference]
  have hc : ∏ j, c j * conj (c j) = (1 / 2) ^ m := by
    have h2 : ((Real.sqrt 2 : ℂ))⁻¹ * conj ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
      rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
      norm_num
    rw [Fin.prod_univ_succ]
    simp only [c, if_true, map_one, mul_one, one_mul, Fin.succ_ne_zero, if_false, h2,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hTK (n : Fin (m + 1) → ModeIndex) : I T n =
      (1 / 2) ^ m * ((1 / 2) ^ (m + 1) * I G n) := by
    have hker (x : Fin (m + 1) → Point) : chainKernel T n x * delayTransform w (l n) x =
        (1 / 2) ^ m * {x : Fin (m + 1) → Point | ∀ j ∈ Finset.univ, x j ∈ H}.indicator
          (fun x => chainKernel G n x * delayTransform w (l n) x) x := by
      by_cases hx : ∀ j, x j ∈ H
      · rw [indicator_of_mem (show x ∈ {x : Fin (m + 1) → Point | ∀ j ∈ Finset.univ, x j ∈ H}
          from fun j _ => hx j)]
        have h1 : chainKernel T n x = (∏ j, c j * conj (c j)) * chainKernel G n x := by
          unfold chainKernel
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [hTG, hTG, indicator_of_mem (hx _), indicator_of_mem (hx _), map_mul]
          ring
        rw [h1, hc, mul_assoc]
      · rw [indicator_of_notMem (show x ∉ {x : Fin (m + 1) → Point | ∀ j ∈ Finset.univ, x j ∈ H}
          from fun h => hx fun j => h j (Finset.mem_univ _)), mul_zero]
        obtain ⟨i, hi⟩ := not_forall.mp hx
        have h1 : chainKernel T n x = 0 := by
          rw [chainKernel_eq]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rw [chainFactor, hTG i, indicator_of_notMem hi, mul_zero, map_zero, mul_zero]
        rw [h1, zero_mul]
    have heven (i : Fin (m + 1)) (x : Fin (m + 1) → Point) :
        chainKernel G n (reflectAt S i x) * delayTransform w (l n) (reflectAt S i x) =
          chainKernel G n x * delayTransform w (l n) x := by
      rw [hW, chainKernel_eq, chainKernel_eq]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj
        have h1 : reflectAt S j x j = S (x j) := update_self ..
        rw [h1, chainFactor, chainFactor, hGodd, hGodd, map_neg, neg_mul_neg]
      · have h1 : reflectAt S i x j = x j := update_of_ne hj _ _
        rw [h1]
    have h := integral_side (m := m) hH hside (integrable_chain (hreg (m + 1)) hw (l n) n)
      heven Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at h
    simp only [I, G, hker, integral_const_mul]
    rw [h]
  have hTμ : chainMeasure T = chainMeasure F := by
    unfold chainMeasure
    congr 1
    funext j
    exact hTm j
  have hTl : signedFrequency T ∅ k = l := by
    funext n j
    simp only [l, signedFrequency, hTf]
  have hTt : chainTrace T w k = (1 / (2 * Real.pi) : ℂ) * ∫ n, I T n ∂chainMeasure F := by
    unfold chainTrace signedTrace chainMode
    rw [hTμ, hTl, integral_const_mul]
  have hFt := htrace 1
  rw [hone] at hFt
  rw [hTt, hFt]
  simp only [hTK, integral_const_mul]
  rw [hall m le_rfl]
  have h4 : ((1 : ℂ) / 2) ^ m * (1 / 2) ^ (m + 1) * 4 ^ m = 1 / 2 := by
    rw [pow_succ, show ∀ a b c d : ℂ, a * (b * c) * d = a * b * d * c by intros; ring,
      ← mul_pow, ← mul_pow]
    norm_num
  linear_combination ((1 / (2 * Real.pi) : ℂ) * ∫ n, I F n ∂chainMeasure F) * h4

end HearingTetrahedra.Wave.RowEvaluation
