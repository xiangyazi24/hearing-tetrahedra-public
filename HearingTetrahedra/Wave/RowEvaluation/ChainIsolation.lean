import HearingTetrahedra.Wave.RowEvaluation.PathIntegral
import HearingTetrahedra.Wave.RowEvaluation.ChainForm

/-!
# Isolation of one gap of a chain

In a cyclic chain all gaps but the first have bounded modes. If the first gap, tested in the two
positions at its ends, is given by a kernel up to a relative error, then the chain is the trace
of the kernel followed by the operators of the other gaps, up to an error with explicit bounds.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {r : ℕ} {B M : ℝ}

/-- The part of the contribution of a mode vector that does not depend on the first function and
on the last position. -/
def pathCoef (F : Fin (r + 1) → GapModes) (t : Fin (r + 1) → ℝ → ℂ)
    (X : Fin (r + 1) → Point → ℂ) (n : Fin (r + 1) → ModeIndex) : ℂ :=
  t 0 ((F 0).frequency (n 0)) * ∏ j : Fin r, (t j.succ ((F j.succ).frequency (n j.succ)) *
    ∫ x, (F j.castSucc).mode (n j.castSucc) x * conj ((F j.succ).mode (n j.succ) x) * X j.succ x)

/-- The contribution of a mode vector as a product. -/
theorem pathTerm_succ (F : Fin (r + 1) → GapModes) (t : Fin (r + 1) → ℝ → ℂ)
    (X : Fin (r + 1) → Point → ℂ) (n : Fin (r + 1) → ModeIndex) (h : Point → ℂ) (z : Point) :
    pathTerm (r + 1) F t X n h z = pathCoef F t X n *
      ((∫ y, conj ((F 0).mode (n 0) y) * X 0 y * h y) *
        (F (Fin.last r)).mode (n (Fin.last r)) z) := by
  have h1 : stepTerm (F 0) (t 0) (X 0) (n 0) h = fun y =>
      (t 0 ((F 0).frequency (n 0)) * ∫ y, conj ((F 0).mode (n 0) y) * X 0 y * h y) *
        (F 0).mode (n 0) y := by
    funext y
    simp only [stepTerm, mul_assoc]
    ring
  simp only [pathTerm]
  rw [h1, pathTerm_smul, pathTerm_mode, pathCoef]
  ring

private theorem factor_zero (F : Fin (r + 2) → GapModes) (n : Fin (r + 2) → ModeIndex)
    (x : Point) : chainFactor F n 0 x =
      (F (Fin.last (r + 1))).mode (n (Fin.last (r + 1))) x * conj ((F 0).mode (n 0) x) := by
  have h : (0 : Fin (r + 2)) - 1 = Fin.last (r + 1) := by
    rw [sub_eq_iff_eq_add, Fin.last_add_one]
  rw [chainFactor, h]

private theorem factor_succ (F : Fin (r + 2) → GapModes) (n : Fin (r + 2) → ModeIndex)
    (j : Fin (r + 1)) (x : Point) : chainFactor F n j.succ x =
      (F j.castSucc).mode (n j.castSucc) x * conj ((F j.succ).mode (n j.succ) x) := by
  have h : j.succ - 1 = j.castSucc := by
    rw [sub_eq_iff_eq_add, Fin.coeSucc_eq_succ]
  rw [chainFactor, h]

/-- The joint amplitude of the two ends of the first gap for given modes of its neighbours. -/
def endAmplitude (G G' : GapModes) (X X' : Point → ℂ) (a b : ModeIndex) (z : Point × Point) : ℂ :=
  (conj (G.mode a z.1) * X z.1) * (G'.mode b z.2 * X' z.2)

/-- A term of the chain as a function of the mode of the first gap. -/
theorem chain_term_eq (F : Fin (r + 2) → GapModes) (t : Fin (r + 2) → ℝ → ℂ)
    (X : Fin (r + 2) → Point → ℂ) (n : Fin (r + 2) → ModeIndex) :
    (∏ j, t j ((F j).frequency (n j))) * chainCoef F (fun x => ∏ i, X i (x i)) n =
      pathCoef (fun j => F j.succ) (fun j => t j.succ) (fun j => X j.succ) (fun j => n j.succ) *
        (t 0 ((F 0).frequency (n 0)) * ∫ z : Point × Point,
          (F 0).mode (n 0) z.1 * conj ((F 0).mode (n 0) z.2) *
            endAmplitude (F (0 : Fin (r + 1)).succ) (F (Fin.last (r + 1)))
              (X (0 : Fin (r + 1)).succ) (X 0) (n (0 : Fin (r + 1)).succ)
                (n (Fin.last (r + 1))) z) := by
  have h1 : ∫ z : Point × Point, (F 0).mode (n 0) z.1 * conj ((F 0).mode (n 0) z.2) *
      endAmplitude (F (0 : Fin (r + 1)).succ) (F (Fin.last (r + 1)))
        (X (0 : Fin (r + 1)).succ) (X 0) (n (0 : Fin (r + 1)).succ) (n (Fin.last (r + 1))) z =
          (∫ x, chainFactor F n (0 : Fin (r + 1)).succ x * X (0 : Fin (r + 1)).succ x) *
            ∫ x, chainFactor F n 0 x * X 0 x := by
    rw [← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [endAmplitude, factor_zero, factor_succ, Fin.castSucc_zero]
    ring
  rw [h1, chainCoef_prod, Fin.prod_univ_succ (n := r + 1), Fin.prod_univ_succ (n := r + 1),
    Fin.prod_univ_succ (n := r), Fin.prod_univ_succ (n := r), pathCoef, Finset.prod_mul_distrib]
  simp only [factor_succ, Fin.succ_castSucc]
  ring

private theorem norm_factor_le {G G' : GapModes} (hB0 : 0 ≤ B) (hB : ∀ a x, ‖G.mode a x‖ ≤ B)
    (hB' : ∀ a x, ‖G'.mode a x‖ ≤ B) {X : Point → ℂ} (hX : Integrable X)
    (hM : ∫ x, ‖X x‖ ≤ M) (a b : ModeIndex) :
    ‖∫ x, G.mode a x * conj (G'.mode b x) * X x‖ ≤ B * B * M := by
  refine (norm_integral_le_of_norm_le (hX.norm.const_mul (B * B)) (ae_of_all _ fun y => ?_)).trans
    ?_
  · rw [norm_mul, norm_mul, RCLike.norm_conj]
    gcongr
    · exact hB a y
    · exact hB' b y
  · rw [integral_const_mul]
    gcongr

/-- The size of the coefficient with the amplitude of the ends. -/
theorem norm_pathCoef_le {F : Fin (r + 1) → GapModes} {t : Fin (r + 1) → ℝ → ℂ}
    {X : Fin (r + 1) → Point → ℂ} (hP : PathBound F t X B M) {X' : Point → ℂ}
    (hX : Integrable X') (hM : ∫ x, ‖X' x‖ ≤ M) (n : Fin (r + 1) → ModeIndex) :
    ‖pathCoef F t X n‖ * ∫ z, ‖endAmplitude (F 0) (F (Fin.last r)) (X 0) X' (n 0)
      (n (Fin.last r)) z‖ ≤ M * ∏ j, (‖t j ((F j).frequency (n j))‖ * (B * B * M)) := by
  have hB0 := hP.1
  have hM0 := hP.2
  have h1 : ‖pathCoef F t X n‖ ≤ ‖t 0 ((F 0).frequency (n 0))‖ *
      ∏ j : Fin r, (‖t j.succ ((F j.succ).frequency (n j.succ))‖ * (B * B * M)) := by
    rw [pathCoef, norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun j _ => norm_nonneg _)
      fun j _ => ?_) (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_factor_le hB0 (hP.3 _) (hP.3 _) (hP.5 _) (hP.6 _) _ _)
      (norm_nonneg _)
  have h2 {Z : Point → ℂ} (hZ : Integrable Z) (hZM : ∫ x, ‖Z x‖ ≤ M) {f : Point → ℂ}
      (hf : ∀ x, ‖f x‖ ≤ B) : ∫ x, ‖f x * Z x‖ ≤ B * M := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (hZ.norm.const_mul B)
      (ae_of_all _ fun x => ?_)).trans ?_
    · beta_reduce
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)
    · rw [integral_const_mul]
      gcongr
  have h3 : ∫ z, ‖endAmplitude (F 0) (F (Fin.last r)) (X 0) X' (n 0) (n (Fin.last r)) z‖ ≤
      (B * M) * (B * M) := by
    simp only [endAmplitude, norm_mul (_ * _) (_ * _)]
    rw [Measure.volume_eq_prod, integral_prod_mul (fun x => ‖conj ((F 0).mode (n 0) x) * X 0 x‖)
      fun x => ‖(F (Fin.last r)).mode (n (Fin.last r)) x * X' x‖]
    refine mul_le_mul (h2 (hP.5 0) (hP.6 0) fun x => ?_) (h2 hX hM (hP.3 _ _))
      (integral_nonneg fun x => norm_nonneg _) (mul_nonneg hB0 hM0)
    rw [RCLike.norm_conj]
    exact hP.3 _ _ x
  refine (mul_le_mul h1 h3 (integral_nonneg fun z => norm_nonneg _) (mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun j _ => by positivity))).trans_eq ?_
  rw [Fin.prod_univ_succ]
  ring

/-- Isolation of the first gap. The first gap, tested against the amplitudes of its ends, is
given by the kernel `K` up to the relative error `ε`. -/
theorem norm_chainForm_sub_le {F : Fin (r + 2) → GapModes} {t : Fin (r + 2) → ℝ → ℂ}
    {X : Fin (r + 2) → Point → ℂ}
    (hP : PathBound (fun j => F j.succ) (fun j => t j.succ) (fun j => X j.succ) B M)
    (hXm : Measurable (X 0)) (hX : Integrable (X 0)) (hM : ∫ x, ‖X 0 x‖ ≤ M)
    (hint : Integrable (fun n => (∏ j, t j ((F j).frequency (n j))) *
      chainCoef F (fun x => ∏ i, X i (x i)) n) (chainMeasure F))
    {K : Point × Point → ℂ} (hK : Measurable K) {c : ℝ} (hc : ∀ z, ‖K z‖ ≤ c) {ε : ℝ}
    (hε : 0 ≤ ε) (hmain : ∀ a b : ModeIndex, ‖(∫ d, t 0 ((F 0).frequency d) * (∫ z : Point × Point,
      (F 0).mode d z.1 * conj ((F 0).mode d z.2) * endAmplitude (F (0 : Fin (r + 1)).succ)
        (F (Fin.last (r + 1))) (X (0 : Fin (r + 1)).succ) (X 0) a b z) ∂(F 0).measure) -
          ∫ z, K z * endAmplitude (F (0 : Fin (r + 1)).succ) (F (Fin.last (r + 1)))
            (X (0 : Fin (r + 1)).succ) (X 0) a b z‖ ≤ ε * ∫ z, ‖endAmplitude
              (F (0 : Fin (r + 1)).succ) (F (Fin.last (r + 1))) (X (0 : Fin (r + 1)).succ)
                (X 0) a b z‖) :
    ‖chainForm F t (fun x => ∏ i, X i (x i)) - ∫ z, X 0 z * pathOp (r + 1) (fun j => F j.succ)
      (fun j => t j.succ) (fun j => X j.succ) (fun y => K (y, z)) z‖ ≤
        ε * (M * ∏ j : Fin (r + 1), ((∫ a, ‖t j.succ ((F j.succ).frequency a)‖
          ∂(F j.succ).measure) * (B * B * M))) := by
  let F' : Fin (r + 1) → GapModes := fun j => F j.succ
  let t' : Fin (r + 1) → ℝ → ℂ := fun j => t j.succ
  let X' : Fin (r + 1) → Point → ℂ := fun j => X j.succ
  let W : (Fin (r + 1) → ModeIndex) → Point × Point → ℂ := fun n =>
    endAmplitude (F' 0) (F' (Fin.last r)) (X' 0) (X 0) (n 0) (n (Fin.last r))
  let T : ModeIndex × (Fin (r + 1) → ModeIndex) → ℂ := fun q => pathCoef F' t' X' q.2 *
    (t 0 ((F 0).frequency q.1) * ∫ z : Point × Point,
      (F 0).mode q.1 z.1 * conj ((F 0).mode q.1 z.2) * W q.2 z)
  let ν := Measure.pi fun j => (F' j).measure
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  have hmp := measurePreserving_piFinSuccAbove (fun j : Fin (r + 2) => (F j).measure) 0
  simp only [Fin.zero_succAbove] at hmp
  have he (n : Fin (r + 2) → ModeIndex) : (∏ j, t j ((F j).frequency (n j))) *
      chainCoef F (fun x => ∏ i, X i (x i)) n =
        T (MeasurableEquiv.piFinSuccAbove (fun _ => ModeIndex) 0 n) := chain_term_eq F t X n
  have hTi : Integrable T ((F 0).measure.prod ν) := by
    refine (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp ?_
    exact hint.congr (ae_of_all _ he)
  have h1 : chainForm F t (fun x => ∏ i, X i (x i)) =
      ∫ n, ∫ a, T (a, n) ∂(F 0).measure ∂ν := by
    rw [← integral_prod_symm T hTi]
    refine Eq.trans (integral_congr_ae (ae_of_all _ he)) ?_
    exact hmp.integral_comp' T
  let G : Point × (Fin (r + 1) → ModeIndex) → ℂ := fun q =>
    X 0 q.1 * pathTerm (r + 1) F' t' X' q.2 (fun y => K (y, q.1)) q.1
  have hGm : Measurable G := by
    refine (hXm.comp measurable_fst).mul ?_
    exact (measurable_pathTerm hP.7 hP.4 (P := Point) (Φ := fun q => K (q.2, q.1))
      (hK.comp measurable_swap)).comp (f := fun q : Point × (Fin (r + 1) → ModeIndex) =>
        ((q.1, q.2), q.1)) (by fun_prop)
  have hGi : Integrable G ((volume : Measure Point).prod ν) := by
    refine (hX.norm.mul_prod (hP.integrable_bound.mul_const c)).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_pathTerm_le hP q.2 hc0 (fun y => hc _) _) (norm_nonneg _)
  have hWi (n : Fin (r + 1) → ModeIndex) : Integrable (W n)
      ((volume : Measure Point).prod volume) := by
    refine Integrable.mul_prod (f := fun x => conj ((F' 0).mode (n 0) x) * X' 0 x)
      (g := fun x => (F' (Fin.last r)).mode (n (Fin.last r)) x * X 0 x) ?_ ?_
    · refine (hP.5 0).bdd_mul (c := B) (Complex.continuous_conj.measurable.comp
        ((F' 0).measurable_apply _)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [RCLike.norm_conj]
      exact hP.3 0 _ x
    · exact hX.bdd_mul (c := B) ((F' (Fin.last r)).measurable_apply _).aestronglyMeasurable
        (ae_of_all _ (hP.3 (Fin.last r) _))
  have h2 (n : Fin (r + 1) → ModeIndex) : ∫ z, G (z, n) =
      pathCoef F' t' X' n * ∫ z, K z * W n z := by
    have hi : Integrable (fun z => K z * W n z) ((volume : Measure Point).prod volume) :=
      (hWi n).bdd_mul (c := c) hK.aestronglyMeasurable (ae_of_all _ hc)
    rw [Measure.volume_eq_prod, integral_prod_symm _ hi, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [G]
    rw [pathTerm_succ]
    have h3 : ∫ y, K (y, z) * W n (y, z) =
        (∫ y, conj ((F' 0).mode (n 0) y) * X' 0 y * K (y, z)) *
          ((F' (Fin.last r)).mode (n (Fin.last r)) z * X 0 z) := by
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [W, endAmplitude]
      ring
    rw [h3]
    ring
  have h4 : ∫ z, X 0 z * pathOp (r + 1) F' t' X' (fun y => K (y, z)) z =
      ∫ n, (∫ z, G (z, n)) ∂ν := by
    rw [← integral_integral_swap (f := fun (z : Point) (n : Fin (r + 1) → ModeIndex) =>
      G (z, n)) hGi]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    have hKz : Measurable fun y => K (y, z) := hK.comp (measurable_id.prodMk measurable_const)
    rw [pathOp_eq hP hKz hc0 (fun y => hc _), ← integral_const_mul]
  have h5 (n : Fin (r + 1) → ModeIndex) : ‖(∫ a, T (a, n) ∂(F 0).measure) - ∫ z, G (z, n)‖ ≤
      ε * (M * ∏ j, (‖t' j ((F' j).frequency (n j))‖ * (B * B * M))) := by
    have h6 := hmain (n 0) (n (Fin.last r))
    have h7 : ∫ a, T (a, n) ∂(F 0).measure = pathCoef F' t' X' n *
        ∫ a, t 0 ((F 0).frequency a) * (∫ z : Point × Point,
          (F 0).mode a z.1 * conj ((F 0).mode a z.2) * W n z) ∂(F 0).measure :=
      integral_const_mul (pathCoef F' t' X' n) fun a => t 0 ((F 0).frequency a) *
        ∫ z : Point × Point, (F 0).mode a z.1 * conj ((F 0).mode a z.2) * W n z
    rw [h7, h2, ← mul_sub, norm_mul]
    calc _ ≤ ‖pathCoef F' t' X' n‖ * (ε * ∫ z, ‖W n z‖) :=
          mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ = ε * (‖pathCoef F' t' X' n‖ * ∫ z, ‖W n z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_pathCoef_le hP hX hM n) hε
  rw [h1]
  refine (congrArg norm (congrArg _ h4)).trans_le ?_
  rw [← integral_sub hTi.integral_prod_right hGi.integral_prod_right]
  refine (norm_integral_le_of_norm_le ((hP.integrable_bound.const_mul M).const_mul ε)
    (ae_of_all _ h5)).trans_eq ?_
  rw [integral_const_mul, integral_const_mul, integral_fintype_prod_eq_prod
    (fun j a => ‖t' j ((F' j).frequency a)‖ * (B * B * M))]
  simp only [integral_mul_const]
  rfl

end HearingTetrahedra.Wave.RowEvaluation
