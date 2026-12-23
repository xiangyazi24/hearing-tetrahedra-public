import HearingTetrahedra.Wave.RowEvaluation.DelaySplit

/-!
# The superposition of split laws

The oscillation integral of a law with a joint factor in one delay and the total delay is an
integral, over the frequency dual to the total delay, of products of time tests at the shifted
frequency.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ}

/-- A joint weight of one mark and one delay that carries a law with a parameter. -/
private def sliceWeight (B : ContDiffBump (0 : Fin 1 → Point)) (g : ℝ × ℝ → ℂ) :
    MarkedPoint 0 → ℂ := fun z => (B z.1 : ℂ) * g (z.1 0 0, z.2 0)

private theorem sliceWeight_test (B : ContDiffBump (0 : Fin 1 → Point)) {g : ℝ × ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : JointTest (sliceWeight B g) := by
  have h0 : ContDiff ℝ ∞ fun z : MarkedPoint 0 => z.1 0 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun z : MarkedPoint 0 => z.2 0 := by fun_prop
  constructor
  · exact ((Complex.ofRealCLM.contDiff.comp B.contDiff).comp contDiff_fst).mul
      (hg.comp (h0.prodMk h1))
  · have hproj : Topology.IsClosedEmbedding fun s : Fin 1 → ℝ => s 0 :=
      (Homeomorph.funUnique (Fin 1) ℝ).isClosedEmbedding
    refine HasCompactSupport.intro (B.hasCompactSupport.isCompact.prod
      (hproj.isCompact_preimage (hc.isCompact.image continuous_snd))) fun z hz => ?_
    by_cases h2 : z.1 ∈ tsupport B
    · have h4 : g (z.1 0 0, z.2 0) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hz ⟨h2, ⟨_, h, rfl⟩⟩
      rw [sliceWeight, h4, mul_zero]
    · rw [sliceWeight, image_eq_zero_of_notMem_tsupport h2, Complex.ofReal_zero, zero_mul]

private theorem sliceWeight_transform (B : ContDiffBump (0 : Fin 1 → Point)) (g : ℝ × ℝ → ℂ)
    (x : Fin 1 → Point) (hx : B x = 1) (τ : ℝ) :
    delayTransform (sliceWeight B g) (fun _ => -τ) x = lawTransform g (x 0 0) τ := by
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).symm
  let f : (Fin 1 → ℝ) → ℂ := fun s => sliceWeight B g (x, s) * delayPhase (fun _ => -τ) s
  change ∫ s, f s = _
  refine (hmp.integral_comp' (f := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm) f).symm.trans ?_
  rw [lawTransform, timeTransform]
  refine integral_congr_ae (ae_of_all _ fun S => ?_)
  have h4 : delayPhase (fun _ => -τ) ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm S) =
      wave 1 (-(τ * S)) := by
    simp only [delayPhase, wave]
    congr 3
    simp [MeasurableEquiv.funUnique]
  have h5 : sliceWeight B g (x, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm S) =
      g (x 0 0, S) := by
    change (B x : ℂ) * g (x 0 0, S) = _
    rw [hx, Complex.ofReal_one, one_mul]
  simp only [f, h4, h5]
  ring

/-- The transform of the joint law decays in the dual frequency, uniformly in the delay. -/
theorem exists_lawTransform_bound {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (P : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s τ : ℝ, ‖lawTransform g s τ‖ ≤ A * ((1 + τ ^ 2) ^ P)⁻¹ := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z ∈ tsupport g, ‖z‖ ≤ R := hc.isCompact.isBounded.exists_norm_le
  let B : ContDiffBump (0 : Fin 1 → Point) :=
    ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  obtain ⟨A, hA, h⟩ := delayTransform_decay (sliceWeight_test B hg hc) P
  refine ⟨A, hA, fun s τ => ?_⟩
  by_cases hs : |s| ≤ |R|
  · let x : Fin 1 → Point := fun _ => EuclideanSpace.single 0 s
    have hx : ‖x‖ ≤ |R| + 1 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      simp only [x, PiLp.norm_single, Real.norm_eq_abs]
      linarith
    have h1 := h (fun _ => -τ) x
    rw [sliceWeight_transform B g x (B.one_of_mem_closedBall (by simpa [B] using hx))] at h1
    have h2 : x 0 0 = s := by simp [x]
    rw [h2] at h1
    simpa using h1
  · have h1 (S : ℝ) : g (s, S) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => hs ?_
      exact ((norm_fst_le _).trans (hR _ h)).trans (le_abs_self R)
    have h2 : lawTransform g s τ = 0 := by simp [lawTransform, timeTransform, h1]
    rw [h2, norm_zero]
    positivity

/-- The factors of the superposition are tested continuously. -/
theorem continuous_splitTest {g : ℝ × ℝ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g)
    {κ : Fin (m + 1) → ℝ → ℂ} (hκ : ∀ j, Continuous (κ j)) (hκc : ∀ j, HasCompactSupport (κ j))
    (p j : Fin (m + 1)) :
    Continuous fun z : ℝ × ℝ × ℝ => timeTest (splitLaw g κ p z.1 j) z.2.1 z.2.2 := by
  have he : (fun z : ℝ × ℝ × ℝ => timeTest (splitLaw g κ p z.1 j) z.2.1 z.2.2) =
      fun z => ∫ s in tsupport (κ j), splitLaw g κ p z.1 j s * wave 1 ((z.2.1 - z.2.2) * s) := by
    funext z
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
    rw [splitLaw, image_eq_zero_of_notMem_tsupport hs, zero_mul, zero_mul]
  rw [he]
  refine continuous_parametric_integral_of_continuous ?_ (hκc j).isCompact
  have h1 : Continuous fun z : (ℝ × ℝ × ℝ) × ℝ => splitLaw g κ p z.1.1 j z.2 := by
    unfold splitLaw
    split_ifs
    · exact ((hκ j).comp continuous_snd).mul
        ((continuous_lawTransform hg hc).comp (by fun_prop : Continuous
          fun z : (ℝ × ℝ × ℝ) × ℝ => (z.2, z.1.1)))
    · exact ((hκ j).comp continuous_snd).mul continuous_const
  exact h1.mul ((contDiff_wave 1).continuous.comp (by fun_prop))

private theorem continuous_lawIntegrand {g : ℝ × ℝ → ℂ} (hg : Continuous g)
    (hc : HasCompactSupport g) {κ : Fin (m + 1) → ℝ → ℂ} (hκ : ∀ j, Continuous (κ j))
    (p : Fin (m + 1)) (l : Fin (m + 1) → ℝ) :
    Continuous fun z : ℝ × (Fin (m + 1) → ℝ) => (∏ j, κ j (z.2 j)) * delayPhase l z.2 *
      (lawTransform g (z.2 p) z.1 * wave z.1 (∑ j, z.2 j)) := by
  have hs (j : Fin (m + 1)) : Continuous fun z : ℝ × (Fin (m + 1) → ℝ) => z.2 j :=
    (continuous_apply j).comp continuous_snd
  have h1 : Continuous fun z : ℝ × (Fin (m + 1) → ℝ) => ∏ j, κ j (z.2 j) :=
    continuous_finsetProd _ fun j _ => (hκ j).comp (hs j)
  have h2 : Continuous fun z : ℝ × (Fin (m + 1) → ℝ) => delayPhase l z.2 :=
    continuous_delayPhase.comp (continuous_const.prodMk continuous_snd)
  have h3 : Continuous fun z : ℝ × (Fin (m + 1) → ℝ) => lawTransform g (z.2 p) z.1 :=
    (continuous_lawTransform hg hc).comp ((hs p).prodMk continuous_fst)
  have h4 : Continuous fun z : ℝ × (Fin (m + 1) → ℝ) => wave z.1 (∑ j, z.2 j) := by
    have h5 : Continuous fun z : ℝ × (Fin (m + 1) → ℝ) => ∑ j, z.2 j :=
      continuous_finsetSum _ fun j _ => hs j
    unfold wave
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_fst.mul h5)))
  exact (h1.mul h2).mul (h3.mul h4)

/-- The oscillation integral of a law with a joint factor in the delay `p` and the total
delay. -/
theorem integral_law_split {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {κ : Fin (m + 1) → ℝ → ℂ} (hκ : ∀ j, Continuous (κ j)) (hκc : ∀ j, HasCompactSupport (κ j))
    (p : Fin (m + 1)) (k : ℝ) (q : Fin (m + 1) → ℝ) :
    ∫ s : Fin (m + 1) → ℝ, (g (s p, ∑ j, s j) * ∏ j, κ j (s j)) *
      delayPhase (fun j => k - q j) s =
        1 / (2 * Real.pi) * ∫ τ, ∏ j, timeTest (splitLaw g κ p τ j) (k + τ) (q j) := by
  obtain ⟨A, hA, hb⟩ := exists_lawTransform_bound hg hc 1
  let H : ℝ × (Fin (m + 1) → ℝ) → ℂ := fun z =>
    ∏ j, (splitLaw g κ p z.1 j (z.2 j) * wave 1 ((k + z.1 - q j) * z.2 j))
  have hprod (τ : ℝ) (s : Fin (m + 1) → ℝ) :
      ∏ j, splitLaw g κ p τ j (s j) = (∏ j, κ j (s j)) * lawTransform g (s p) τ := by
    simp only [splitLaw, Finset.prod_mul_distrib]
    rw [Finset.prod_ite_eq' Finset.univ p, if_pos (Finset.mem_univ p)]
  have hwave (τ : ℝ) (s : Fin (m + 1) → ℝ) : ∏ j, wave 1 ((k + τ - q j) * s j) =
      delayPhase (fun j => k - q j) s * wave τ (∑ j, s j) := by
    simp only [wave, delayPhase]
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [← Finset.mul_sum, ← mul_add, ← Complex.ofReal_sum, ← Complex.ofReal_add,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 3
    funext j
    ring
  have hH (τ : ℝ) (s : Fin (m + 1) → ℝ) : H (τ, s) = (∏ j, κ j (s j)) *
      delayPhase (fun j => k - q j) s * (lawTransform g (s p) τ * wave τ (∑ j, s j)) := by
    simp only [H]
    rw [Finset.prod_mul_distrib, hprod, hwave]
    ring
  have hHc : Continuous H := by
    have h1 : H = fun z => (∏ j, κ j (z.2 j)) * delayPhase (fun j => k - q j) z.2 *
        (lawTransform g (z.2 p) z.1 * wave z.1 (∑ j, z.2 j)) := funext fun z => hH z.1 z.2
    rw [h1]
    exact continuous_lawIntegrand hg.continuous hc hκ p _
  have hκi : Integrable fun s : Fin (m + 1) → ℝ => ∏ j, κ j (s j) :=
    Integrable.fintype_prod fun j => (hκ j).integrable_of_hasCompactSupport (hκc j)
  have hHi : Integrable H ((volume : Measure ℝ).prod volume) := by
    refine (((integrable_inv_one_add_sq).const_mul A).mul_prod hκi.norm).mono'
      hHc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h1 := hb (z.2 p) z.1
    have h2 : ‖delayPhase (fun j => k - q j) z.2‖ = 1 := norm_delayPhase _ _
    rw [show H z = _ from hH z.1 z.2, norm_mul, norm_mul, norm_mul, norm_wave, h2, mul_one,
      mul_one, mul_comm]
    rw [pow_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have h1 (s : Fin (m + 1) → ℝ) : ∫ τ, H (τ, s) = 2 * Real.pi *
      ((g (s p, ∑ j, s j) * ∏ j, κ j (s j)) * delayPhase (fun j => k - q j) s) := by
    simp only [hH]
    rw [integral_const_mul]
    have h2 := integral_timeTransform (γ := fun S => g (s p, S)) (hg.comp (by fun_prop))
      (hasCompactSupport_slice hc _) (∑ j, s j)
    unfold lawTransform
    rw [h2]
    ring
  have h2 (τ : ℝ) : ∫ s, H (τ, s) = ∏ j, timeTest (splitLaw g κ p τ j) (k + τ) (q j) := by
    simp only [H, timeTest]
    rw [volume_pi]
    exact integral_fintype_prod_eq_prod fun j s =>
      splitLaw g κ p τ j s * wave 1 ((k + τ - q j) * s)
  have h3 := integral_integral_swap (f := fun (τ : ℝ) (s : Fin (m + 1) → ℝ) => H (τ, s)) hHi
  simp only [h1, h2] at h3
  rw [h3, integral_const_mul, ← mul_assoc]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end HearingTetrahedra.Wave.RowEvaluation
