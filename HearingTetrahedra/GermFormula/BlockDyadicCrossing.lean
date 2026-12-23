import HearingTetrahedra.GermFormula.BlockPhysicalLimit

/-!
# Crossing law of the scalar drifted motion

The observations include the terminal point. Time zero is below the
barrier because the latter is nonnegative. The nested union is taken in
the original Gaussian probability space. No independence is assumed
between a record and the terminal point.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Finset Set Filter MeasureTheory ProbabilityTheory BridgeLaw
open scoped ENNReal Topology BigOperators

/-- The sample at the end of cell i: Brownian part of variance 2t on a
unit time interval, plus drift -t. -/
def sample (t : ℝ) (n : ℕ) (i : Fin n) (ω : BridgeSpace ℝ) : ℝ :=
  sqrt t * motion (((i:ℝ)+1)/n) ω - t*(((i:ℝ)+1)/n)

/-- Exceedance on one grid. -/
def crosses (t b : ℝ) (n : ℕ) : Set (BridgeSpace ℝ) :=
  {ω | ∃ i : Fin n, b < sample t n i ω}

private lemma part_sub_const {n : ℕ} (d : Fin n → ℝ) (a : ℝ) (j : Fin (n+1)) :
    Fin.partialSum (fun i => d i-a) j = Fin.partialSum d j - (j:ℝ)*a := by
  refine Fin.induction ?_ (fun i hi => ?_) j
  · simp
  · rw [Fin.partialSum_succ,Fin.partialSum_succ,hi]
    simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    ring

private lemma scaled_sample (t : ℝ) (n : ℕ) (i : Fin n) (ω : BridgeSpace ℝ) :
    positions (fun j => gridIncrement t n ω j-t/n) i = sample t n i ω := by
  unfold positions sample
  rw [part_sub_const,partialSum_gridIncrement]
  simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one,smul_eq_mul]
  ring

private theorem meas_sample (t : ℝ) (n : ℕ) (i : Fin n) : Measurable (sample t n i) := by
  unfold sample
  fun_prop

private theorem meas_crosses (t b : ℝ) (n : ℕ) : MeasurableSet (crosses t b n) := by
  unfold crosses
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (meas_sample _ _ i)

/-- The finite path computation as a real probability of no crossing;
all intermediate restrictions and the terminal restriction are present. -/
theorem no_crossing_eq {t : ℝ} (ht : 0 < t) (b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (bridgeProb ℝ).real (crosses t b n)ᶜ =
      ∫ x in Iic b, physicalK t b x n * exp (-x/2-t/4) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let n := m+1
  have hset := (meas_crosses t b n).compl
  have hmark (ω : BridgeSpace ℝ) :
      (∏ i : Fin n, safeMark b (positions (fun j => gridIncrement t n ω j-t/n) i)) =
        (crosses t b n)ᶜ.indicator (fun _ => (1:ℝ≥0∞)) ω := by
    simp only [scaled_sample]
    by_cases h : ω ∈ crosses t b n
    · rw [indicator_of_notMem (show ω ∉ (crosses t b n)ᶜ from fun hc => hc h)]
      obtain ⟨i,hi⟩ := h
      apply Finset.prod_eq_zero (mem_univ i)
      exact indicator_of_notMem (show sample t n i ω ∉ Iic b from not_le.mpr hi) _
    · rw [indicator_of_mem h]
      apply Finset.prod_eq_one
      intro i _
      apply indicator_of_mem
      exact le_of_not_gt (fun hi => h ⟨i,hi⟩)
  have he := motion_grid_survival ht b m
  change (∫⁻ ω, ∏ i : Fin n, safeMark b (positions
    (fun j => gridIncrement t n ω j-t/n) i) ∂bridgeProb ℝ) = _ at he
  simp_rw [hmark] at he
  rw [lintegral_indicator_const hset, one_mul] at he
  change ((bridgeProb ℝ) ((crosses t b n)ᶜ)).toReal =
    ∫ x in Iic b, (halfLine b (t/((m+1:ℕ):ℝ)) m x).toReal * exp (-x/2-t/4)
  rw [he,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x =>
    mul_nonneg ENNReal.toReal_nonneg (exp_nonneg _))
    (((measurable_halfLine _ _ _).ennreal_toReal.mul (by fun_prop)).aestronglyMeasurable)]
  congr 1
  apply lintegral_congr
  intro x
  have hf : halfLine b (t/n) m x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (halfLine_le_free b (div_pos ht (by positivity : (0:ℝ) < ((m+1:ℕ):ℝ)) ) m x)
  have hf' : halfLine b (t/((m:ℝ)+1)) m x ≠ ⊤ := by simpa [n] using hf
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    show ((m+1:ℕ):ℝ) = (m:ℝ)+1 by push_cast; ring, ENNReal.ofReal_toReal hf']

private theorem crossings_mono (t b : ℝ) : Monotone fun k : ℕ => crosses t b (2^k) := by
  refine monotone_nat_of_le_succ fun k ω h => ?_
  obtain ⟨i,hi⟩ := h
  have hn : (i:ℕ)*2+1 < 2^(k+1) := by rw [pow_succ]; omega
  let j : Fin (2^(k+1)) := ⟨(i:ℕ)*2+1,hn⟩
  have htime : ((j:ℝ)+1)/(2^(k+1):ℕ) = ((i:ℝ)+1)/(2^k:ℕ) := by
    dsimp [j]
    rw [pow_succ]
    push_cast
    have hp : ((2:ℝ)^k) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp; ring
  exact ⟨j,by simpa only [sample,htime] using hi⟩

/-- The physical exceedance over all dyadic observations has the
complement of the absorbed-terminal Gaussian integral as its probability. -/
theorem all_dyadics_crossing {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) :
    (bridgeProb ℝ).real (⋃ k : ℕ, crosses t b (2^k)) =
      1-(∫ x in Iic b, minusPdf t x-exp (-b)*plusPdf t (2*b-x)) := by
  have h1 := (ENNReal.tendsto_toReal (measure_ne_top (bridgeProb ℝ) _)).comp
    (tendsto_measure_iUnion_atTop (μ := bridgeProb ℝ) (crossings_mono t b))
  have h2 := (physical_grid_integral ht hb).const_sub 1
  apply tendsto_nhds_unique h1
  refine h2.congr fun k => ?_
  rw [← no_crossing_eq ht b (pow_ne_zero k two_ne_zero),
    probReal_compl_eq_one_sub (meas_crosses _ _ _),sub_sub_cancel]
  rfl

/-- The endpoint substitution interchanging missing starting and final
halves. The boundary point has Lebesgue measure zero. -/
theorem reflect_endpoint (b : ℝ) (f : ℝ → ℝ) :
    (∫ x in Iic b, f (2*b-x)) = ∫ x in Ioi b, f x := by
  let T : ℝ → ℝ := fun x => 2*b-x
  have he : MeasurableEmbedding T := (Homeomorph.subLeft (2*b)).isClosedEmbedding.measurableEmbedding
  have hm : MeasurePreserving T volume volume := Measure.measurePreserving_sub_left volume _
  have hi : T ⁻¹' Ici b = Iic b := by
    ext x
    change b ≤ 2*b-x ↔ x ≤ b
    constructor <;> intro h <;> linarith
  have h := hm.setIntegral_preimage_emb he f (Ici b)
  simpa only [hi,T,integral_Ici_eq_integral_Ioi] using h

/-- Explicit strict-level two-tail formula, not using any Brownian maximum identity as a
hypothesis. -/
theorem all_dyadics_gaussian_tail {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) :
    (bridgeProb ℝ).real (⋃ k : ℕ, crosses t b (2^k)) =
      (∫ x in Ioi b, minusPdf t x) + exp (-b)*(∫ x in Ioi b, plusPdf t x) := by
  have hv : endVar t ≠ 0 := by unfold endVar; exact ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  have hm : Integrable (minusPdf t) := integrable_gaussianPDFReal _ _
  have hp : Integrable (plusPdf t) := integrable_gaussianPDFReal _ _
  have hr : Integrable (fun x => plusPdf t (2*b-x)) := by
    exact (Measure.measurePreserving_sub_left volume (2*b)).integrable_comp_of_integrable hp
  rw [all_dyadics_crossing ht hb,integral_sub hm.integrableOn ((hr.const_mul _).integrableOn),
    integral_const_mul,reflect_endpoint]
  have he := integral_add_compl (μ := volume) (s := Iic b) measurableSet_Iic hm
  rw [compl_Iic,show (∫ x, minusPdf t x) = 1 from integral_gaussianPDFReal_eq_one _ hv] at he
  linarith

end HearingTetrahedra.GermFormula.BlockAmplitude

