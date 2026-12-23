import HearingTetrahedra.GermFormula.BlockPhysicalMarginal

/-!
# Identification of nonnegative exponential records by threshold probabilities

The endpoint at one is recovered by continuity from above; matching only
strictly positive log thresholds must not silently discard a possible atom
at one. The backward reference law is clamped on the unused negative
half-line only to make both samples pointwise at least one.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Set Filter MeasureTheory ProbabilityTheory BridgeLaw
open scoped ENNReal Topology

/-- Exponential record coordinate in the natural complete lattice. -/
def positiveExp (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp r)

@[simp] theorem positiveExp_zero : positiveExp 0 = 1 := by simp [positiveExp]

@[simp] theorem positiveExp_lt {x y : ℝ} : positiveExp x < positiveExp y ↔ x < y := by
  rw [positiveExp,positiveExp,ENNReal.ofReal_lt_ofReal_iff (exp_pos _),exp_lt_exp]

theorem positiveExp_mono : Monotone positiveExp :=
  fun _ _ h => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)

private theorem map_tail_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (a : ℝ≥0∞) :
    (μ.map f).real (Ioi a) = μ.real {ω | a < f ω} := by
  simp only [Measure.real,Measure.map_apply hf measurableSet_Ioi]
  rfl

/-- Positive log tails and the lower support endpoint determine the entire
pushforward, including a possible mass at infinity. -/
theorem law_from_positive_logtails {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ≥0∞} {Y : Ω' → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y)
    (h1X : ∀ z, 1 ≤ X z) (h1Y : ∀ z, 1 ≤ Y z)
    (h : ∀ b : ℝ, 0 < b → μ.real {z | positiveExp b < X z} =
      ν.real {z | positiveExp b < Y z}) : μ.map X = ν.map Y := by
  let M := μ.map X
  let N := ν.map Y
  have : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map hX.aemeasurable
  have : IsProbabilityMeasure N := Measure.isProbabilityMeasure_map hY.aemeasurable
  have hc (b : ℝ) (hb : 0 < b) : M (Iic (positiveExp b)) = N (Iic (positiveExp b)) := by
    have hh : M.real (Ioi (positiveExp b)) = N.real (Ioi (positiveExp b)) := by
      rw [map_tail_real _ hX,map_tail_real _ hY]
      exact h b hb
    have hm := probReal_compl_eq_one_sub (μ:=M) (measurableSet_Ioi (a:=positiveExp b))
    have hn := probReal_compl_eq_one_sub (μ:=N) (measurableSet_Ioi (a:=positiveExp b))
    simp only [compl_Ioi] at hm hn
    rw [← ofReal_measureReal (μ:=M),← ofReal_measureReal (μ:=N),hm,hn,hh]
  apply Measure.ext_of_Iic
  intro a
  rcases lt_trichotomy a 1 with ha | rfl | ha
  · have hem : X ⁻¹' Iic a = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      (not_lt_of_ge (h1X z)) (lt_of_le_of_lt hz ha)
    have hen : Y ⁻¹' Iic a = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      (not_lt_of_ge (h1Y z)) (lt_of_le_of_lt hz ha)
    simp [Measure.map_apply hX measurableSet_Iic,Measure.map_apply hY measurableSet_Iic,hem,hen]
  · let e (n : ℕ) : ℝ := 1/((n:ℝ)+1)
    let S (n : ℕ) := Iic (positiveExp (e n))
    have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
    have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hp : Tendsto (fun n => positiveExp (e n)) atTop (𝓝 1) := by
      simpa [positiveExp,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp ht)
    have hS : Antitone S := by
      intro n m hnm
      apply Iic_subset_Iic.mpr
      apply positiveExp_mono
      exact one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+1) (by exact_mod_cast
        (Nat.succ_le_succ hnm) : (n:ℝ)+1 ≤ (m:ℝ)+1)
    have hi : (⋂ n,S n) = Iic 1 := by
      ext z
      constructor
      · intro hz
        apply le_of_tendsto_of_tendsto tendsto_const_nhds hp
        exact Eventually.of_forall fun n => mem_iInter.mp hz n
      · intro hz
        apply mem_iInter.mpr
        intro n
        exact hz.trans (by simpa using positiveExp_mono (he n).le)
    have hM := tendsto_measure_iInter_atTop (μ:=M) (fun _ => measurableSet_Iic.nullMeasurableSet)
      hS ⟨0,measure_ne_top _ _⟩
    have hN := tendsto_measure_iInter_atTop (μ:=N) (fun _ => measurableSet_Iic.nullMeasurableSet)
      hS ⟨0,measure_ne_top _ _⟩
    rw [hi] at hM hN
    exact tendsto_nhds_unique hM (hN.congr (fun n => (hc _ (he n)).symm))
  · by_cases htop : a = ⊤
    · subst a; simp
    · have h1 : 1 < a.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr ha
      have hn : 0 < Real.log a.toReal := Real.log_pos h1
      have he : positiveExp (log a.toReal) = a := by
        rw [positiveExp,exp_log (lt_trans zero_lt_one h1),ENNReal.ofReal_toReal htop]
      simpa only [he] using hc (log a.toReal) hn

/-- The exponential reference level is nonnegative almost everywhere. -/
theorem exp_nonnegative_ae : ∀ᵐ y ∂expMeasure 1, 0 ≤ y := by
  have := isProbabilityMeasure_expMeasure (r:=1) one_pos
  have h := cdf_expMeasure_eq (r:=1) one_pos 0
  rw [cdf_eq_real] at h
  have hz : expMeasure 1 (Iic 0) = 0 := by
    rw [← ofReal_measureReal]
    simp at h
    simp [h]
  apply ae_iff.mpr
  exact measure_mono_null (fun y h => (lt_of_not_ge h).le) hz

theorem exp_upper_real (b : ℝ) (hb : 0 < b) :
    (expMeasure 1).real {y | positiveExp b < positiveExp (max y 0)} = exp (-b) := by
  have := isProbabilityMeasure_expMeasure (r:=1) one_pos
  have he : {y : ℝ | positiveExp b < positiveExp (max y 0)} = Ioi b := by
    ext y
    simp [not_lt_of_ge hb.le]
  have h := cdf_expMeasure_eq (r:=1) one_pos b
  rw [cdf_eq_real,if_pos hb.le,one_mul] at h
  rw [he,← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,h]
  ring

end HearingTetrahedra.GermFormula.BlockAmplitude
