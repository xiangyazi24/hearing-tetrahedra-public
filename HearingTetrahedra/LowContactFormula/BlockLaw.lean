import HearingTetrahedra.GermFormula.BlockRecord
import HearingTetrahedra.LowContactFormula.BlockSplit

/-!
# The record moment depends only on inner products

The record moment of a block depends only on the inner products of the labels among
themselves and with the two drifts.  A block of two labels may therefore be moved to
a plane, and components of the drift orthogonal to the labels play no role.
-/

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm GermFormula.BlockAmplitude

/-- Pairs of Gaussian families on a product space depend only on inner products. -/
theorem lintegral_noise_prod_eq {ι ι' H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (b : HilbertBasis ι ℝ H) (b' : HilbertBasis ι' ℝ H') {κ₁ κ₂ : Type*} {k₁ : κ₁ → H} {k₂ : κ₂ → H}
    {k₁' : κ₁ → H'} {k₂' : κ₂ → H'} (h₁ : ∀ s r, ⟪k₁ s, k₁ r⟫ = ⟪k₁' s, k₁' r⟫)
    (h₂ : ∀ s r, ⟪k₂ s, k₂ r⟫ = ⟪k₂' s, k₂' r⟫) {F : (κ₁ → ℝ) × (κ₂ → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, F (fun s => noise b (k₁ s) z.1, fun s => noise b (k₂ s) z.2)
        ∂(coordLaw ι).prod (coordLaw ι) =
      ∫⁻ z, F (fun s => noise b' (k₁' s) z.1, fun s => noise b' (k₂' s) z.2)
        ∂(coordLaw ι').prod (coordLaw ι') := by
  have hm₁ : Measurable fun ω s => noise b (k₁ s) ω :=
    measurable_pi_lambda _ fun s => measurable_noise b (k₁ s)
  have hm₂ : Measurable fun ω s => noise b (k₂ s) ω :=
    measurable_pi_lambda _ fun s => measurable_noise b (k₂ s)
  have hm₁' : Measurable fun ω s => noise b' (k₁' s) ω :=
    measurable_pi_lambda _ fun s => measurable_noise b' (k₁' s)
  have hm₂' : Measurable fun ω s => noise b' (k₂' s) ω :=
    measurable_pi_lambda _ fun s => measurable_noise b' (k₂' s)
  have h : ((coordLaw ι).prod (coordLaw ι)).map (Prod.map (fun ω s => noise b (k₁ s) ω)
      fun ω s => noise b (k₂ s) ω) = ((coordLaw ι').prod (coordLaw ι')).map
        (Prod.map (fun ω s => noise b' (k₁' s) ω) fun ω s => noise b' (k₂' s) ω) := by
    rw [← Measure.map_prod_map _ _ hm₁ hm₂, ← Measure.map_prod_map _ _ hm₁' hm₂',
      map_noise_family_eq b b' k₁ k₁' h₁, map_noise_family_eq b b' k₂ k₂' h₂]
  have h1 := lintegral_map (μ := (coordLaw ι).prod (coordLaw ι)) hF (hm₁.prodMap hm₂)
  have h2 := lintegral_map (μ := (coordLaw ι').prod (coordLaw ι')) hF (hm₁'.prodMap hm₂')
  exact h1.symm.trans ((congrArg (fun m => lintegral m F) h).trans h2)

variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {I : Type*} [DecidableEq I]

/-- The families representing the past and the future in the directions of the labels. -/
private def pastVector (c : I → V) (p : I × ℚ) : TimeSpace V :=
  if p.2 < 0 then increment (-(p.2 : ℝ)) 0 (c p.1) else 0

private def futureVector (c : I → V) (p : I × ℚ) : TimeSpace V :=
  if p.2 < 0 then 0 else increment (p.2 : ℝ) 0 (c p.1)

private theorem inner_start' {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (x y : V) :
    ⟪increment u 0 x, increment v 0 y⟫ = 2 * min u v * ⟪x, y⟫ := by
  rw [inner_increment hu le_rfl hv le_rfl, min_eq_right hu, min_eq_left hv, min_self]
  ring

omit [DecidableEq I] in
private theorem inner_past {c : I → V} {c' : I → V'} (h : ∀ i j, ⟪c i, c j⟫ = ⟪c' i, c' j⟫)
    (p q : I × ℚ) : ⟪pastVector c p, pastVector c q⟫ = ⟪pastVector c' p, pastVector c' q⟫ := by
  simp only [pastVector]
  split_ifs with hp hq hq
  · have hp' : (0 : ℝ) ≤ -(p.2 : ℝ) := by
      have : (p.2 : ℝ) < 0 := by exact_mod_cast hp
      linarith
    have hq' : (0 : ℝ) ≤ -(q.2 : ℝ) := by
      have : (q.2 : ℝ) < 0 := by exact_mod_cast hq
      linarith
    rw [inner_start' hp' hq', inner_start' hp' hq', h]
  all_goals simp

omit [DecidableEq I] in
private theorem inner_future {c : I → V} {c' : I → V'} (h : ∀ i j, ⟪c i, c j⟫ = ⟪c' i, c' j⟫)
    (p q : I × ℚ) :
    ⟪futureVector c p, futureVector c q⟫ = ⟪futureVector c' p, futureVector c' q⟫ := by
  simp only [futureVector]
  split_ifs with hp hq hq
  · simp
  · simp
  · simp
  · have hp' : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast not_lt.mp hp
    have hq' : (0 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast not_lt.mp hq
    rw [inner_start' hp' hq', inner_start' hp' hq', h]

/-- The exponential of the drifted path as a function of the two families. -/
private def pathFactor (lam : ℝ) (m₁ m₂ : I → ℝ) (y : (I × ℚ → ℝ) × (I × ℚ → ℝ)) (i : I) (s : ℚ) :
    ℝ≥0∞ :=
  if s < 0 then ENNReal.ofReal (Real.exp (lam * (y.1 (i, s) + s * m₁ i)))
  else ENNReal.ofReal (Real.exp (lam * (y.2 (i, s) + s * m₂ i)))

private def recordFactor (S : Finset I) (pivot : I) (lam : ℝ) (m₁ m₂ : I → ℝ)
    (y : (I × ℚ → ℝ) × (I × ℚ → ℝ)) : ℝ≥0∞ :=
  ((⨆ s : Set.Icc (0 : ℚ) 1, pathFactor lam m₁ m₂ y pivot s) -
    ⨆ s : Set.Iic (0 : ℚ), pathFactor lam m₁ m₂ y pivot s) *
      ∏ i ∈ S.erase pivot, ⨆ s : (Set.univ : Set ℚ), pathFactor lam m₁ m₂ y i s

private theorem measurable_recordFactor (S : Finset I) (pivot : I) (lam : ℝ) (m₁ m₂ : I → ℝ) :
    Measurable (recordFactor S pivot lam m₁ m₂) := by
  have h (i : I) (s : ℚ) : Measurable fun y => pathFactor lam m₁ m₂ y i s := by
    unfold pathFactor
    split_ifs <;> fun_prop
  exact ((Measurable.iSup fun s => h _ _).sub (Measurable.iSup fun s => h _ _)).mul
    (Finset.measurable_fun_prod _ fun i _ => Measurable.iSup fun s => h _ _)

private theorem blockMoment_eq_recordFactor [Finite I] (S : Finset I) (pivot : I) (c : I → V)
    (lam : ℝ) (vmin vplus : V) : blockMoment S pivot c lam vmin vplus =
      ∫⁻ z, recordFactor S pivot lam (fun i => ⟪c i, vmin⟫) (fun i => ⟪c i, vplus⟫)
        (fun p => noise (timeBasis V) (pastVector c p) z.1,
          fun p => noise (timeBasis V) (futureVector c p) z.2) ∂twoPathLaw V := by
  have := Finite.to_countable (α := I)
  have h6 (t : ℝ) (x : V) : ∀ᵐ ω ∂bridgeProb V,
      ⟪x, motion t ω⟫ = noise (timeBasis V) (increment t 0 x) ω := by
    filter_upwards [inner_motion_sub t 0 x] with ω h7
    rw [← h7, motion_zero, sub_zero, real_inner_comm]
  have h1 : ∀ᵐ z ∂twoPathLaw V, (∀ p : I × ℚ, ⟪c p.1, motion (-(p.2 : ℝ)) z.1⟫ =
      noise (timeBasis V) (increment (-(p.2 : ℝ)) 0 (c p.1)) z.1) ∧
      ∀ p : I × ℚ, ⟪c p.1, motion (p.2 : ℝ) z.2⟫ =
        noise (timeBasis V) (increment (p.2 : ℝ) 0 (c p.1)) z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr fun p => h6 _ _)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr fun p => h6 _ _))
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with z h2
  have h3 (i : I) (s : ℚ) : ENNReal.ofReal (Real.exp (lam * ⟪c i, GermFormula.BlockAmplitude.value vmin vplus s z⟫)) =
      pathFactor lam (fun i => ⟪c i, vmin⟫) (fun i => ⟪c i, vplus⟫)
        (fun p => noise (timeBasis V) (pastVector c p) z.1,
          fun p => noise (timeBasis V) (futureVector c p) z.2) i s := by
    rw [GermFormula.BlockAmplitude.value, pathFactor]
    split_ifs with hs
    · rw [inner_add_right, real_inner_smul_right, h2.1 (i, s)]
      simp only [pastVector, if_pos hs]
    · rw [inner_add_right, real_inner_smul_right, h2.2 (i, s)]
      simp only [futureVector, if_neg hs]
  simp only [recordFactor, emax, h3]

/-- **The record moment depends only on inner products.** -/
theorem blockMoment_congr [Finite I] (S : Finset I) (pivot : I) {c : I → V} {c' : I → V'} (lam : ℝ)
    {vmin vplus : V} {vmin' vplus' : V'} (h : ∀ i j, ⟪c i, c j⟫ = ⟪c' i, c' j⟫)
    (h₁ : ∀ i, ⟪c i, vmin⟫ = ⟪c' i, vmin'⟫) (h₂ : ∀ i, ⟪c i, vplus⟫ = ⟪c' i, vplus'⟫) :
    blockMoment S pivot c lam vmin vplus = blockMoment S pivot c' lam vmin' vplus' := by
  rw [blockMoment_eq_recordFactor, blockMoment_eq_recordFactor]
  simp only [h₁, h₂]
  exact lintegral_noise_prod_eq (timeBasis V) (timeBasis V') (inner_past h) (inner_future h)
    (measurable_recordFactor S pivot lam _ _)

end HearingTetrahedra.LowContactFormula
