import HearingTetrahedra.GermFormula.BlockEndpointCut
import HearingTetrahedra.GermFormula.BlockCellEnvelope
import HearingTetrahedra.GermFormula.BlockWindowHitLimit
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Limit of the mass of an individual macroscopic cell

The cutoff and both rational-time contact tests are eventually constant
for almost every pair (path,level). 
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory Set Filter Real BridgeLaw
open scoped ENNReal Topology InnerProductSpace

abbrev PathLevel := TwoPaths BlockPlane × BlockPlane

def cellProductLaw : Measure PathLevel := (twoPathLaw BlockPlane).prod volume

def normalizedCell (D : PlanarBlock) (U : OpticalWindows D) (N j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (D.lam^2 * D.area) *
    ∫⁻ z : PathLevel, cutWeight D U N j (cutSample D j z.1) z.2 ∂cellProductLaw

private theorem same_hit (D : PlanarBlock) (j : ℕ) (T : ℚ) (a u : BlockPlane)
    (w : TwoPaths BlockPlane) :
    cutVisit T a u (cutSample D j w) ↔
      rationalHit (fun s => ⟪a,value D.q (-D.h) s w⟫_ℝ)
        (Icc (-(j:ℚ)) T) ⟪a,u⟫_ℝ := by
  constructor
  · rintro ⟨s,ht,h⟩; exact ⟨s.val,⟨s.prop,ht⟩,h⟩
  · rintro ⟨s,⟨hs,ht⟩,h⟩; exact ⟨⟨s,hs⟩,ht,h⟩

private theorem unit_not_old (g : ℚ → ℝ) (t : ℝ) (j : ℕ) (hj : j≠0) :
    (rationalHit g (Icc (-(j:ℚ)) 1) t ∧ (j=0 ∨ ¬rationalHit g (Icc (-(j:ℚ)) 0) t)) ↔
    (rationalHit g (Icc 0 1) t ∧ ¬rationalHit g (Icc (-(j:ℚ)) 0) t) := by
  simp only [hj,false_or]
  constructor
  · rintro ⟨⟨r,⟨hl,hr⟩,h⟩,hm⟩
    exact ⟨⟨r,⟨by by_contra hn; exact hm ⟨r,⟨hl,(lt_of_not_ge hn).le⟩,h⟩,hr⟩,h⟩,hm⟩
  · rintro ⟨⟨r,⟨hl,hr⟩,h⟩,hm⟩
    exact ⟨⟨r,⟨(neg_nonpos.mpr (Nat.cast_nonneg _)).trans hl,hr⟩,h⟩,hm⟩

private theorem record_hit_iff (D : PlanarBlock) (w : TwoPaths BlockPlane) (I : Set ℚ)
    (a u : BlockPlane)
    (hne : positiveExp (D.lam*⟪a,u⟫_ℝ) ≠ emax D.lam a D.q (-D.h) I w) :
    rationalHit (fun s => ⟪a,value D.q (-D.h) s w⟫_ℝ) I ⟪a,u⟫_ℝ ↔
      positiveExp (D.lam*⟪a,u⟫_ℝ) ≤ emax D.lam a D.q (-D.h) I w := by
  constructor
  · rintro ⟨r,hr,h⟩
    exact (positiveExp_mono (mul_le_mul_of_nonneg_left h D.lam_pos.le)).trans
      (le_iSup_of_le (⟨r,hr⟩:I) le_rfl)
  · intro h
    have hh : positiveExp (D.lam*⟪a,u⟫_ℝ) < emax D.lam a D.q (-D.h) I w := lt_of_le_of_ne h hne
    obtain ⟨r,hr⟩ := lt_iSup_iff.mp hh
    refine ⟨r.val,r.prop,?_⟩
    by_contra hn
    exact hr.not_ge (positiveExp_mono (mul_le_mul_of_nonneg_left (le_of_not_ge hn) D.lam_pos.le))

private theorem product_null_levels (D : PlanarBlock) :
    ∀ᵐ z : PathLevel ∂cellProductLaw, positiveExp (D.lam*⟪D.a,z.2⟫_ℝ) ≠ recordPast D z.1 ∧
      positiveExp (D.lam*⟪D.a,z.2⟫_ℝ) ≠ recordUpper D z.1 ∧
      positiveExp (D.lam*⟪D.b,z.2⟫_ℝ) ≠ recordOther D z.1 := by
  have me (a : BlockPlane) : Measurable (fun z : PathLevel => positiveExp (D.lam*⟪a,z.2⟫_ℝ)) := by
    unfold positiveExp
    fun_prop
  have mp : Measurable (fun z : PathLevel => recordPast D z.1) :=
    (measurable_emax _ _ _ _ _).comp measurable_fst
  have mu : Measurable (fun z : PathLevel => recordUpper D z.1) :=
    (measurable_emax _ _ _ _ _).comp measurable_fst
  have mv : Measurable (fun z : PathLevel => recordOther D z.1) :=
    (measurable_emax _ _ _ _ _).comp measurable_fst
  refine (Measure.ae_prod_iff_ae_ae ?_).2 (ae_of_all _ fun w =>
    planar_levels_null D (recordPast D w) (recordUpper D w) (recordOther D w))
  exact (measurableSet_eq_fun (me D.a) mp).compl.inter
    ((measurableSet_eq_fun (me D.a) mu).compl.inter (measurableSet_eq_fun (me D.b) mv).compl)

private theorem cut_contact (D : PlanarBlock) (w : TwoPaths BlockPlane) (u : BlockPlane)
    (j k n : ℕ) (hsum : j+k=n) (hj : j≠0)
    (h1 : positiveExp (D.lam*⟪D.a,u⟫_ℝ) ≠ recordPast D w)
    (h2 : positiveExp (D.lam*⟪D.a,u⟫_ℝ) ≠ recordUpper D w)
    (h3 : positiveExp (D.lam*⟪D.b,u⟫_ℝ) ≠ recordOther D w)
    (hh : (rationalHit (fun r => ⟪D.a,value D.q (-D.h) r w⟫_ℝ) (Icc 0 1) ⟪D.a,u⟫_ℝ ∧
        ¬rationalHit (fun r => ⟪D.a,value D.q (-D.h) r w⟫_ℝ) (Icc (-(j:ℚ)) 0) ⟪D.a,u⟫_ℝ ∧
        rationalHit (fun r => ⟪D.b,value D.q (-D.h) r w⟫_ℝ) (Icc (-(j:ℚ)) (k:ℚ)) ⟪D.b,u⟫_ℝ) ↔
      (rationalHit (fun r => ⟪D.a,value D.q (-D.h) r w⟫_ℝ) (Icc 0 1) ⟪D.a,u⟫_ℝ ∧
        ¬rationalHit (fun r => ⟪D.a,value D.q (-D.h) r w⟫_ℝ) (Iic 0) ⟪D.a,u⟫_ℝ ∧
        rationalHit (fun r => ⟪D.b,value D.q (-D.h) r w⟫_ℝ) univ ⟪D.b,u⟫_ℝ)) :
    ((cutVisit 1 D.a u (cutSample D j w) ∧
      (j=0 ∨ ¬cutVisit 0 D.a u (cutSample D j w))) ∧
      cutVisit ((n:ℚ)-j) D.b u (cutSample D j w)) ↔
    ((recordPast D w < positiveExp (D.lam*⟪D.a,u⟫_ℝ) ∧
      positiveExp (D.lam*⟪D.a,u⟫_ℝ) ≤ recordUpper D w) ∧
      positiveExp (D.lam*⟪D.b,u⟫_ℝ) ≤ recordOther D w) := by
  have hprev := record_hit_iff D w (Iic 0) D.a u h1
  have hnew := record_hit_iff D w (Icc 0 1) D.a u h2
  have hfull := record_hit_iff D w univ D.b u h3
  have hi : (n:ℚ)-(j:ℚ)=(k:ℚ) := by
    have hu : (j:ℚ)+(k:ℚ)=n := by exact_mod_cast hsum
    linarith
  rw [same_hit,same_hit,same_hit,unit_not_old _ _ _ hj,hi,and_assoc,hh,hnew,hprev,hfull]
  unfold recordPast recordUpper recordOther
  rw [not_le]
  tauto

private theorem cut_value (D : PlanarBlock) (U : OpticalWindows D) (n j : ℕ)
    (w : TwoPaths BlockPlane) (u : BlockPlane) (τ : ℝ)
    (hn : crossingCut D U n (u-cutSample D j w (endpointTime j 0))
      (u-cutSample D j w (endpointTime j n)) ↔ τ∈Ioo (1/4) (3/4))
    (hc : ((cutVisit 1 D.a u (cutSample D j w) ∧
      (j=0 ∨ ¬cutVisit 0 D.a u (cutSample D j w))) ∧
      cutVisit ((n:ℚ)-j) D.b u (cutSample D j w)) ↔
    ((recordPast D w < positiveExp (D.lam*⟪D.a,u⟫_ℝ) ∧
      positiveExp (D.lam*⟪D.a,u⟫_ℝ) ≤ recordUpper D w) ∧
      positiveExp (D.lam*⟪D.b,u⟫_ℝ) ≤ recordOther D w)) :
    cutWeight D U n j (cutSample D j w) u =
      if τ∈Ioo (1/4) (3/4) then limitingStrip D w u else 0 := by
  classical
  have e : positiveExp (D.lam*⟪D.a+D.b,u⟫_ℝ) =
      positiveExp (D.lam*⟪D.a,u⟫_ℝ) * positiveExp (D.lam*⟪D.b,u⟫_ℝ) := by
    unfold positiveExp
    rw [inner_add_left,mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  unfold cutWeight limitingStrip stripWeight belowWeight
  by_cases hτ : τ∈Ioo (1/4) (3/4)
  · by_cases hB : (recordPast D w < positiveExp (D.lam*⟪D.a,u⟫_ℝ) ∧
        positiveExp (D.lam*⟪D.a,u⟫_ℝ) ≤ recordUpper D w) ∧
        positiveExp (D.lam*⟪D.b,u⟫_ℝ) ≤ recordOther D w
    · rw [if_pos ⟨hn.2 hτ,hc.2 hB⟩,if_pos hτ,if_pos hB.1,if_pos hB.2,e]
    · rw [if_neg (fun h => hB (hc.1 h.2)),if_pos hτ]
      rcases not_and_or.1 hB with h|h
      · rw [if_neg h,zero_mul]
      · rw [if_neg h,mul_zero]
  · rw [if_neg (fun h => hτ (hn.1 h.1)),if_neg hτ]

/-- Number of central hits counted by a single moving cell. -/
private theorem cut_cell_eventually (D : PlanarBlock) (U : OpticalWindows D)
    {j k : ℕ → ℕ} (hsum : ∀ n, j n+k n=n) (hj : Tendsto j atTop atTop)
    (hk : Tendsto k atTop atTop) {τ : ℝ} (ht : 0<τ) (ht' : τ<1)
    (hb1 : τ≠1/4) (hb2 : τ≠3/4)
    (hfrac : Tendsto (fun n:ℕ => (j n:ℝ)/n) atTop (𝓝 τ)) :
    ∀ᵐ z : PathLevel ∂cellProductLaw, ∀ᶠ n in atTop,
      cutWeight D U n (j n) (cutSample D (j n) z.1) z.2 =
        if τ∈Ioo (1/4) (3/4) then limitingStrip D z.1 z.2 else 0 := by
  have hp := (Measure.quasiMeasurePreserving_fst (μ:=twoPathLaw BlockPlane)
    (ν:=(volume:Measure BlockPlane))).ae (twoPath_endpoint_cut D U)
  filter_upwards [hp,product_null_levels D] with z hcut hz
  filter_upwards [hcut z.2 hsum hj hk ht ht' hb1 hb2 hfrac,
    recordHit_eventually (fun r => ⟪D.a,value D.q (-D.h) r z.1⟫_ℝ)
      (fun r => ⟪D.b,value D.q (-D.h) r z.1⟫_ℝ) ⟪D.a,z.2⟫_ℝ ⟪D.b,z.2⟫_ℝ hj hk,
    hj.eventually (eventually_ge_atTop 1)] with n hn hh hj'
  have hj0 : j n ≠ 0 := by omega
  exact cut_value D U n (j n) z.1 z.2 τ hn
    (cut_contact D z.1 z.2 (j n) (k n) n (hsum n) hj0 hz.1 hz.2.1 hz.2.2 hh)

theorem measurable_sampled_weight (D : PlanarBlock) (U : OpticalWindows D) (N j : ℕ) :
    Measurable (fun z : PathLevel => cutWeight D U N j (cutSample D j z.1) z.2) := by
  have h : Measurable (fun z : PathLevel => (cutSample D j z.1, z.2)) :=
    ((measurable_cutSample D j).comp measurable_fst).prodMk measurable_snd
  have := (measurable_cutWeight D U N j).comp h
  exact this

/-- Macroscopic interior/exterior cell limit for any convergent fractions away from the two
optical boundary values, with no probabilistic hypotheses. -/
theorem normalizedCell_tendsto (D : PlanarBlock) (U : OpticalWindows D)
    {j k : ℕ → ℕ} (hsum : ∀ n, j n+k n=n) (hj : Tendsto j atTop atTop)
    (hk : Tendsto k atTop atTop) {τ : ℝ} (ht : 0<τ) (ht' : τ<1)
    (hb1 : τ≠1/4) (hb2 : τ≠3/4)
    (hfrac : Tendsto (fun n:ℕ => (j n:ℝ)/n) atTop (𝓝 τ)) :
    Tendsto (fun n => normalizedCell D U n (j n)) atTop
      (𝓝 (if τ∈Ioo (1/4) (3/4) then D.amplitude else 0)) := by
  classical
  have hconv := tendsto_lintegral_of_dominated_convergence
    (μ:=cellProductLaw) (Function.uncurry (rectangleEnvelope D))
    (fun n => measurable_sampled_weight D U n (j n))
    (fun n => ae_of_all _ fun z => cutWeight_le_rectangle D U n (j n) z.1 z.2)
    (rectangleEnvelope_integrable D).ne <|
      (cut_cell_eventually D U hsum hj hk ht ht' hb1 hb2 hfrac).mono fun _ h =>
        tendsto_const_nhds.congr' (h.mono fun _ e => e.symm)
  have hmul := ENNReal.Tendsto.const_mul hconv
    (a:=ENNReal.ofReal (D.lam^2*D.area)) (Or.inr ENNReal.ofReal_ne_top)
  change Tendsto _ _ _ at hmul
  have ha : 0<D.area := Real.sqrt_pos.mpr D.area_pos
  have hcancel : ENNReal.ofReal (D.lam^2*D.area) *
      (ENNReal.ofReal D.area⁻¹*(ENNReal.ofReal D.lam⁻¹)^2) = 1 := by
    rw [← ENNReal.ofReal_pow (inv_nonneg.mpr D.lam_pos.le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),← ENNReal.ofReal_mul (by positivity)]
    rw [show D.lam^2*D.area*(D.area⁻¹*(D.lam⁻¹)^2)=1 by field_simp [ha.ne',D.lam_pos.ne'],
      ENNReal.ofReal_one]
  by_cases hf : τ∈Ioo (1/4) (3/4)
  · simpa only [normalizedCell,if_pos hf,cellProductLaw,limitingStrip_mass,← mul_assoc,hcancel,one_mul]
      using hmul
  · simpa only [normalizedCell,if_neg hf,lintegral_zero,mul_zero] using hmul

theorem crossingMass_eq_normalized_sum (D : PlanarBlock) (U : OpticalWindows D)
    {n : ℕ} (hn : 0<n) :
    crossingMass D U n = ∑ j ∈ Finset.range n, normalizedCell D U n j := by
  rw [crossingMass_eq_cell_sum D U hn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [cell_integral_eq_cut D U n j]
  unfold normalizedCell cellProductLaw
  rw [lintegral_prod _ (measurable_sampled_weight D U n j).aemeasurable]

theorem normalizedCell_bounded (D : PlanarBlock) (U : OpticalWindows D) :
    ∃ M : ℝ≥0∞, M≠⊤ ∧ ∀ n j, normalizedCell D U n j ≤ M := by
  refine ⟨ENNReal.ofReal (D.lam^2*D.area) * ∫⁻ z, rectangleEnvelope D z.1 z.2 ∂cellProductLaw,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rectangleEnvelope_integrable D).ne,?_⟩
  intro n j
  refine mul_le_mul' le_rfl ?_
  exact lintegral_mono (fun z => cutWeight_le_rectangle D U n j z.1 z.2)

end HearingTetrahedra.GermFormula.BlockAmplitude
