import HearingTetrahedra.GermFormula.BlockOpticalGuard
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The uniform optical saddle in Gaussian coordinates

The variable substitution is x = sqrt(2z) sinh(u/2), with z=rs/(2N).
It makes the entire rapidly varying exponential exactly Gaussian. A positive
floor on the four endpoint denominators is used only to prove continuity on
an ambient Euclidean space; it changes no integral on the retained window.
-/

noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set Filter MeasureTheory
open scoped Topology

/-- The Jacobian and the optical denominator after Gaussian substitution.
The two parameters in `w` are the inverse large scale and the pole gap. -/
private def polarDen (nu eta : ℝ) (w : ℝ × ℝ) (x : ℝ) : ℝ :=
  sqrt (1+(w.1*x)^2) *
    (max eta w.2 + (cosh (nu*(2*arsinh (w.1*x))) - 1))

private theorem polarDen_ge (nu : ℝ) {eta : ℝ} (he : 0 < eta) (w : ℝ × ℝ) (x : ℝ) :
    eta ≤ polarDen nu eta w x := by
  have h₁ : 1 ≤ sqrt (1+(w.1*x)^2) := one_le_sqrt.mpr (by nlinarith [sq_nonneg (w.1*x)])
  have h₂ : eta ≤ max eta w.2 + (cosh (nu*(2*arsinh (w.1*x))) - 1) := by
    linarith [le_max_left eta w.2,one_le_cosh (nu*(2*arsinh (w.1*x)))]
  simpa [polarDen] using mul_le_mul h₁ h₂ he.le (sqrt_nonneg _)

/-- The full-line Gaussian average for one pole. Evenness has already
absorbed the factor two of the half-line change of variables. -/
def poleAverage (nu eta : ℝ) (w : ℝ × ℝ) : ℝ :=
  (∫ x : ℝ, exp (-x^2) / polarDen nu eta w x) / sqrt π

/-- Changing the artificial floor below the gap has no effect. -/
theorem poleAverage_floor {nu eta t d : ℝ} (he : eta ≤ d) (hd : 0 ≤ d) :
    poleAverage nu eta (t,d) = poleAverage nu 0 (t,d) := by
  simp only [poleAverage,polarDen, max_eq_right he,max_eq_right hd]

/-- The Gaussian average is jointly continuous in the scale (including
zero) and the pole gap, with a fixed strictly positive floor. -/
theorem continuous_poleAverage (nu : ℝ) {eta : ℝ} (he : 0 < eta) :
    Continuous (poleAverage nu eta) := by
  let f : (ℝ × ℝ) → ℝ → ℝ := fun w x => exp (-x^2) / polarDen nu eta w x
  have hden : Continuous (fun v : (ℝ × ℝ) × ℝ => polarDen nu eta v.1 v.2) := by
    unfold polarDen
    apply Continuous.mul
    · exact Real.continuous_sqrt.comp (continuous_const.add
        ((continuous_fst.fst.mul continuous_snd).pow 2))
    · apply Continuous.add
      · exact continuous_const.max continuous_fst.snd
      · apply Continuous.sub
        · exact Real.continuous_cosh.comp (continuous_const.mul (continuous_const.mul
            (Real.continuous_arsinh.comp (continuous_fst.fst.mul continuous_snd))))
        · exact continuous_const
  have hf : Continuous (fun v : (ℝ × ℝ) × ℝ => f v.1 v.2) := by
    apply Continuous.div (by fun_prop) hden
    intro v
    exact (he.trans_le (polarDen_ge nu he v.1 v.2)).ne'
  have hg : Integrable (fun x : ℝ => exp (-x^2)/eta) := by
    have h : Integrable (fun x : ℝ => exp (-x^2)) := by
      simpa using integrable_exp_neg_mul_sq (b := (1:ℝ)) one_pos
    simpa only [div_eq_mul_inv] using h.mul_const eta⁻¹
  have hb (w : ℝ × ℝ) (x : ℝ) : ‖f w x‖ ≤ exp (-x^2)/eta := by
    have hden' := polarDen_ge nu he w x
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (exp_nonneg _) (he.le.trans hden'))]
    exact div_le_div_of_nonneg_left (exp_nonneg _) he hden'
  have hc : Continuous (fun w => ∫ x, f w x) := by
    rw [continuous_iff_continuousAt]
    intro w
    apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => exp (-x^2)/eta)
    · exact .of_forall fun v => (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact .of_forall fun v => ae_of_all _ (hb v)
    · exact hg
    · exact ae_of_all _ fun x => (hf.comp (continuous_id.prodMk continuous_const)).continuousAt
  unfold poleAverage
  exact hc.div_const _

/-- The exact mass at scale zero is the reciprocal optical denominator,
not its square or its half. -/
theorem poleAverage_zero (nu eta d : ℝ) :
    poleAverage nu eta (0,d) = (max eta d)⁻¹ := by
  have hg : (∫ x : ℝ, exp (-x^2)) = sqrt π := by simpa using integral_gaussian (1:ℝ)
  have hpi := (sqrt_pos.mpr pi_pos).ne'
  simp [poleAverage,polarDen,div_eq_mul_inv,mul_comm]
  rw [integral_const_mul,hg]
  field_simp [hpi]

/-- Sum of the two signs coming from a single cosine phase. -/
def averagedPair (nu eta t beta : ℝ) : ℝ :=
  sin (nu*(π+beta))*poleAverage nu eta (t,1-cos (nu*(π+beta))) +
  sin (nu*(π-beta))*poleAverage nu eta (t,1-cos (nu*(π-beta)))

/-- Remaining angular density of the two-wall crossing after subtraction
of the direct and two single-wall images. -/
def averagedDensity (nu eta t p q : ℝ) : ℝ :=
  (nu/2)*(averagedPair nu eta t (p+q)-averagedPair nu eta t (p-q))

theorem continuous_averagedDensity (nu : ℝ) {eta : ℝ} (he : 0 < eta) :
    Continuous (fun x : ℝ × ℝ × ℝ => averagedDensity nu eta x.1 x.2.1 x.2.2) := by
  have hav := continuous_poleAverage nu he
  unfold averagedDensity averagedPair
  fun_prop (disch := assumption)

private theorem averagedPair_endpoint {nu eta b : ℝ} (he : 0 < eta)
    (hp : eta ≤ 1-cos (nu*(π+b))) (hm : eta ≤ 1-cos (nu*(π-b))) :
    averagedPair nu eta 0 b = 2*sin (π*nu)/(cos (nu*b)-cos (π*nu)) := by
  have ap : nu*(π+b) = π*nu+nu*b := by ring
  have am : nu*(π-b) = π*nu-nu*b := by ring
  rw [ap] at hp
  rw [am] at hm
  have h₁ := he.trans_le hp
  have h₂ := he.trans_le hm
  simpa [averagedPair,poleAverage_zero,ap,am,max_eq_right hp,max_eq_right hm,
    div_eq_mul_inv] using
    (angular_endpoint h₁.ne' h₂.ne' (endpoint_guard h₁ h₂))

theorem averagedDensity_endpoint {nu eta p q : ℝ} (he : 0 < eta)
    (hg : eta ≤ opticalGap nu p q) :
    averagedDensity nu eta 0 p q = wedgeDensity nu p q := by
  simp only [opticalGap,le_min_iff] at hg
  rw [averagedDensity,averagedPair_endpoint he hg.1.1 hg.1.2,
    averagedPair_endpoint he hg.2.1 hg.2.2,wedgeDensity]
  simp only [div_eq_mul_inv]; ring

/-- The uniform optical cutoff can be dropped after estimation: the
denominator floor was never a regularization of the physical kernel. -/
theorem averagedDensity_floor {nu eta t p q : ℝ} (he : 0 < eta)
    (hg : eta ≤ opticalGap nu p q) :
    averagedDensity nu 0 t p q = averagedDensity nu eta t p q := by
  simp only [opticalGap,le_min_iff] at hg
  simp only [averagedDensity,averagedPair,
    poleAverage_floor hg.1.1 (he.le.trans hg.1.1),
    poleAverage_floor hg.1.2 (he.le.trans hg.1.2),
    poleAverage_floor hg.2.1 (he.le.trans hg.2.1),
    poleAverage_floor hg.2.2 (he.le.trans hg.2.2)]

/-- At scale t near zero convergence is uniform on the two closed
optical windows, rather than only along the central rays. -/
theorem averagedDensity_uniform (D : PlanarBlock) (U : OpticalWindows D)
    {e : ℝ} (he : 0 < e) :
    ∃ delta > (0:ℝ), ∀ t, 0 ≤ t → t < delta →
      ∀ p ∈ Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi),
      ∀ q ∈ Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi),
      |averagedDensity D.nu 0 t p q-wedgeDensity D.nu p q| < e := by
  obtain ⟨eta,hEta,hguard⟩ := opticalGap_uniform D U
  let P := Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi)
  let Q := Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi)
  have hk : IsCompact (Icc (0:ℝ) 1 ×ˢ (P ×ˢ Q)) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨d,hd,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous (continuous_averagedDensity D.nu hEta).continuousOn) e he
  refine ⟨min 1 d,lt_min one_pos hd,?_⟩
  intro t ht htd p hp q hq
  have hg := hguard p hp q hq
  rw [averagedDensity_floor hEta hg,← averagedDensity_endpoint hEta hg]
  have ht' := lt_min_iff.mp htd
  simpa [Real.dist_eq] using hclose (t,p,q) ⟨⟨ht,ht'.1.le⟩,hp,hq⟩
    (0,p,q) ⟨⟨le_rfl,zero_le_one⟩,hp,hq⟩ (by
      simpa only [dist_prod_same_right,Real.dist_eq,sub_zero,abs_of_nonneg ht] using ht'.2)

end HearingTetrahedra.GermFormula.BlockAmplitude
