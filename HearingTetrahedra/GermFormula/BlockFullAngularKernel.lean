import HearingTetrahedra.GermFormula.BlockAngularSchlafliTest
import HearingTetrahedra.GermFormula.BlockDirectImageTest

/-! # The full angular kernel (not just its optical remainder)

The finite image copies and four integrated poles are present before
taking the mode test. The normalized result is one regular
Bessel coefficient in the positive angular order.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real MeasureTheory Set
open CrossMoment.OUProductDensity

/-- Compact direct image before periodization. -/
def compactDirectAngular (z v : ℝ) : ℝ :=
  if |v|<π then exp (z*cos v) else 0

theorem compactDirectAngular_measurable (z : ℝ) :
    Measurable (compactDirectAngular z) := by
  unfold compactDirectAngular
  exact Measurable.ite (measurableSet_lt measurable_id.abs measurable_const)
    (by fun_prop) measurable_const

theorem compactDirectAngular_even (z v : ℝ) :
    compactDirectAngular z (-v)=compactDirectAngular z v := by simp [compactDirectAngular]

theorem compactDirectAngular_support (z : ℝ) :
    Function.support (compactDirectAngular z) ⊆ Ioc (-π) π := by
  intro v hv
  have hv' : |v|<π := by
    by_contra h
    exact hv (by simp [compactDirectAngular,h])
  exact ⟨(abs_lt.mp hv').1,(abs_lt.mp hv').2.le⟩

theorem compactDirectAngular_bound {z : ℝ} (hz : 0≤z) (v : ℝ) :
    ‖compactDirectAngular z v‖ ≤ exp z := by
  unfold compactDirectAngular
  split_ifs
  · rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (cos_le_one v) hz])
  · simp [(exp_pos z).le]

theorem compactDirectAngular_integrable (z : ℝ) : Integrable (compactDirectAngular z) := by
  have he : compactDirectAngular z =
      (Ioo (-π) π).indicator (fun v => exp (z*cos v)) := by
    funext v
    by_cases h : |v|<π
    · simp [compactDirectAngular,h,abs_lt.mp h]
    · have hn : v ∉ Ioo (-π) π := fun hv => h (abs_lt.mpr hv)
      simp [compactDirectAngular,h,hn]
  rw [he,integrable_indicator_iff measurableSet_Ioo]
  exact ((show Continuous (fun v : ℝ => exp (z*cos v)) by fun_prop).integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- Angular dependence of the full killed kernel in the obtuse wedge
window, including the direct and reflected image terms. -/
def blockAngularKernel (th z p q : ℝ) : ℝ :=
  threeCell th (compactDirectAngular z) (p-q) -
    threeCell th (compactDirectAngular z) (p+q) -
    (angularSchlafliJ (π/th) z (p-q)-angularSchlafliJ (π/th) z (p+q))/(2*th)

theorem blockAngularKernel_bound {th z : ℝ} (ht : 0<th) (hz : 0≤z) (p q : ℝ) :
    ‖blockAngularKernel th z p q‖ ≤ 6*exp z+8*exp (-z) := by
  let nu := π/th
  have hn : 0<nu := div_pos pi_pos ht
  have hD (v : ℝ) : ‖threeCell th (compactDirectAngular z) v‖ ≤ 3*exp z := by
    unfold threeCell
    exact ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans
        (add_le_add (compactDirectAngular_bound hz _) (compactDirectAngular_bound hz _)))
       (compactDirectAngular_bound hz _))).trans (by ring_nf; linarith)
  have hJ (v : ℝ) : ‖angularSchlafliJ nu z v‖ ≤ 4*π*exp (-z)/nu := by
    let a := nu*(π+v)
    let b := nu*(π-v)
    obtain ⟨ha,ha'⟩ := angularSignedPole_bound hn hz a
    obtain ⟨hb,hb'⟩ := angularSignedPole_bound hn hz b
    have hv : angularSchlafliJ nu z v =
        ∫ u in Ioi (0:ℝ), angularSignedPole nu z a u +
          angularSignedPole nu z b u := by
      unfold angularSchlafliJ
      apply integral_congr_ae
      filter_upwards with u
      unfold angularSignedPole angularPoleBracket a b
      ring
    rw [hv,integral_add ha.integrableOn hb.integrableOn]
    apply (norm_add_le _ _).trans
    have ha'' := (norm_integral_le_integral_norm (μ:=volume.restrict (Ioi (0:ℝ)))
      (angularSignedPole nu z a)).trans
      ((setIntegral_le_integral ha.norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans ha')
    have hb'' := (norm_integral_le_integral_norm (μ:=volume.restrict (Ioi (0:ℝ)))
      (angularSignedPole nu z b)).trans
      ((setIntegral_le_integral hb.norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans hb')
    exact (add_le_add ha'' hb'').trans (le_of_eq (by ring))
  unfold blockAngularKernel
  apply (norm_sub_le _ _).trans
  rw [norm_div,Real.norm_of_nonneg (show 0≤2*th by positivity)]
  calc
    _ ≤ 6*exp z + (8*π*exp (-z)/nu)/(2*th) := by
      apply add_le_add
      · linarith [(norm_sub_le (threeCell th (compactDirectAngular z) (p-q))
          (threeCell th (compactDirectAngular z) (p+q))).trans
            (add_le_add (hD _) (hD _))]
      · apply div_le_div_of_nonneg_right _ (by positivity)
        exact (norm_sub_le (angularSchlafliJ nu z (p-q))
          (angularSchlafliJ nu z (p+q))).trans
          ((add_le_add (hJ _) (hJ _)).trans (le_of_eq (by ring)))
    _ ≤ _ := by
      dsimp [nu]
      have he : (8*π*exp (-z)/(π/th))/(2*th)=4*exp (-z) := by
        field_simp [ht.ne',pi_pos.ne']; ring
      rw [he]
      linarith [exp_pos (-z)]

/-- The physical sine mode reads the full direct/pole representative.
The only special-function input is the scalar coefficient identity. -/
theorem blockAngularKernel_sine_test (hcoeff : BlockAngularCoefficientIdentity)
    {th z : ℝ} (ht : π<2*th) (htπ : th<π) (hz : 0<z)
    {p : ℝ} (hp : 0≤p) (hp' : p≤th) (k : ℕ) :
    (∫ q, blockAngularKernel th z p q * angularPart th k q ∂angle th) =
      2*π * regularCoefficient (order th k) z * sin (order th k*p) := by
  have hth : 0<th := by linarith [pi_pos]
  have ha : order th k = ((k+1:ℕ):ℝ)*π/th := by unfold order; ring
  have horder : 1<order th k := by
    unfold order
    apply (lt_div_iff₀ hth).mpr
    nlinarith [show (1:ℝ)≤((k+1:ℕ):ℝ) by exact_mod_cast Nat.succ_pos k,
      pi_pos]
  let D := compactDirectAngular z
  have htest (v : ℝ → ℝ) (hv : Measurable v) :
      IntervalIntegrable (fun q => threeCell th D (v q)*sin (order th k*q)) volume 0 th := by
    apply (intervalIntegrable_const (c:=3*exp z)).mono_fun'
      (by
        have hm : Measurable D := compactDirectAngular_measurable z
        unfold threeCell
        exact ((((hm.comp (hv.sub_const _)).add (hm.comp hv)).add (hm.comp (hv.add_const _))).mul
          (by fun_prop)).aestronglyMeasurable)
    filter_upwards with q
    rw [norm_mul,Real.norm_eq_abs (sin (order th k*q))]
    apply (mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)).trans
    unfold threeCell D
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (compactDirectAngular_bound hz.le _) (compactDirectAngular_bound hz.le _)))
      (compactDirectAngular_bound hz.le _)).trans (le_of_eq (by ring)))
  have H := threeCell_sine_test ht hp hp' (compactDirectAngular_even z)
    (compactDirectAngular_integrable z) (compactDirectAngular_support z) (k+1)
    (by simpa [ha] using htest (fun q => p-q) (by fun_prop))
    (by simpa [ha] using htest (fun q => p+q) (by fun_prop))
  rw [← ha] at H
  have esin (q : ℝ) : angularPart th k q = sin (order th k*q) := by
    unfold angularPart order
    congr 1
    ring
  have himg : (∫ v in 0..π, compactDirectAngular z v*cos (order th k*v)) =
      ∫ v in 0..π, exp (z*cos v)*cos (order th k*v) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) π] with v hneq hv
    rw [uIoc_of_le pi_pos.le] at hv
    simp [compactDirectAngular,abs_of_nonneg hv.1.le,lt_of_le_of_ne hv.2 hneq]
  rw [himg] at H
  have hP := schlafliJ_sine_test hth hz.le p k
  have hDint : Integrable (fun q => (threeCell th D (p-q)-threeCell th D (p+q))*
      angularPart th k q) (angle th) := by
    simp_rw [esin,sub_mul]
    have h := (htest (fun q => p-q) (by fun_prop)).sub (htest (fun q => p+q) (by fun_prop))
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hth.le).mp h).mono_set Ioo_subset_Ioc_self
  have hJint : Integrable (fun q =>
      (angularSchlafliJ (π/th) z (p-q)-angularSchlafliJ (π/th) z (p+q))*
      angularPart th k q) (angle th) := by
    -- The integrable double kernel in the preceding module controls its
    -- integrated section; rewrite each finite sum before integration.
    have h := (schlafli_sine_integrable hth hz.le p k).integral_prod_left
    apply h.congr
    filter_upwards with q
    unfold angularSchlafliJ
    have hi (v : ℝ) : IntegrableOn (fun u => exp (-z*cosh u)*angularPoleBracket (π/th) u v)
        (Ioi (0:ℝ)) := by
      let nu := π/th
      have hn : 0<nu := div_pos pi_pos hth
      apply (((angularSignedPole_bound hn hz.le (nu*(π+v))).1.add
        (angularSignedPole_bound hn hz.le (nu*(π-v))).1).integrableOn).congr
      exact Filter.Eventually.of_forall fun u => by
        simp only [Pi.add_apply]
        unfold angularSignedPole angularPoleBracket nu
        ring
    rw [← integral_sub (hi _) (hi _),← integral_mul_const]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by ring
  have eD : (∫ q, (threeCell th D (p-q)-threeCell th D (p+q))*angularPart th k q ∂angle th) =
      2 * sin (order th k*p) * ∫ v in 0..π, exp (z*cos v)*cos (order th k*v) := by
    simp_rw [esin]
    rw [← H,intervalIntegral.integral_of_le hth.le]
    change (∫ q in Ioo 0 th, _) = _
    rw [Measure.restrict_congr_set (μ:=(volume : Measure ℝ)) (Ioo_ae_eq_Ioc (a:=0) (b:=th))]
    try rfl
  have e2 (q : ℝ) : blockAngularKernel th z p q * angularPart th k q =
      (threeCell th D (p-q)-threeCell th D (p+q))*angularPart th k q -
        ((angularSchlafliJ (π/th) z (p-q)-angularSchlafliJ (π/th) z (p+q))*angularPart th k q)/(2*th) := by
    unfold blockAngularKernel D
    try ring
  simp only [e2]
  rw [integral_sub hDint (hJint.div_const _),integral_div,eD,hP]
  rw [show 2*π*regularCoefficient (order th k) z * sin (order th k*p) =
    2*(π*regularCoefficient (order th k) z) * sin (order th k*p) by ring,← hcoeff _ _ horder hz]
  unfold angularCoefficient
  field_simp [hth.ne']; ring

end HearingTetrahedra.GermFormula.BlockAmplitude
