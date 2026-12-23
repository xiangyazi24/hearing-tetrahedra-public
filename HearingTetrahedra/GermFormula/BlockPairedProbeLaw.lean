import HearingTetrahedra.GermFormula.BlockGaussianTiltProbe
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tilted path arrays and their two independent time halves

Equality is on the full product sigma algebra, not only on cylinder
moments. It is enough to verify the indicated Gram identity, including
off-diagonal entries for probes of different spatial labels.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open WithLp MeasureTheory ProbabilityTheory BridgeLaw
open scoped InnerProductSpace ENNReal
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (b : HilbertBasis ι ℝ H) (g : H)

private theorem centred_probe_char (u : H) :
    (∫ w, Complex.exp (((noise b u w - ⟪g,u⟫_ℝ : ℝ) : ℂ)*Complex.I)
      ∂tiltedNoiseLaw b g) = Complex.exp (-(‖u‖^2 : ℝ)/2) := by
  let m := ⟪g,u⟫_ℝ
  have hm := congrArg (fun μ : Measure ℝ => charFun μ 1) (map_tilted_noise b g u)
  rw [charFun_apply_real,integral_map (Lp.stronglyMeasurable _).measurable.aemeasurable
    (by fun_prop),charFun_gaussianReal] at hm
  simp only [Complex.ofReal_one, one_mul,one_pow,mul_one] at hm
  calc
    _ = ∫ w, Complex.exp (-(m:ℂ)*Complex.I) * Complex.exp (noise b u w*Complex.I)
          ∂tiltedNoiseLaw b g := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun w => by beta_reduce; rw [← Complex.exp_add]; congr 1; push_cast; dsimp [m]; ring
    _ = _ := by
      rw [integral_const_mul,hm,← Complex.exp_add]
      congr 1
      dsimp [m]
      push_cast
      ring

def centredProbes {κ : Type*} (h : κ → H) (w : ι → ℝ) (i : κ) : ℝ :=
  noise b (h i) w - ⟪g,h i⟫_ℝ

def twoHalfProbes {κ : Type*} (l r : κ → H)
    (w : (ι → ℝ) × (ι → ℝ)) (i : κ) : ℝ := noise b (l i) w.1 + noise b (r i) w.2

theorem measurable_centredProbes {κ : Type*} (h : κ → H) : Measurable (centredProbes b g h) :=
  measurable_pi_iff.mpr fun i => (Lp.stronglyMeasurable (noise b (h i))).measurable.sub_const _

theorem measurable_twoHalfProbes {κ : Type*} (l r : κ → H) : Measurable (twoHalfProbes b l r) :=
  measurable_pi_iff.mpr fun _i => ((Lp.stronglyMeasurable _).measurable.comp measurable_fst).add
    ((Lp.stronglyMeasurable _).measurable.comp measurable_snd)

private theorem probe_finite_law {κ : Type*} [Fintype κ] (h l r : κ → H)
    (gram : ∀ i k, ⟪h i,h k⟫_ℝ = ⟪l i,l k⟫_ℝ + ⟪r i,r k⟫_ℝ) :
    (tiltedNoiseLaw b g).map (centredProbes b g h) =
      ((coordLaw ι).prod (coordLaw ι)).map (twoHalfProbes b l r) := by
  classical
  let X := centredProbes b g h
  let Y := twoHalfProbes b l r
  let P := tiltedNoiseLaw b g
  let Q := (coordLaw ι).prod (coordLaw ι)
  have mX : Measurable X := measurable_centredProbes _ _ _
  have mY : Measurable Y := measurable_twoHalfProbes _ _ _
  have mT : Measurable (toLp 2 : (κ → ℝ) → PiLp 2 fun _ : κ => ℝ) :=
    (MeasurableEquiv.toLp 2 (κ → ℝ)).measurable
  have : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map mX.aemeasurable
  have : IsProbabilityMeasure (Q.map Y) := Measure.isProbabilityMeasure_map mY.aemeasurable
  have : IsProbabilityMeasure ((P.map X).map (toLp 2)) := Measure.isProbabilityMeasure_map mT.aemeasurable
  have : IsProbabilityMeasure ((Q.map Y).map (toLp 2)) := Measure.isProbabilityMeasure_map mT.aemeasurable
  change P.map X = Q.map Y
  apply (MeasurableEquiv.toLp 2 (κ → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  let L (v : κ → H) := ∑ i, t i • v i
  have hn : ‖L h‖^2 = ‖L l‖^2+‖L r‖^2 := by
    simp only [← real_inner_self_eq_norm_sq,L,sum_inner,inner_sum,real_inner_smul_left,
      real_inner_smul_right]
    simp_rw [gram,mul_add,Finset.sum_add_distrib]
  have h1 := (withDensity_absolutelyContinuous (coordLaw ι) (tiltWeight b g)).ae_le
    (noise_sum b Finset.univ (fun i => t i) h)
  have hx : ∀ᵐ w ∂P, ⟪toLp 2 (X w),t⟫_ℝ = noise b (L h) w - ⟪g,L h⟫_ℝ := by
    filter_upwards [h1] with w hw
    rw [PiLp.inner_apply,show noise b (L h) w = _ from hw]
    simp only [L,inner_sum,real_inner_smul_right,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change ⟪noise b (h i) w - ⟪g,h i⟫_ℝ,t i⟫_ℝ = _
    rw [HearingTetrahedra.BridgeLaw.inner_real]
    ring
  have h2 := (Measure.quasiMeasurePreserving_fst (μ:=coordLaw ι) (ν:=coordLaw ι)).ae
    (noise_sum b Finset.univ (fun i => t i) l)
  have h3 := (Measure.quasiMeasurePreserving_snd (μ:=coordLaw ι) (ν:=coordLaw ι)).ae
    (noise_sum b Finset.univ (fun i => t i) r)
  have hy : ∀ᵐ w ∂Q, ⟪toLp 2 (Y w),t⟫_ℝ = noise b (L l) w.1 + noise b (L r) w.2 := by
    filter_upwards [h2,h3] with w hw hw'
    rw [PiLp.inner_apply,show noise b (L l) w.1 = _ from hw,
      show noise b (L r) w.2 = _ from hw',← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change ⟪noise b (l i) w.1 + noise b (r i) w.2,t i⟫_ℝ = _
    rw [HearingTetrahedra.BridgeLaw.inner_real]
    ring
  rw [charFun_apply,charFun_apply,integral_map mT.aemeasurable (by fun_prop),
    integral_map mT.aemeasurable (by fun_prop),integral_map mX.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)),integral_map mY.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  calc
    _ = Complex.exp (-(‖L h‖^2 : ℝ)/2) := by
      rw [← centred_probe_char b g (L h)]
      exact integral_congr_ae (hx.mono fun w hw => by beta_reduce; rw [hw])
    _ = (∫ w, Complex.exp (noise b (L l) w*Complex.I) ∂coordLaw ι) *
        (∫ w, Complex.exp (noise b (L r) w*Complex.I) ∂coordLaw ι) := by
      rw [integral_exp_noise,integral_exp_noise,← Complex.exp_add,hn]
      congr 1; push_cast; ring
    _ = _ := by
      rw [← integral_prod_mul]
      apply integral_congr_ae
      filter_upwards [hy] with w hw
      rw [hw,← Complex.exp_add,Complex.ofReal_add,add_mul]

/-- The same complete path-array law for any observation index type.
Finite restrictions suffice in the product sigma algebra. -/
theorem paired_probe_law {κ : Type*} (h l r : κ → H)
    (gram : ∀ i k, ⟪h i,h k⟫_ℝ = ⟪l i,l k⟫_ℝ + ⟪r i,r k⟫_ℝ) :
    (tiltedNoiseLaw b g).map (centredProbes b g h) =
      ((coordLaw ι).prod (coordLaw ι)).map (twoHalfProbes b l r) := by
  let family (I : Finset κ) := ((coordLaw ι).prod (coordLaw ι)).map
    (twoHalfProbes b (fun i : I => l i.val) (fun i : I => r i.val))
  have (I : Finset κ) : IsProbabilityMeasure (family I) :=
    Measure.isProbabilityMeasure_map (measurable_twoHalfProbes _ _ _).aemeasurable
  apply IsProjectiveLimit.unique (P:=family)
  · intro I
    have mi : Measurable (I.restrict : (κ → ℝ) → (I → ℝ)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    rw [Measure.map_map mi (measurable_centredProbes _ _ _)]
    exact probe_finite_law b g (fun i : I => h i.val) (fun i : I => l i.val)
      (fun i : I => r i.val) (fun i k => gram _ _)
  · intro I
    have mi : Measurable (I.restrict : (κ → ℝ) → (I → ℝ)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    rw [Measure.map_map mi (measurable_twoHalfProbes _ _ _)]
    rfl

end HearingTetrahedra.GermFormula.BlockAmplitude
