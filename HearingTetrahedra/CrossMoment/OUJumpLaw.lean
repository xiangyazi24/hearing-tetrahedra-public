import HearingTetrahedra.CrossMoment.OUKilledDyadic
import HearingTetrahedra.CrossMoment.OUGridLaw
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace HearingTetrahedra.CrossMoment.OUJumpLaw
open OUGaussianKernel OUKilledDyadic

private lemma pdf_two (m y : Plane) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianPDF (m 0) v (y 0) * gaussianPDF (m 1) v (y 1) =
    ENNReal.ofReal (normal v (fun i ↦ y i-m i)) := by
  change ENNReal.ofReal (gaussianPDFReal _ _ _) * ENNReal.ofReal (gaussianPDFReal _ _ _) = _
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  apply congrArg ENNReal.ofReal
  let r := Real.sqrt (2*Real.pi*(v:ℝ))
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hr : r*r = 2*Real.pi*(v:ℝ) := Real.mul_self_sqrt (by positivity)
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcoef : r⁻¹*r⁻¹ = (2*Real.pi*(v:ℝ))⁻¹ := by rw [← hr]; field_simp [hr0]
  let u := (y 0-m 0)^2
  let z := (y 1-m 1)^2
  change (r⁻¹*Real.exp (-u/(2*v)))*(r⁻¹*Real.exp (-z/(2*v))) = _
  unfold normal OUGaussianKernel.sq
  simp only [Fin.sum_univ_two]
  change _ = Real.exp (-(u+z)/(2*v))/(2*Real.pi*v)
  calc
    _ = (r⁻¹*r⁻¹)*Real.exp (-u/(2*v) + -z/(2*v)) := by rw [Real.exp_add]; ring
    _ = _ := by rw [hcoef,show -u/(2*(v:ℝ)) + -z/(2*v) = -(u+z)/(2*v) by ring,
      div_eq_mul_inv (Real.exp _),mul_comm]

theorem gaussian_pi_density (m : Plane) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun i ↦ gaussianReal (m i) v) =
      (volume : Measure Plane).withDensity (fun y ↦ ENNReal.ofReal (normal v (fun i ↦ y i-m i))) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  let g := fun p : ℝ × ℝ ↦ gaussianPDF (m 0) v p.1 * gaussianPDF (m 1) v p.2
  have hG : Measurable g := ((measurable_gaussianPDF _ _).comp measurable_fst).mul
    ((measurable_gaussianPDF _ _).comp measurable_snd)
  have h0 : MeasurePreserving e (volume : Measure Plane) (volume : Measure (ℝ × ℝ)) :=
    volume_preserving_piFinTwo _
  have h1 : MeasurePreserving e (Measure.pi (fun i ↦ gaussianReal (m i) v))
      ((gaussianReal (m 0) v).prod (gaussianReal (m 1) v)) := measurePreserving_piFinTwo _
  apply e.measurableEmbedding.map_injective
  rw [h1.map_eq,gaussianReal_of_var_ne_zero _ hv,gaussianReal_of_var_ne_zero _ hv,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  ext S hS
  rw [Measure.map_apply e.measurable hS,withDensity_apply _ (e.measurable hS),withDensity_apply _ hS]
  calc
    _ = ∫⁻ y in e ⁻¹' S, g (e y) := (h0.setLIntegral_comp_preimage hS hG).symm
    _ = _ := lintegral_congr (fun y ↦ pdf_two m y hv)

private lemma affine1 (a b : ℝ) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ a+b*z) =
      gaussianReal a (⟨b^2,sq_nonneg b⟩ : ℝ≥0) := by
  change (gaussianReal 0 1).map ((fun y : ℝ ↦ a+y) ∘ (fun z : ℝ ↦ b*z)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp
  rfl

theorem jump_map {h : ℝ} (hh : 0 < h) (x : Plane) :
    OUStopped.noise.map (OUStopped.jump h x) =
      (volume : Measure Plane).withDensity (fun y ↦ free h x y) := by
  let a := Real.exp (-h)
  let b := Real.sqrt (1-Real.exp (-2*h))
  let v : ℝ≥0 := ⟨b^2,sq_nonneg b⟩
  have ha : a < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have hp : 0 < 1-a^2 := variance_pos (Real.exp_pos _) ha
  have h2 : Real.exp (-2*h) = a^2 := by
    rw [pow_two,← Real.exp_add]; congr 1; ring
  have hv : (v:ℝ) = 1-a^2 := by
    change (Real.sqrt (1-Real.exp (-2*h)))^2 = _
    rw [h2,Real.sq_sqrt hp.le]
  have hv0 : v ≠ 0 := by
    intro H
    have Z : (v:ℝ) = 0 := by simp [H]
    linarith
  let f := fun (i : Fin 2) (z : ℝ) ↦ a*x i+b*z
  have hf (i) : Measurable (f i) := by dsimp [f]; fun_prop
  have he (i) : (gaussianReal 0 1).map (f i) = gaussianReal (a*x i) v := affine1 _ _
  let (i : Fin 2) : SigmaFinite ((gaussianReal 0 1).map (f i)) := by rw [he i]; infer_instance
  change (Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)).map (fun z i ↦ f i (z i)) = _
  rw [Measure.pi_map_pi (fun i ↦ (hf i).aemeasurable)]
  simp_rw [he]
  rw [gaussian_pi_density _ hv0]
  apply congrArg (fun g : Plane → ℝ≥0∞ ↦ (volume : Measure Plane).withDensity g)
  funext y
  change ENNReal.ofReal (normal (v:ℝ) (fun i ↦ y i-a*x i)) =
    ENNReal.ofReal (normal (1-a^2) (fun i ↦ y i-a*x i))
  rw [hv]

theorem jump_lintegral {h : ℝ} (hh : 0 < h) (x : Plane) {f : Plane → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ q, f (OUStopped.jump h x q) ∂OUStopped.noise) = ∫⁻ z, free h x z * f z := by
  have H : Measurable (OUStopped.jump h x) := by unfold OUStopped.jump; fun_prop
  have hm : Measurable (fun z ↦ free h x z) := by unfold free density normal OUGaussianKernel.sq; fun_prop
  calc
    _ = ∫⁻ z, f z ∂OUStopped.noise.map (OUStopped.jump h x) := lintegral_comp hf H
    _ = _ := by rw [jump_map hh,lintegral_withDensity_eq_lintegral_mul _ hm hf]; rfl

end HearingTetrahedra.CrossMoment.OUJumpLaw
