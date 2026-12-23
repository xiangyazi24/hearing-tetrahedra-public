import HearingTetrahedra.CrossMoment.BridgeInnovations
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace HearingTetrahedra.CrossMoment.BridgeTriangularDensity
open BridgeInnovations

/-- The earlier centered value; at the first step it is the pinned initial zero. -/
def previous {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then 0 else z ⟨i.val-1,by omega⟩

private def lower {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
  if i.val = 0 then 0 else if j = ⟨i.val-1,by omega⟩ then a i else 0

private def M {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := 1-lower a

/-- The explicit observation-to-innovation map. -/
def difference {n : ℕ} (a z : Fin n → ℝ) (i : Fin n) : ℝ := z i - a i*previous z i

private theorem matrix_action {n : ℕ} (a z : Fin n → ℝ) :
    Matrix.toLin' (M a) z = difference a z := by
  rw [Matrix.toLin'_apply,M,Matrix.sub_mulVec,Matrix.one_mulVec]
  funext i
  change z i - (∑ j : Fin n, lower a i j*z j) = _
  by_cases h : i.val = 0 <;> simp [difference,lower,previous,h,ite_mul]

private theorem determinant {n : ℕ} (a : Fin n → ℝ) : (M a).det = 1 := by
  classical
  have lower_tri : (M a).IsLowerTriangular := by
    intro i j hij
    have h : i < j := hij
    have hn : i ≠ j := ne_of_lt h
    have hj : j ≠ (⟨i.val-1,by omega⟩ : Fin n) := by
      intro he; have := congrArg Fin.val he; simp only at this; omega
    simp [M,lower,hn,hj]
  rw [Matrix.det_of_isLowerTriangular _ lower_tri]
  apply Finset.prod_eq_one
  intro i hi
  by_cases h : i.val = 0
  · simp [M,lower,h]
  · have hn : i ≠ (⟨i.val-1,by omega⟩ : Fin n) := by
      intro he; have := congrArg Fin.val he; simp only at this; omega
    simp [M,lower,h,hn]

/-- The triangular innovation map preserves Lebesgue volume. -/
theorem difference_preserving {n : ℕ} (a : Fin n → ℝ) :
    MeasurePreserving (difference a) (volume : Measure (Fin n → ℝ)) volume := by
  have hn : (M a).det ≠ 0 := (determinant a).trans_ne one_ne_zero
  have hm : Measurable (difference a) := by
    apply measurable_pi_iff.mpr; intro i
    by_cases h : i.val=0 <;> simp [difference,previous,h] <;> fun_prop
  refine ⟨hm,?_⟩
  have he : (fun z ↦ Matrix.toLin' (M a) z) = difference a := funext (matrix_action a)
  simpa only [he,determinant,inv_one,abs_one,ENNReal.ofReal_one,one_smul] using
    Real.map_matrix_volume_pi_eq_smul_volume_pi hn

private theorem difference_injective {n : ℕ} (a : Fin n → ℝ) : Function.Injective (difference a) := by
  have hi := Matrix.mulVec_injective_iff.mpr ((M a).linearIndependent_cols_of_det_ne_zero
    ((determinant a).trans_ne one_ne_zero))
  intro x y he
  apply hi
  simpa only [← Matrix.toLin'_apply,matrix_action] using he

/-- Joint real density of independent positive-variance scalar Gaussians. -/
def pdf {n : ℕ} (v : Fin n → ℝ≥0) (z : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, gaussianPDFReal 0 (v i) (z i))

private theorem pdf_measurable {n : ℕ} (v : Fin n → ℝ≥0) : Measurable (pdf v) := by
  unfold pdf; fun_prop

theorem product_density {n : ℕ} (v : Fin n → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    Measure.pi (fun i ↦ gaussianReal 0 (v i)) =
      (volume : Measure (Fin n → ℝ)).withDensity (pdf v) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  let μ (i : Fin n) := (volume : Measure ℝ).restrict (s i)
  have hsub : (volume : Measure (Fin n → ℝ)).restrict (univ.pi s) = Measure.pi μ :=
    Measure.restrict_pi_pi (fun _ : Fin n ↦ (volume : Measure ℝ)) s
  rw [hsub]
  let f (i : Fin n) := gaussianPDFReal 0 (v i)
  have hi (i : Fin n) : Integrable (f i) (μ i) := (integrable_gaussianPDFReal 0 (v i)).restrict
  have hnon (i : Fin n) (u : ℝ) : 0 ≤ f i u := gaussianPDFReal_nonneg _ _ _
  have hprod : Integrable (fun z : Fin n → ℝ ↦ ∏ i, f i (z i)) (Measure.pi μ) :=
    Integrable.fintype_prod_dep hi
  change (∫⁻ z : Fin n → ℝ, ENNReal.ofReal (∏ i, f i (z i)) ∂Measure.pi μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hprod (.of_forall fun z ↦
    Finset.prod_nonneg (fun i _ ↦ hnon i (z i))),integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg (hnon i))]
  apply Finset.prod_congr rfl
  intro i hi'
  exact (gaussianReal_apply_eq_integral 0 (hv i) (s i)).symm

/-- Pull back the product density along the exact determinant-one innovation
map. The law is identified from its pushed-forward law. -/
theorem law_of_difference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (a : Fin n → ℝ) {Z : Ω → Fin n → ℝ} (hm : AEMeasurable Z P)
    (v : Fin n → ℝ≥0) (hv : ∀ i, v i ≠ 0)
    (he : P.map (difference a ∘ Z) = Measure.pi fun i ↦ gaussianReal 0 (v i)) :
    HasLaw Z ((volume : Measure (Fin n → ℝ)).withDensity (fun z ↦ pdf v (difference a z))) P := by
  let d := difference a
  have hd := difference_preserving a
  have hD : MeasurableEmbedding d := hd.measurable.measurableEmbedding (difference_injective a)
  refine ⟨hm,hD.map_injective ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hd.measurable.aemeasurable hm,he,product_density v hv]
  ext S hS
  rw [Measure.map_apply hd.measurable hS,withDensity_apply _ (hd.measurable hS),withDensity_apply _ hS]
  exact (hd.setLIntegral_comp_preimage hS (pdf_measurable v)).symm

/-- Positive variance on an intermediate observation (not the final pinned point). -/
theorem varianceClock_pos {T u v : ℝ≥0} (huv : u < v) (hvT : v < T) :
    0 < 2*clockVar T u v := by
  have h1 : (u:ℝ) < v := by exact_mod_cast huv
  have h2 : (v:ℝ) < T := by exact_mod_cast hvT
  unfold clockVar keep
  exact mul_pos (by norm_num) (mul_pos (sub_pos.mpr h1)
    (div_pos (sub_pos.mpr h2) (sub_pos.mpr (h1.trans h2))))

/-- Joint Lebesgue density at arbitrary ordered interior observations of the
centered variance-two bridge. There is no density for the pinned endpoint. -/
theorem pinned_density {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B P) {n : ℕ}
    (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0) (h0 : t 0 = 0) (hm : StrictMono t) (ht : ∀ k, t k < T) :
    HasLaw (fun w (i : Fin n) ↦ pinned B 0 T (t i.succ) w)
      ((volume : Measure (Fin n → ℝ)).withDensity (fun z ↦ pdf
        (fun i : Fin n ↦ (2*clockVar T (t i.castSucc) (t i.succ)).toNNReal)
        (difference (fun i : Fin n ↦ keep T (t i.castSucc) (t i.succ)) z))) P := by
  let Z (w : Ω) (i : Fin n) := pinned B 0 T (t i.succ) w
  let a (i : Fin n) := keep T (t i.castSucc) (t i.succ)
  have hmZ : AEMeasurable Z P := by
    apply aemeasurable_pi_lambda; intro i
    exact aemeasurable_const.add (aemeasurable_const.mul ((h.aemeasurable _).sub
      (aemeasurable_const.mul (h.aemeasurable T))))
  refine law_of_difference a hmZ _ ?_ ?_
  · intro i
    exact (Real.toNNReal_pos.mpr (varianceClock_pos (hm (Fin.castSucc_lt_succ : i.castSucc < i.succ)) (ht i.succ))).ne'
  · refine (Measure.map_congr ?_).trans (innovation_product h T t hm (fun k ↦ (ht k).le))
    filter_upwards [h.eval_zero_ae_eq_zero] with w hw
    funext i
    have hp : previous (Z w) i = pinned B 0 T (t i.castSucc) w := by
      by_cases hzero : i.val = 0
      · have hi : i.castSucc = 0 := Fin.ext hzero
        simp [previous,hzero,hi,h0,pinned,hw]
      · let j : Fin n := ⟨i.val-1,by omega⟩
        have hj : j.succ = i.castSucc := Fin.ext (by dsimp [j]; omega)
        simp only [previous,if_neg hzero]
        change pinned B 0 T (t j.succ) w = _
        rw [hj]
    change Z w i - a i * previous (Z w) i = _
    rw [hp]
    have H := pinned_step (B := B) 0 (T := T) (u := t i.castSucc) (v := t i.succ) (ht _) w
    dsimp only [a,Z]
    linarith only [H]

end HearingTetrahedra.CrossMoment.BridgeTriangularDensity
