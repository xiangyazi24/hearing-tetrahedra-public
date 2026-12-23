import HearingTetrahedra.CrossMoment.BridgeTriangularDensity
import HearingTetrahedra.CrossMoment.BridgeChainDensity
import Mathlib.MeasureTheory.Group.Measure

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
namespace HearingTetrahedra.CrossMoment.BridgePlanarDensity
open OUGaussianKernel BridgeInnovations BridgeTriangularDensity
abbrev Tape (n : ℕ) := Fin n → ℝ
abbrev Positions (n : ℕ) := Fin n → Plane

/-- Two centered coordinate rows of an array of physical positions. -/
def rows {n : ℕ} (m : Plane) (y : Positions n) : Tape n × Tape n :=
  (fun i ↦ y i 0-m 0, fun i ↦ y i 1-m 1)

private theorem rows_preserving {n : ℕ} (m : Plane) :
    MeasurePreserving (rows (n:=n) m) volume volume := by
  let shift : Positions n := fun _ ↦ m
  have h0 := measurePreserving_sub_right (volume : Measure (Positions n)) shift
  have h1 := volume_preserving_pi (ι := Fin n) (fun _ ↦ volume_preserving_finTwoArrow ℝ)
  have h2 := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
  exact h2.comp (h1.comp h0)

private theorem rows_inj {n : ℕ} (m : Plane) : Function.Injective (rows (n:=n) m) := by
  intro y z h
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  funext i j
  fin_cases j
  · exact sub_left_inj.mp (show y i 0-m 0=z i 0-m 0 from congrFun hl i)
  · exact sub_left_inj.mp (show y i 1-m 1=z i 1-m 1 from congrFun hr i)

def rowPDF {n : ℕ} (a : Tape n) (v : Fin n → ℝ≥0) (z : Tape n) := pdf v (difference a z)

private theorem rowPDF_measurable {n : ℕ} (a : Tape n) (v : Fin n → ℝ≥0) :
    Measurable (rowPDF a v) := by
  have hf : Measurable (pdf v) := by unfold BridgeTriangularDensity.pdf; fun_prop
  exact hf.comp (difference_preserving a).measurable

/-- The physical planar joint law initially expressed as two scalar row densities. -/
theorem law_rows {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B P) {n : ℕ}
    (m : Plane) (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0) (h0 : t 0 = 0)
    (hm : StrictMono t) (ht : ∀ k, t k < T) :
    let a := fun i : Fin n ↦ keep T (t i.castSucc) (t i.succ)
    let v := fun i : Fin n ↦ (2*clockVar T (t i.castSucc) (t i.succ)).toNNReal
    HasLaw (fun (w : Fin 2 → Ω) (i : Fin n) (j : Fin 2) ↦ pinned B (m j) T (t i.succ) (w j))
      ((volume : Measure (Positions n)).withDensity (fun y ↦
        rowPDF a v (rows m y).1 * rowPDF a v (rows m y).2)) (Measure.pi fun _ : Fin 2 ↦ P) := by
  dsimp only
  let : IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure
  let μ := Measure.pi fun _ : Fin 2 ↦ P
  let a := fun i : Fin n ↦ keep T (t i.castSucc) (t i.succ)
  let v := fun i : Fin n ↦ (2*clockVar T (t i.castSucc) (t i.succ)).toNNReal
  let f := rowPDF a v
  let ξ := (volume : Measure (Tape n)).withDensity f
  let X (w : Ω) (i : Fin n) := pinned B 0 T (t i.succ) w
  let Y (w : Fin 2 → Ω) (i : Fin n) (j : Fin 2) := pinned B (m j) T (t i.succ) (w j)
  have hX : HasLaw X ξ P := pinned_density h T t h0 hm ht
  have hXi (i : Fin 2) : HasLaw (fun w : Fin 2 → Ω ↦ X (w i)) ξ μ :=
    hX.comp (measurePreserving_eval (fun _ : Fin 2 ↦ P) i).hasLaw
  have hind := iIndepFun_pi (μ := fun _ : Fin 2 ↦ P) (X := fun _ ↦ X) (fun _ ↦ hX.aemeasurable)
  have hpair := (hind.indepFun (show (0 : Fin 2) ≠ 1 by decide)).hasLaw_prod (hXi 0) (hXi 1)
  have hme : AEMeasurable Y μ := by
    apply aemeasurable_pi_lambda; intro i; apply aemeasurable_pi_lambda; intro j
    refine AEMeasurable.comp_quasiMeasurePreserving (g := fun ω => pinned B (m j) T (t i.succ) ω) ?_
      (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 2 => P) j)
    exact aemeasurable_const.add (aemeasurable_const.mul ((h.aemeasurable _).sub
      (aemeasurable_const.mul (h.aemeasurable T))))
  have hident : rows m ∘ Y = fun w ↦ (X (w 0),X (w 1)) := by
    funext w; apply Prod.ext <;> funext i <;> simp [rows,Y,X,pinned]
  have hd := rows_preserving (n:=n) m
  have hd' := hd.measurable.measurableEmbedding (rows_inj m)
  have hfm := rowPDF_measurable a v
  refine ⟨hme,hd'.map_injective ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hd.measurable.aemeasurable hme,hident,hpair.map_eq]
  change ((volume : Measure (Tape n)).withDensity f).prod (volume.withDensity f) = _
  rw [prod_withDensity hfm hfm]
  ext S hS
  rw [Measure.map_apply hd.measurable hS,withDensity_apply _ (hd.measurable hS),withDensity_apply _ hS]
  exact (hd.setLIntegral_comp_preimage hS ((hfm.comp measurable_fst).mul (hfm.comp measurable_snd))).symm

/-- The selected predecessor is the true spatial start at the first observation. -/
def prior {n : ℕ} (m : Plane) (y : Positions n) (i : Fin n) : Plane :=
  if i.val=0 then m else y ⟨i.val-1,by omega⟩

private theorem one_diff {n : ℕ} (m : Plane) (y : Positions n) (a : Tape n) (i : Fin n) (j : Fin 2) :
    difference a (fun k ↦ y k j-m j) i = y i j - (m j+a i*(prior m y i j-m j)) := by
  by_cases hi : i.val=0 <;> simp [difference,previous,prior,hi]; ring

private theorem pairPDF {v : ℝ≥0} (hv : v ≠ 0) (z : Plane) :
    gaussianPDF 0 v (z 0) * gaussianPDF 0 v (z 1) = ENNReal.ofReal (normal v z) := by
  change ENNReal.ofReal (gaussianPDFReal _ _ _) * ENNReal.ofReal (gaussianPDFReal _ _ _) = _
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  apply congrArg ENNReal.ofReal
  let r := Real.sqrt (2*Real.pi*(v:ℝ))
  have hp : (0:ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hr : r*r = 2*Real.pi*(v:ℝ) := Real.mul_self_sqrt (by positivity)
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcoeff : r⁻¹*r⁻¹ = (2*Real.pi*(v:ℝ))⁻¹ := by rw [← hr]; field_simp [hr0]
  unfold gaussianPDFReal normal OUGaussianKernel.sq
  simp only [sub_zero,Fin.sum_univ_two]
  change (r⁻¹*Real.exp (-(z 0)^2/(2*(v:ℝ)))) *
    (r⁻¹*Real.exp (-(z 1)^2/(2*(v:ℝ)))) = _
  rw [mul_mul_mul_comm,← Real.exp_add,hcoeff,show -(z 0)^2/(2*(v:ℝ)) + -(z 1)^2/(2*(v:ℝ)) =
    -((z 0)^2+(z 1)^2)/(2*(v:ℝ)) by ring]
  ring

/-- Multiply the row densities before changing order of factors. -/
theorem rows_product {n : ℕ} (m : Plane) (y : Positions n) (a : Tape n) (v : Fin n → ℝ≥0)
    (hv : ∀ i, v i ≠ 0) : rowPDF a v (rows m y).1 * rowPDF a v (rows m y).2 =
      ∏ i, ENNReal.ofReal (normal (v i)
        (fun j ↦ y i j - (m j+a i*(prior m y i j-m j)))) := by
  have scalar (z : Tape n) : rowPDF a v z = ∏ i, gaussianPDF 0 (v i) (difference a z i) :=
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg _ _ _)
  rw [scalar,scalar,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [rows,one_diff]
  exact pairPDF (hv i) (fun j => y i j - (m j+a i*(prior m y i j-m j)))

/-- Product of consecutive planar conditional densities on a deterministic array. -/
def arrayDensity {n : ℕ} (m : Plane) (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0)
    (y : Positions n) : ℝ≥0∞ :=
  ∏ i : Fin n, ENNReal.ofReal (BridgeChainDensity.transition
    ((t i.succ:ℝ)-t i.castSucc) ((T:ℝ)-t i.succ) m (prior m y i) (y i))

/-- The finite-dimensional physical bridge law at positive interior times, with
respect to time-major planar Lebesgue volume. -/
theorem law_positions {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B P) {n : ℕ}
    (m : Plane) (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0) (h0 : t 0 = 0)
    (hm : StrictMono t) (ht : ∀ k, t k < T) :
    HasLaw (fun (w : Fin 2 → Ω) (i : Fin n) (j : Fin 2) ↦ pinned B (m j) T (t i.succ) (w j))
      ((volume : Measure (Positions n)).withDensity (arrayDensity m T t))
      (Measure.pi fun _ : Fin 2 ↦ P) := by
  let a (i : Fin n) := keep T (t i.castSucc) (t i.succ)
  let v (i : Fin n) := (2*clockVar T (t i.castSucc) (t i.succ)).toNNReal
  have hv (i : Fin n) := varianceClock_pos (hm (Fin.castSucc_lt_succ : i.castSucc < i.succ)) (ht i.succ)
  have h0v (i : Fin n) : v i ≠ 0 := (Real.toNNReal_pos.mpr (hv i)).ne'
  have hid (y : Positions n) : rowPDF a v (rows m y).1 * rowPDF a v (rows m y).2 =
      arrayDensity m T t y := by
    rw [rows_product m y a v h0v]
    unfold arrayDensity
    apply Finset.prod_congr rfl
    intro i hi
    have ht' := BridgeChainDensity.time_parameters T (t i.castSucc) (t i.succ)
    simp only [BridgeChainDensity.transition,BridgeChainDensity.mean,ht'.1,ht'.2,
      a,v,Real.coe_toNNReal _ (hv i).le]
  have he := law_rows h m T t h0 hm ht
  change HasLaw _ ((volume : Measure (Positions n)).withDensity
    (fun y ↦ rowPDF a v (rows m y).1 * rowPDF a v (rows m y).2)) _ at he
  simpa only [hid] using he

/-- Survival on the interior observations of the same bridge, for an arbitrary
Borel guard, equals its concrete product integral. -/
theorem guard_mass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B P) {n : ℕ}
    (m : Plane) (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0) (h0 : t 0 = 0)
    (hm : StrictMono t) (ht : ∀ k, t k < T) {D : Set Plane} (hD : MeasurableSet D) :
    (Measure.pi fun _ : Fin 2 ↦ P) {w | ∀ i : Fin n,
      (fun j : Fin 2 ↦ pinned B (m j) T (t i.succ) (w j)) ∈ D} =
      ∫⁻ y in Set.univ.pi (fun _ : Fin n ↦ D), arrayDensity m T t y := by
  let S := Set.univ.pi (fun _ : Fin n ↦ D)
  have hS : MeasurableSet S := MeasurableSet.univ_pi (fun _ ↦ hD)
  have e : (Measure.pi fun _ : Fin 2 ↦ P) {w | (fun i j ↦ pinned B (m j) T (t i.succ) (w j)) ∈ S} =
      ((volume : Measure (Positions n)).withDensity (arrayDensity m T t)) S :=
    (law_positions h m T t h0 hm ht).measure_eq (p := fun y ↦ y ∈ S) hS
  rw [withDensity_apply _ hS] at e
  simpa only [S,Set.mem_univ_pi] using e

end HearingTetrahedra.CrossMoment.BridgePlanarDensity
