import HearingTetrahedra.CrossMoment.OUSupMoment
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
namespace HearingTetrahedra.CrossMoment.BrownianDyadicBound
open OUSupMoment

/-- Both horizontal neighbours and each fixed off-grid point can be priced with the same panel. -/
def jump {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (u v : ℕ → ℕ → ℝ≥0) (j i : ℕ) (ω : Ω) :=
  B (u j i) ω-B (v j i) ω

def fee {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (K : ℕ) (u v : ℕ → ℕ → ℝ≥0) (j : ℕ) (ω : Ω) : ℝ :=
  (64:ℝ)^j * ∑ i ∈ Finset.range (K*16^j), |jump B u v j i ω|^6

private theorem jump_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (u v : ℕ → ℕ → ℝ≥0) (j i : ℕ) :
    Integrable (fun ω => |jump B u v j i ω|^6) P := by
  have h : MemLp (B (u j i)-B (v j i)) ((6:ℕ):ℝ≥0∞) P :=
    (hB.hasLaw_sub _ _).hasGaussianLaw.memLp (by simp)
  simpa only [jump,Pi.sub_apply,Real.norm_eq_abs] using h.integrable_norm_pow'

private theorem fee_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (K : ℕ) (u v : ℕ → ℕ → ℝ≥0) (j : ℕ) :
    Integrable (fee B K u v j) P :=
  (integrable_finsetSum _ (fun i _ => jump_int hB u v j i)).const_mul _

private theorem fee_nonneg {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (K : ℕ) (u v : ℕ → ℕ → ℝ≥0) (j : ℕ) (ω : Ω) :
    0 ≤ fee B K u v j ω := by unfold fee; positivity

theorem fee_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (K : ℕ) (u v : ℕ → ℕ → ℝ≥0)
    (hd : ∀ j i, i<K*16^j → (nndist ((u j i:ℝ≥0):ℝ) ((v j i:ℝ≥0):ℝ):ℝ) ≤ (1/16:ℝ)^j) (j : ℕ) :
    (∫ ω, fee B K u v j ω ∂P) ≤ ((K:ℝ)*cNormal 3)*(1/4:ℝ)^j := by
  let C := (((1/16:ℝ)^j)^3)*cNormal 3
  have hstep (i : ℕ) (hi : i<K*16^j) : (∫ ω, |jump B u v j i ω|^6 ∂P) ≤ C := by
    have h := even_moment (hB.hasLaw_sub (u j i) (v j i)) 3
    change (∫ ω, |jump B u v j i ω|^6 ∂P) = _ at h
    rw [h]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hd j i hi) 3) (cNormal_nonneg 3)
  calc
    _ = (64:ℝ)^j*∑ i ∈ Finset.range (K*16^j), ∫ ω, |jump B u v j i ω|^6 ∂P := by
      unfold fee; rw [integral_const_mul,integral_finsetSum _ (fun i _ => jump_int hB u v j i)]
    _ ≤ (64:ℝ)^j*∑ _i ∈ Finset.range (K*16^j), C := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i hi => hstep i (Finset.mem_range.mp hi))) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,C]
      have e : (((1/16:ℝ)^j)^3) = ((1/16:ℝ)^3)^j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm j 3]
      rw [e]
      calc
        _ = ((K:ℝ)*cNormal 3)*(64*16*((1/16:ℝ)^3))^j := by simp only [mul_pow]; ring
        _ = _ := by norm_num

theorem ae_panel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (K : ℕ) (u v : ℕ → ℕ → ℝ≥0)
    (hd : ∀ j i, i<K*16^j → (nndist ((u j i:ℝ≥0):ℝ) ((v j i:ℝ≥0):ℝ):ℝ) ≤ (1/16:ℝ)^j) :
    ∀ᵐ ω ∂P, ∃ A : ℝ, 0 ≤ A ∧ ∀ j i, i<K*16^j → |jump B u v j i ω| ≤ A*(1/2:ℝ)^j := by
  let total := fun ω => ∑' j, ENNReal.ofReal (fee B K u v j ω)
  have hm (j : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (fee B K u v j ω)) P :=
    (fee_int hB K u v j).aemeasurable.ennreal_ofReal
  have hs : Summable (fun j : ℕ => ((K:ℝ)*cNormal 3)*(1/4:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have ht : (∫⁻ ω, total ω ∂P) < ⊤ := by
    dsimp only [total]; rw [lintegral_tsum hm]
    refine (ENNReal.tsum_le_tsum (fun j => ?_)).trans_lt hs.tsum_ofReal_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal (fee_int hB K u v j) (.of_forall (fee_nonneg _ _ _ _ _))]
    exact ENNReal.ofReal_le_ofReal (fee_bound hB K u v hd j)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) ht.ne] with ω hω
  let A := (1+(total ω).toReal)^((6:ℝ)⁻¹)
  have h0 : 0 ≤ 1+(total ω).toReal := by positivity
  have ha : 0 ≤ A := Real.rpow_nonneg h0 _
  have ha6 : A^(6:ℕ)=1+(total ω).toReal := Real.rpow_inv_natCast_pow h0 (by decide : (6:ℕ) ≠ 0)
  refine ⟨A,ha,?_⟩; intro j i hi
  have hsum := Finset.single_le_sum (s:=Finset.range (K*16^j)) (f:=fun k => |jump B u v j k ω|^6)
    (fun _ _ => by positivity) (Finset.mem_range.mpr hi)
  have htop := ENNReal.toReal_mono hω.ne (ENNReal.le_tsum (f:=fun k => ENNReal.ofReal (fee B K u v k ω)) j)
  rw [ENNReal.toReal_ofReal (fee_nonneg _ _ _ _ _ _)] at htop
  have hid : ((2:ℝ)^j)^6=(64:ℝ)^j := by rw [← pow_mul,Nat.mul_comm j,pow_mul]; norm_num
  have he : ((2:ℝ)^j * |jump B u v j i ω|)^6 ≤ A^6 := by
    rw [mul_pow,hid,ha6]
    apply (mul_le_mul_of_nonneg_left hsum (show 0≤(64:ℝ)^j by positivity)).trans
    exact htop.trans (by dsimp [total]; linarith)
  have hfin : (2:ℝ)^j * |jump B u v j i ω| ≤ A := le_of_not_gt fun hh =>
    (not_lt_of_ge he) (pow_lt_pow_left₀ hh ha (by decide : (6:ℕ) ≠ 0))
  have hw : (1/2:ℝ)^j=((2:ℝ)^j)⁻¹ := by rw [one_div,inv_pow]
  rw [hw,← div_eq_mul_inv]; exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hfin)

end HearingTetrahedra.CrossMoment.BrownianDyadicBound
