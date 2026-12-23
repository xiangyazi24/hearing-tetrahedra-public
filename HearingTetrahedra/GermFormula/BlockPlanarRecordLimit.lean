import HearingTetrahedra.GermFormula.BlockCellLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Time averaging for planar crossings

Lebesgue integration of an exact step function averages all n physical
cells with factor 1/n. The positive-width central fraction is exactly
one half, not an endpoint multiplicity.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory Set Filter Real BridgeLaw
open scoped ENNReal Topology BigOperators

private def span (n j : ℕ) : Set ℝ := Ico ((j:ℝ)/n) (((j:ℝ)+1)/n)
private def ticks (n : ℕ) (t : ℝ) : ℕ := ⌊t*(n:ℝ)⌋₊
private def clockSum (f : ℕ → ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (span n j).indicator (fun _ => f n j) t

private theorem span_iff {n j : ℕ} (hn : 0<n) {t : ℝ} (ht : 0≤t) :
    t∈span n j ↔ ticks n t=j := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  change ((j:ℝ)/n≤t ∧ t<((j:ℝ)+1)/n) ↔ _
  rw [div_le_iff₀ hnr,lt_div_iff₀ hnr,ticks,Nat.floor_eq_iff (mul_nonneg ht hnr.le)]

private theorem tick_lt {n : ℕ} (hn : 0<n) {t : ℝ} (ht : t ∈ Ico 0 1) : ticks n t<n := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  apply (Nat.floor_lt (mul_nonneg ht.1 hp.le)).mpr
  simpa using mul_lt_mul_of_pos_right ht.2 hp

private theorem sum_at_tick (f : ℕ → ℕ → ℝ) {n : ℕ} (hn : 0<n) {t : ℝ}
    (ht : t∈Ico 0 1) : clockSum f n t = f n (ticks n t) := by
  unfold clockSum
  rw [Finset.sum_eq_single (ticks n t)]
  · rw [indicator_of_mem ((span_iff hn ht.1).mpr rfl)]
  · intro j _ hj
    exact indicator_of_notMem (fun hm => hj ((span_iff hn ht.1).mp hm).symm) _
  · simp [Finset.mem_range.mpr (tick_lt hn ht)]

private theorem sum_outside (f : ℕ → ℕ → ℝ) {n : ℕ} {t : ℝ} (ht : t∉Ico 0 1) :
    clockSum f n t = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  apply indicator_of_notMem
  intro hm
  have hj' := Finset.mem_range.mp hj
  have hp : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  apply ht
  constructor
  · exact (div_nonneg (Nat.cast_nonneg _) hp.le).trans hm.1
  · apply hm.2.trans_le
    rw [div_le_one hp]
    exact_mod_cast hj'

private theorem tick_limits (t : ℝ) (ht : 0<t) (hu : t<1) :
    Tendsto (fun n => ticks n t) atTop atTop ∧
    Tendsto (fun n => n-ticks n t) atTop atTop ∧
    Tendsto (fun n : ℕ => (ticks n t:ℝ)/n) atTop (𝓝 t) := by
  have hJ (n : ℕ) : (ticks n t:ℝ) ≤ t*n := Nat.floor_le (mul_nonneg ht.le (Nat.cast_nonneg _))
  have hU (n : ℕ) : t*n < (ticks n t:ℝ)+1 := Nat.lt_floor_add_one _
  have hle (n:ℕ) : ticks n t ≤ n := by
    rcases n with _|n
    · simp [ticks]
    · exact (tick_lt (by omega) ⟨ht.le,hu⟩).le
  refine ⟨tendsto_atTop.mpr (fun M => ?_),tendsto_atTop.mpr (fun M => ?_),?_⟩
  · obtain ⟨b,hb⟩ := exists_nat_gt ((M:ℝ)/t)
    filter_upwards [eventually_ge_atTop b] with n hn
    apply (Nat.le_floor_iff (mul_nonneg ht.le (Nat.cast_nonneg n))).mpr
    have hh := (div_lt_iff₀ ht).mp (hb.trans_le (Nat.cast_le.mpr hn))
    linarith
  · obtain ⟨b,hb⟩ := exists_nat_gt ((M:ℝ)/(1-t))
    filter_upwards [eventually_ge_atTop b] with n hn
    have hh := (div_lt_iff₀ (sub_pos.mpr hu)).mp (hb.trans_le (Nat.cast_le.mpr hn))
    have hl : (M:ℝ)+ticks n t ≤ n := by nlinarith only [hh,hJ n]
    have hg : M+ticks n t ≤ n := by exact_mod_cast hl
    omega
  · have hi : Tendsto (fun n:ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun n:ℕ => t-(n:ℝ)⁻¹) atTop (𝓝 t) by simpa using tendsto_const_nhds.sub hi)
      tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hp : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
      apply (le_div_iff₀ hp).mpr
      rw [sub_mul,inv_mul_cancel₀ hp.ne']
      linarith [hU n]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      apply (div_le_iff₀ (by exact_mod_cast (by omega : 0<n))).mpr
      exact hJ n

private theorem piece_integrable (f : ℕ → ℕ → ℝ) (n j : ℕ) :
    Integrable ((span n j).indicator (fun _ => f n j)) volume := by
  apply (integrableOn_const ?_).integrable_indicator measurableSet_Ico
  rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top

private theorem clockSum_integral (f : ℕ → ℕ → ℝ) {n : ℕ} (hn : 0<n) :
    (∫ t, clockSum f n t) = (∑ j ∈ Finset.range n, f n j)/(n:ℝ) := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  unfold clockSum
  rw [integral_finsetSum _ (fun j _ => piece_integrable f n j),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold span
  rw [integral_indicator_const _ measurableSet_Ico,measureReal_def,Real.volume_Ico,
    show (((j:ℝ)+1)/n-j/n) = (n:ℝ)⁻¹ by field_simp; ring]
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- A bounded triangular array whose value along macroscopic interior
cuts stabilizes to A on the central half and 0 outside has average A/2. -/
theorem clock_average {f : ℕ → ℕ → ℝ} {A M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n j, ‖f n j‖ ≤ M)
    (hrow : ∀ t : ℝ, 0<t → t<1 → t≠1/4 → t≠3/4 →
      Tendsto (fun n => f n (ticks n t)) atTop (𝓝 (if t∈Ioo (1/4) (3/4) then A else 0))) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f n j)/(n:ℝ)) atTop (𝓝 (A/2)) := by
  classical
  let B := (Ico (0:ℝ) 1).indicator (fun _ => M)
  let L := (Ioo (1/4:ℝ) (3/4)).indicator (fun _ => A)
  have mF (n : ℕ) : AEStronglyMeasurable (clockSum f n) volume :=
    (integrable_finsetSum _ fun j _ => piece_integrable f n j).aestronglyMeasurable
  have mB : Integrable B volume := by
    apply (integrableOn_const ?_).integrable_indicator measurableSet_Ico
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hb (n : ℕ) : ∀ᵐ t ∂volume, ‖clockSum f n t‖ ≤ B t := by
    apply ae_of_all _
    intro t
    by_cases ht : t∈Ico 0 1
    · rw [show B t = M from indicator_of_mem ht _]
      rcases n with _|n
      · simpa [clockSum] using hM
      · rw [sum_at_tick f (by omega) ht]; exact hbound _ _
    · rw [sum_outside f ht,show B t = 0 from indicator_of_notMem ht _,norm_zero]
  have he (s : ℝ) : ∀ᵐ t : ℝ ∂volume, t≠s := by rw [ae_iff]; simp
  have hlim : ∀ᵐ t ∂volume, Tendsto (fun n => clockSum f n t) atTop (𝓝 (L t)) := by
    filter_upwards [he 0,he (1/4),he (3/4)] with t h0 h1 h2
    by_cases ht : t∈Ico 0 1
    · have hh := hrow t (lt_of_le_of_ne ht.1 h0.symm) ht.2 h1 h2
      have hh' := hh.congr' ((eventually_ge_atTop 1).mono fun n (hn : 1 ≤ n) =>
        (sum_at_tick f (by omega) ht).symm)
      convert hh' using 2
      simp only [L,indicator_apply]
    · have hT : t∉Ioo (1/4) (3/4) := by
        rintro ⟨hl,hr⟩; apply ht; constructor <;> linarith
      simpa only [sum_outside f ht,show L t = 0 from indicator_of_notMem hT _] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have hh := tendsto_integral_of_dominated_convergence B mF mB hb hlim
  have hL : (∫ t, L t) = A/2 := by
    rw [show (∫ t, L t) = _ from integral_indicator_const A measurableSet_Ioo,
      measureReal_def,Real.volume_Ioo]
    norm_num [smul_eq_mul]; ring
  rw [hL] at hh
  exact hh.congr' ((eventually_ge_atTop 1).mono fun n hn => clockSum_integral f (by omega))

/-- Record-side crossing evaluation on the original one-path probability
law. There are no coupling, Fourier, or uniform-integrability hypotheses. -/
theorem planarRecordLimit : PlanarRecordLimit := by
  intro D U
  refine ⟨planar_amplitude_ne_top D,crossingMass_ne_top D U,?_⟩
  obtain ⟨M,hM,hMb⟩ := normalizedCell_bounded D U
  let f := fun n j => (normalizedCell D U n j).toReal
  have hf (n j : ℕ) : normalizedCell D U n j ≠ ⊤ := ne_top_of_le_ne_top hM (hMb n j)
  have hfb (n j : ℕ) : ‖f n j‖ ≤ M.toReal := by
    simpa [f,Real.norm_of_nonneg ENNReal.toReal_nonneg] using ENNReal.toReal_mono hM (hMb n j)
  have ha := clock_average ENNReal.toReal_nonneg hfb
    (A:=D.amplitude.toReal) (fun t ht ht' he he' => by
      let J := fun n => ticks n t
      let K := fun n => n-J n
      have hle (n:ℕ) : J n≤n := by cases n with
        | zero => simp [J,ticks]
        | succ n => exact (tick_lt (by omega) ⟨ht.le,ht'⟩).le
      have hs (n:ℕ) : J n+K n=n := by
        have := hle n
        dsimp [K]; omega
      obtain ⟨hj,hk,hfrac⟩ := tick_limits t ht ht'
      have hr := normalizedCell_tendsto D U (j:=J) (k:=K) hs hj hk ht ht' he he' hfrac
      by_cases h : t∈Ioo (1/4) (3/4)
      · simpa only [f,if_pos h,Function.comp_def] using (ENNReal.tendsto_toReal (planar_amplitude_ne_top D)).comp
          (by simpa only [if_pos h] using hr)
      · simpa only [f,if_neg h,ENNReal.toReal_zero,Function.comp_def] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (by simpa only [if_neg h] using hr))
  apply ha.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [crossingMass_eq_normalized_sum D U (by omega : 0<n),ENNReal.toReal_sum (fun j _ => hf n j)]
end HearingTetrahedra.GermFormula.BlockAmplitude
