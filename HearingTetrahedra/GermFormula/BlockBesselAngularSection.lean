import HearingTetrahedra.GermFormula.BlockBesselSectionBound
import HearingTetrahedra.CrossMoment.SineDensity

/-! # Angular moments determine the off-diagonal angular section

At every positive fixed radial argument the sine series may be integrated
term by term against the angular modes. Ordinary completeness on
the open interval identifies an arbitrary L² section with the same moments. -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory Real Set Filter
open CrossMoment
open OUProductDensity OUProductBasis
open scoped BigOperators ENNReal

/-- The angular mode is the sine of its order times the angle. -/
theorem angularPart_order (th : ℝ) (k : ℕ) (p : ℝ) :
    angularPart th k p=sin (order th k*p) := by unfold angularPart order;congr 1;ring

private theorem angular_order_real (th : ℝ) (k : ℕ) :
    order th k=(((k:ℝ)+1)*(π/th)) := by unfold order;push_cast;ring

private theorem regular_coeff_summable {th z : ℝ} (ht : 0<th) (hπ : th<π) (hz : 0<z) :
    Summable (fun k : ℕ => regularCoefficient (order th k) z) := by
  let C := exp (z+1+z^2/(4*z))
  have Hg : Summable (fun k : ℕ => C*(1/2:ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_left _
  have hν := (one_le_div ht).mpr hπ.le
  have hk (k : ℕ) : (k:ℝ) ≤ order th k := by rw [angular_order_real]; nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  apply Summable.of_nonneg_of_le (fun k => (regularCoefficient_bound
    ((Nat.cast_nonneg _).trans (hk k)) hz hz).1) _ Hg
  intro k
  have h := (regularCoefficient_bound ((Nat.cast_nonneg _).trans (hk k)) hz hz).2
  rw [show z/(2*z)=1/2 by field_simp] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  simpa using rpow_le_rpow_of_exponent_ge (by norm_num : 0<(1/2:ℝ)) (by norm_num : (1/2:ℝ)≤1) (hk k)

private theorem trig_int (th : ℝ) (j k : ℕ) :
    Integrable (fun q => angularPart th j q*angularPart th k q) (angle th) := by
  apply (show Continuous (fun q => angularPart th j q*angularPart th k q) by
    unfold angularPart;fun_prop).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
  exact Ioo_subset_Icc_self

/-- Fourier sine coefficient including the unnormalized angular area θ/2. -/
theorem regularSineSum_sine_test {th z : ℝ} (ht : 0<th) (hπ : th<π) (hz : 0<z)
    (p : ℝ) (k : ℕ) :
    (∫ q, regularSineSum (π/th) z p q * angularPart th k q ∂angle th) =
      (th/2)*regularCoefficient (order th k) z * angularPart th k p := by
  classical
  let c := fun j : ℕ => regularCoefficient (order th j) z
  let u := fun (j : ℕ) (q : ℝ) => c j * angularPart th j p * (angularPart th j q * angularPart th k q)
  have hc := regular_coeff_summable ht hπ hz
  have hf (j : ℕ) : Integrable (u j) (angle th) := (trig_int th j k).const_mul _
  have hpos (j : ℕ) : 0≤c j := (regularCoefficient_bound (by unfold order;positivity) hz hz).1
  have hb (j : ℕ) (q : ℝ) : ‖u j q‖ ≤ c j := by
    unfold u
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg (hpos j)]
    have A (j:ℕ) (q:ℝ) : |angularPart th j q| ≤ 1 := abs_sin_le_one _
    have B := mul_le_mul (A j q) (A k q) (abs_nonneg _) (by norm_num)
    simp only [one_mul] at B
    exact (mul_le_of_le_one_right (mul_nonneg (hpos j) (abs_nonneg _)) B).trans
      (mul_le_of_le_one_right (hpos j) (A j p))
  have hfin : IsFiniteMeasure (angle th) := ⟨by rw [Measure.restrict_apply_univ];exact measure_Ioo_lt_top⟩
  have := hfin
  have hn : Summable (fun j : ℕ => ∫ q, ‖u j q‖ ∂angle th) := by
    apply Summable.of_nonneg_of_le (fun j => integral_nonneg (fun _ => norm_nonneg _)) _
      (hc.mul_left ((angle th).real univ))
    intro j
    have h := integral_mono (hf j).norm (integrable_const (c j)) (hb j)
    simpa only [integral_const,smul_eq_mul] using h
  have HH := hasSum_integral_of_summable_integral_norm hf hn
  have hu (j : ℕ) : (∫ q, u j q ∂angle th) =
      if j=k then c k*angularPart th k p*(th/2) else 0 := by
    rw [show (∫ q, u j q ∂angle th)=c j*angularPart th j p*
      (∫ q, angularPart th j q * angularPart th k q ∂angle th) by
        simpa only [u] using integral_const_mul (c j*angularPart th j p)
          (fun q => angularPart th j q * angularPart th k q), angular_pair ht j k]
    split_ifs with h
    · subst j;rfl
    · ring
  have hs (q : ℝ) : (∑' j : ℕ, u j q) = regularSineSum (π/th) z p q * angularPart th k q := by
    rw [regularSineSum,← tsum_mul_right]
    apply tsum_congr;intro j
    simp only [u,c,angularPart_order,angular_order_real];ring
  simp_rw [hu] at HH
  calc
    _ = ∫ q, ∑' j, u j q ∂angle th := integral_congr_ae (.of_forall (fun q => (hs q).symm))
    _ = ∑' j : ℕ, if j=k then c k*angularPart th k p*(th/2) else 0 := HH.tsum_eq.symm
    _ = _ := by simp [c];ring

/-- The angular multiplier 4π/θ, not 2π/θ, converts the two-sided
Schläfli fold to its positive-mode sine expansion. -/
theorem angularSection_eq_regular {th z : ℝ} (ht : 0<th) (hπ : th<π) (hz : 0<z)
    (p : ℝ) (H : ℝ → ℝ) (hH : MemLp H 2 (angle th))
    (hs : ∀ k, (∫ q, H q*angularPart th k q ∂angle th) =
       2*π*regularCoefficient (order th k) z*angularPart th k p) :
    H =ᵐ[angle th] fun q => (4*π/th)*regularSineSum (π/th) z p q := by
  let S := fun q => (4*π/th)*regularSineSum (π/th) z p q
  have : IsFiniteMeasure (angle th) := ⟨by rw [Measure.restrict_apply_univ];exact measure_Ioo_lt_top⟩
  have hS : MemLp S 2 (angle th) := by
    apply MemLp.of_bound (show Measurable S by unfold S regularSineSum regularCoefficient;fun_prop).aestronglyMeasurable
      ((4*π/th)*(2*exp (1+5*z/4)))
    apply ae_of_all;intro q
    simpa only [S,norm_mul,Real.norm_of_nonneg (by positivity : 0≤4*π/th)] using
      mul_le_mul_of_nonneg_left (regularSineSum_bound ((one_le_div ht).mpr hπ.le) hz p q) (by positivity : 0≤4*π/th)
  have orth (k : ℕ) : (∫ q, (H q-S q)*angularPart th k q ∂angle th)=0 := by
    have hk : MemLp (angularPart th k) 2 (angle th) := by
      apply MemLp.of_bound (show Measurable (angularPart th k) by unfold angularPart;fun_prop).aestronglyMeasurable 1
      exact .of_forall (fun q => by rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
    simp_rw [sub_mul]
    have hHk : Integrable (fun q => H q*angularPart th k q) (angle th) := hH.integrable_mul hk
    have hSk : Integrable (fun q => S q*angularPart th k q) (angle th) := hS.integrable_mul hk
    rw [integral_sub hHk hSk,hs k]
    have hsep : (∫ q, S q*angularPart th k q ∂angle th) =
        (4*π/th)* ∫ q, regularSineSum (π/th) z p q*angularPart th k q ∂angle th := by
      simp only [S,mul_assoc,integral_const_mul]
    rw [hsep,regularSineSum_sine_test ht hπ hz];field_simp;ring
  have Hzero := SineDensity.real_interval_sine_unique ht (fun q => H q-S q) (hH.sub hS) (fun k => by
    rw [intervalIntegral.integral_of_le ht.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    simpa only [angularPart,mul_comm] using orth k)
  filter_upwards [Hzero] with q hq
  exact sub_eq_zero.mp hq

end HearingTetrahedra.GermFormula.BlockAmplitude
