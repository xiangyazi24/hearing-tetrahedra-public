import HearingTetrahedra.Library.StationaryPhase.DiagonalFresnel
import HearingTetrahedra.Library.StationaryPhase.ReciprocalStationarySymbol

/-! # Uniform stationary phase for a fixed nondegenerate diagonal Hessian

This is the conclusion in a quadratic chart. -/

noncomputable section

open Filter Complex MeasureTheory
open scoped Topology FourierTransform BigOperators SchwartzMap

namespace HearingTetrahedra.StationaryPhase.Diagonal

open DiagonalMoments
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Complex Fresnel coefficient at unit frequency. -/
def leadingFactor (d : ι → ℝ) : ℂ := factor (fun i => I*(d i : ℂ))

/-- The amplitude pairing in a real diagonal Morse coordinate. -/
def stationaryIntegral (d : ι → ℝ) (a : SchwartzMap E ℂ) (k : ℝ) : ℂ :=
  diagPair (fun i => I*(k : ℂ)*(d i : ℂ)) a

/-- Principal complex square roots commute with a positive real scale. -/
private theorem cpow_half_posScale {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : z ≠ 0) :
    (((k : ℝ) : ℂ)*z)^(1/2 : ℂ) = ((k^(1/2 : ℝ) : ℝ):ℂ)*z^(1/2 : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne') hz),
    Complex.log_ofReal_mul hk hz, add_mul, Complex.exp_add, Complex.ofReal_log hk.le,
    ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne'),
    ← Complex.cpow_def_of_ne_zero hz, Complex.ofReal_cpow hk.le]
  norm_num

/-- Frequency scaling of the product of principal Fresnel square roots. -/
private theorem factor_scale (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) {k : ℝ} (hk : 0 < k) :
    factor (fun i => I*(k : ℂ)*(d i : ℂ)) =
      ((k^(-((Fintype.card ι : ℕ):ℝ)/2) : ℝ):ℂ) * leadingFactor d := by
  unfold factor leadingFactor factor
  have hterm (i : ι) : ((Real.pi : ℂ)/(I*(k:ℂ)*(d i:ℂ))) ^ (1/2:ℂ) =
      ((k^(-(1/2 : ℝ)) : ℝ):ℂ) * ((Real.pi:ℂ)/(I*(d i:ℂ)))^(1/2:ℂ) := by
    have hn : I*(d i : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr (hd i))
    have hπ : ((Real.pi:ℂ)/(I*(d i:ℂ))) ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hn
    rw [show (Real.pi : ℂ)/(I*(k:ℂ)*(d i:ℂ)) =
      ((k⁻¹:ℝ):ℂ)*((Real.pi:ℂ)/(I*(d i:ℂ))) by
        push_cast
        field_simp [hn, I_ne_zero, Complex.ofReal_ne_zero.mpr hk.ne',
          Complex.ofReal_ne_zero.mpr (hd i)],
      cpow_half_posScale (inv_pos.mpr hk) hπ, Real.inv_rpow hk.le, ← Real.rpow_neg hk.le]
  simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [← Complex.ofReal_pow, ← Real.rpow_mul_natCast hk.le]
  congr 2
  ring_nf

/-- Exact pairing in the reciprocal parameter. Unlike an undamped Gaussian
transform this statement acts on every Schwartz amplitude. -/
theorem reciprocal_pair (d : ι → ℝ) (hd : ∀ i, d i ≠ 0)
    (a : SchwartzMap E ℂ) {k : ℝ} (hk : 0 < k) :
    stationaryIntegral d a k =
      leadingFactor d * ((k^(-((Fintype.card ι : ℕ):ℝ)/2) : ℝ):ℂ) *
        pair (quad (fun i => Real.pi^2/d i)) (𝓕⁻ a) k⁻¹ := by
  let b (i : ι) := I*(k : ℂ)*(d i : ℂ)
  have hre (i : ι) : (b i).re = 0 := by simp [b, Complex.mul_re, Complex.mul_im]
  have him (i : ι) : (b i).im ≠ 0 := by
    simpa [b, Complex.mul_re, Complex.mul_im] using mul_ne_zero hk.ne' (hd i)
  have hh := chirp_transpose hre him (𝓕⁻ a : SchwartzMap E ℂ)
  rw [FourierTransform.fourier_fourierInv_eq] at hh
  have hp : diagPair (dual b) (𝓕⁻ a : SchwartzMap E ℂ) =
      pair (quad (fun i => Real.pi^2/d i)) (𝓕⁻ a) k⁻¹ := by
    unfold diagPair pair
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change diagKernel (dual b) x * (𝓕⁻ a : SchwartzMap E ℂ) x =
      Complex.exp (((k⁻¹ : ℝ):ℂ) * (I * (quad (fun i => Real.pi^2/d i) x : ℝ))) *
        (𝓕⁻ a : SchwartzMap E ℂ) x
    congr 1
    unfold diagKernel quad dual b
    congr 1
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev, Complex.inv_I]
    ring
  unfold stationaryIntegral
  rw [hh, hp, factor_scale d hd hk, mul_comm (((k^(-((Fintype.card ι : ℕ):ℝ)/2) : ℝ):ℂ))]
 
/-- Stationary phase for a fixed finite-dimensional nondegenerate diagonal
Hessian, with the original coefficient sequence differentiated as a symbol,
all fixed derivative orders and one constant per order for a compact family. -/
theorem uniform_stationarySymbol (d : ι → ℝ) (hd : ∀ i, d i ≠ 0)
    {P : Type*} [TopologicalSpace P] {S : Set P} (hS : IsCompact S)
    {a : P → SchwartzMap E ℂ} (ha : ContinuousOn a S) (N r : ℕ) :
    let b : ℝ := -((Fintype.card ι : ℕ):ℝ)/2
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ K : ℝ, 1 ≤ K →
      ‖iteratedDeriv r (fun k : ℝ => stationaryIntegral d (a p) k -
        leadingFactor d * ((k^b : ℝ):ℂ) *
          ∑ j ∈ Finset.range N, (((k⁻¹ : ℝ):ℂ)^j / (j.factorial:ℂ)) *
            rawMoment (quad (fun i => Real.pi^2/d i)) (𝓕⁻ (a p)) j) K‖ ≤
        C * K^(b-(N:ℝ)-r) := by
  dsimp only
  let b : ℝ := -((Fintype.card ι : ℕ):ℝ)/2
  let g : P → SchwartzMap E ℂ := fun p => 𝓕⁻ (a p)
  have hg : ContinuousOn g S := FourierTransform.continuous_fourierInv.comp_continuousOn ha
  obtain ⟨C,hC,hest⟩ := uniform_reciprocal_symbol (fun i => Real.pi^2/d i) hS hg b N r
  refine ⟨‖leadingFactor d‖*C,mul_nonneg (norm_nonneg _) hC,?_⟩
  intro p hp K hK
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let R (k : ℝ) : ℂ := ((k^b : ℝ):ℂ) *
    (pair (quad (fun i => Real.pi^2/d i)) (g p) k⁻¹ -
      ∑ j ∈ Finset.range N, (((k⁻¹:ℝ):ℂ)^j / (j.factorial:ℂ)) *
        rawMoment (quad (fun i => Real.pi^2/d i)) (g p) j)
  have he : (fun k : ℝ => stationaryIntegral d (a p) k -
      leadingFactor d * ((k^b : ℝ):ℂ) * ∑ j ∈ Finset.range N,
        (((k⁻¹:ℝ):ℂ)^j / (j.factorial:ℂ)) *
          rawMoment (quad (fun i => Real.pi^2/d i)) (g p) j) =ᶠ[𝓝 K]
      fun k => leadingFactor d * R k := by
    filter_upwards [Ioi_mem_nhds hk] with k hk'
    rw [reciprocal_pair d hd (a p) hk']
    unfold R
    ring
  rw [(he.iteratedDeriv r).eq_of_nhds,
    show (fun k => leadingFactor d * R k) = (fun k => leadingFactor d • R k) from rfl,
    iteratedDeriv_fun_const_smul_field]
  simp only [smul_eq_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (hest p hp K hK) (norm_nonneg _)).trans_eq (by ring)

end HearingTetrahedra.StationaryPhase.Diagonal
