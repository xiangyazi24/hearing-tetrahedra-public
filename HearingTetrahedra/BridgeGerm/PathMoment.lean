import HearingTetrahedra.BridgeGerm.GaussianShift
import HearingTetrahedra.BridgeGerm.RecordIncrements
import HearingTetrahedra.BridgeReading.LineMoments

/-!
# Exponential moments of projected maxima of a long bridge

A bridge of integer length `N` is the Gaussian motion with its linear interpolation removed.  The
exponential of `√N` times a sum of projected maxima of the unit bridge has the law of a product of
suprema of exponentials of the long bridge.  Suprema over dyadic times and over rational times agree
almost surely, so each supremum can be split into the suprema over the unit cells `[j, j + 1)`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The vector representing the value at time `s`, in direction `x`, of the bridge of length `N`. -/
def pathVector (N s : ℝ) (x : V) : TimeSpace V := increment s 0 x - (s / N) • increment N 0 x

/-- The value at time `s`, in direction `x`, of the bridge of length `N`. -/
def value (N : ℝ) (x : V) (s : ℝ) (ω : BridgeSpace V) : ℝ := noise (timeBasis V) (pathVector N s x) ω

/-- Inner products of the vectors representing bridge values. -/
theorem inner_pathVector {N s w : ℝ} (hN : 0 < N) (hs : s ∈ Set.Icc 0 N) (hw : w ∈ Set.Icc 0 N)
    (x y : V) : ⟪pathVector N s x, pathVector N w y⟫ = 2 * (min s w - s * w / N) * ⟪x, y⟫ := by
  simp only [pathVector, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [inner_increment hs.1 le_rfl hw.1 le_rfl, inner_increment hs.1 le_rfl hN.le le_rfl,
    inner_increment hN.le le_rfl hw.1 le_rfl, inner_increment hN.le le_rfl hN.le le_rfl]
  simp only [min_eq_right hs.1, min_eq_left hw.1, min_eq_left hs.2, min_eq_right hw.2, min_self,
    min_eq_right hN.le, min_eq_left hN.le]
  field_simp
  ring

/-- The squared distance of two bridge vectors with the same direction. -/
theorem norm_sq_pathVector_sub {N s w : ℝ} (hN : 0 < N) (hs : s ∈ Set.Icc 0 N)
    (hw : w ∈ Set.Icc 0 N) (x : V) :
    ‖pathVector N s x - pathVector N w x‖ ^ 2 = 2 * (|s - w| - (s - w) ^ 2 / N) * ‖x‖ ^ 2 := by
  rw [@norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_pathVector hN hs hs, inner_pathVector hN hs hw, inner_pathVector hN hw hw,
    real_inner_self_eq_norm_sq, min_self, min_self]
  rcases le_total s w with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    field_simp
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    field_simp
    ring

variable [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
/-- Every value of the long bridge is measurable. -/
@[fun_prop]
theorem measurable_value (N : ℝ) (x : V) (s : ℝ) : Measurable (value N x s) :=
  measurable_noise _ _

omit [MeasurableSpace V] [BorelSpace V] in
/-- The unit bridge projected on a vector is the corresponding value. -/
theorem ae_inner_bridge (x : V) (s : ℝ) :
    ∀ᵐ ω ∂bridgeProb V, ⟪x, bridge s ω⟫ = value 1 x s ω := by
  have h3 := noise_sub (timeBasis V) (increment s 0 x) (s • increment 1 0 x)
  have h4 : ∀ᵐ ω ∂bridgeProb V, noise (timeBasis V) (s • increment 1 0 x) ω =
      s * noise (timeBasis V) (increment 1 0 x) ω := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul s (noise (timeBasis V) (increment 1 0 x))] with ω h
    rw [h, Pi.smul_apply, smul_eq_mul]
  filter_upwards [inner_motion_sub s 0 x, inner_motion_sub 1 0 x, h3, h4] with ω h1 h2 h3 h4
  rw [motion_zero, sub_zero] at h1 h2
  rw [value, pathVector, div_one, h3, h4, ← h1, ← h2, bridge, real_inner_comm, inner_sub_left,
    real_inner_smul_left]

/-- Rational times in the half-open unit interval. -/
abbrev UnitTime : Type := {q : ℚ // 0 ≤ q ∧ q < 1}

/-- The unit interval contains the time zero. -/
instance : Nonempty UnitTime := ⟨⟨0, le_rfl, one_pos⟩⟩

/-- The supremum over `[j, j + 1)` of the exponential of the projected bridge of length `N`. -/
def cell (N : ℝ) (x : V) (j : ℕ) (ω : BridgeSpace V) : ℝ≥0∞ :=
  ⨆ q : UnitTime, ENNReal.ofReal (Real.exp (value N x (j + (q : ℚ)) ω))

omit [MeasurableSpace V] [BorelSpace V] in
/-- Cell suprema are measurable. -/
@[fun_prop]
theorem measurable_cell (N : ℝ) (x : V) (j : ℕ) : Measurable (cell N x j) :=
  Measurable.iSup fun q => by fun_prop

/-- A value of the unit bridge is at most the maximum over dyadic times, almost surely. -/
theorem ae_value_le_lineMax (x : V) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ∀ᵐ ω ∂bridgeProb V, value 1 x s ω ≤ lineMax x ω := by
  let d : ℕ → ℝ := fun k => (⌊(2 : ℝ) ^ k * s⌋₊ : ℝ) / 2 ^ k
  have hd0 (k : ℕ) : 0 ≤ d k := by positivity
  have hds (k : ℕ) : d k ≤ s := by
    rw [div_le_iff₀ (by positivity), mul_comm s]
    exact Nat.floor_le (mul_nonneg (by positivity) hs.1)
  have hsd (k : ℕ) : s - d k ≤ 1 / 2 ^ k := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity), mul_comm s, add_comm]
    exact (Nat.lt_floor_add_one _).le
  have hmem (k : ℕ) : d k ∈ Set.Icc (0 : ℝ) 1 := ⟨hd0 k, (hds k).trans hs.2.le⟩
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hlim : Tendsto (fun k => pathVector 1 (d k) x) atTop (𝓝 (pathVector 1 s x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun k : ℕ => 2 * (1 / (2 : ℝ) ^ k) * ‖x‖ ^ 2) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
      simpa using (h.const_mul 2).mul_const (‖x‖ ^ 2)
    have h2 : Tendsto (fun k => ‖pathVector 1 (d k) x - pathVector 1 s x‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) h1
      rw [norm_sq_pathVector_sub one_pos (hmem k) hs', abs_of_nonpos (by linarith [hds k])]
      have h3 : -(d k - s) - (d k - s) ^ 2 / 1 ≤ 1 / 2 ^ k := by
        have := hsd k
        nlinarith [sq_nonneg (d k - s)]
      gcongr
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h3
  have hL := ((noise (timeBasis V)).continuous.tendsto _).comp hlim
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hle : ∀ᵐ ω ∂bridgeProb V, ∀ k, value 1 x (d k) ω ≤ lineMax x ω := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [ae_inner_bridge x (d k), ae_tendsto_lineGridMax x] with ω h1 h2
    have hlt : ⌊(2 : ℝ) ^ k * s⌋₊ < 2 ^ k := by
      rw [Nat.floor_lt (mul_nonneg (by positivity) hs.1)]
      push_cast
      nlinarith [hs.2, pow_pos (two_pos (α := ℝ)) k]
    have h3 := le_lineGridMax x (n := 2 ^ k) ⟨_, hlt⟩ ω
    push_cast at h3
    rw [← h1]
    exact h3.trans ((monotone_lineGridMax x ω).ge_of_tendsto h2 k)
  filter_upwards [hae, hle] with ω h1 h2
  exact le_of_tendsto h1 (Eventually.of_forall fun k => h2 (ns k))

/-- The exponential of a multiple of the dyadic maximum of the unit bridge is the supremum over
rational times, arranged in `N` cells. -/
theorem ae_exp_lineMax {N : ℕ} (hN : 0 < N) (x : V) :
    ∀ᵐ ω ∂bridgeProb V, ENNReal.ofReal (Real.exp (√N * lineMax x ω)) =
      ⨆ (j : Fin N) (q : UnitTime),
        ENNReal.ofReal (Real.exp (√N * value 1 x (((j : ℕ) + (q : ℚ)) / N) ω)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmem (j : Fin N) (q : UnitTime) : (((j : ℕ) : ℝ) + (q : ℚ)) / N ∈ Set.Ico (0 : ℝ) 1 := by
    have h1 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2.1
    have h2 : ((q : ℚ) : ℝ) < 1 := by exact_mod_cast q.2.2
    have h3 : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast j.2
    exact ⟨by positivity, by rw [div_lt_one hN']; linarith⟩
  have h1 : ∀ᵐ ω ∂bridgeProb V, ∀ (j : Fin N) (q : UnitTime),
      value 1 x (((j : ℕ) + (q : ℚ)) / N) ω ≤ lineMax x ω :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun q => ae_value_le_lineMax x (hmem j q)
  have h2 : ∀ᵐ ω ∂bridgeProb V, ∀ (k : ℕ) (i : Fin (2 ^ k)),
      ⟪x, bridge ((i : ℝ) / (2 ^ k : ℕ)) ω⟫ = value 1 x ((i : ℝ) / (2 ^ k : ℕ)) ω :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ae_inner_bridge x _
  filter_upwards [h1, h2, ae_tendsto_lineGridMax x] with ω h1 h2 h3
  apply le_antisymm
  · have hc : Tendsto (fun k => ENNReal.ofReal (Real.exp (√N * lineGridMax x (2 ^ k) ω))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (√N * lineMax x ω)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp (h3.const_mul _))
    refine le_of_tendsto hc (Eventually.of_forall fun k => ?_)
    have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, by positivity⟩⟩
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite
      (f := fun i : Fin (2 ^ k) => ⟪x, bridge ((i : ℝ) / (2 ^ k : ℕ)) ω⟫)
    rw [lineGridMax, ← hi, h2]
    have hp : (0 : ℚ) < (2 ^ k : ℕ) := by positivity
    let r : ℚ := (i : ℕ) / (2 ^ k : ℕ) * N
    have hr0 : 0 ≤ r := by positivity
    have hrN : r < N := by
      have h4 : ((i : ℕ) : ℚ) < (2 ^ k : ℕ) := by exact_mod_cast i.2
      have h5 : ((i : ℕ) : ℚ) / (2 ^ k : ℕ) < 1 := (div_lt_one hp).mpr h4
      have h6 : (0 : ℚ) < N := by exact_mod_cast hN
      change _ * _ < _
      nlinarith
    have hfl : ⌊r⌋₊ < N := (Nat.floor_lt hr0).mpr hrN
    let q : UnitTime := ⟨r - ⌊r⌋₊, sub_nonneg.mpr (Nat.floor_le hr0), by
      have := Nat.lt_floor_add_one r
      linarith⟩
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (j : Fin N) (q : UnitTime) =>
      ENNReal.ofReal (Real.exp (√N * value 1 x (((j : ℕ) + (q : ℚ)) / N) ω))) ⟨⌊r⌋₊, hfl⟩ q)
    congr 4
    simp only [q, r]
    push_cast
    field_simp
    ring
  · refine iSup₂_le fun j q => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_left (h1 j q) (Real.sqrt_nonneg _)

/-- A finite supremum over the first `N` cells as an indexed supremum. -/
theorem sup_range_eq_iSup (N : ℕ) (f : ℕ → ℝ≥0∞) : (Finset.range N).sup f = ⨆ j : Fin N, f j := by
  apply le_antisymm
  · exact Finset.sup_le fun j hj => le_iSup (fun j : Fin N => f j) ⟨j, Finset.mem_range.mp hj⟩
  · exact iSup_le fun j => Finset.le_sup (f := f) (Finset.mem_range.mpr j.2)

/-- The exponential moment of a sum of projected maxima of the unit bridge, in terms of the cell
suprema of the bridge of length `N`. -/
theorem lintegral_exp_lineMax {I : Type*} [Fintype I] {N : ℕ} (hN : 0 < N) (a : I → V) :
    ∫⁻ ω, ∏ i, ENNReal.ofReal (Real.exp (√N * lineMax (a i) ω)) ∂bridgeProb V =
      ∫⁻ ω, ∏ i, (Finset.range N).sup (fun j => cell N (a i) j ω) ∂bridgeProb V := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let κ := I × Fin N × UnitTime
  let τ : κ → ℝ := fun p => ((p.2.1 : ℕ) : ℝ) + (p.2.2 : ℚ)
  have hτ (p : κ) : τ p ∈ Set.Icc (0 : ℝ) N := by
    have h1 : (0 : ℝ) ≤ (p.2.2 : ℚ) := by exact_mod_cast p.2.2.2.1
    have h2 : ((p.2.2 : ℚ) : ℝ) < 1 := by exact_mod_cast p.2.2.2.2
    have h3 : ((p.2.1 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast p.2.1.2
    exact ⟨by positivity, by simp only [τ]; linarith⟩
  have hτ1 (p : κ) : τ p / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hτ p).1 hN'.le, (div_le_one hN').mpr (hτ p).2⟩
  let F : (κ → ℝ) → ℝ≥0∞ := fun x =>
    ∏ i, ⨆ (j : Fin N) (q : UnitTime), ENNReal.ofReal (Real.exp (x (i, j, q)))
  have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ =>
    Measurable.iSup fun j => Measurable.iSup fun q => by fun_prop
  have hgram := lintegral_noise_family_eq (timeBasis V) (timeBasis V)
    (fun p : κ => √N • pathVector 1 (τ p / N) (a p.1)) (fun p => pathVector N (τ p) (a p.1))
    (fun p r => by
      rw [real_inner_smul_left, real_inner_smul_right, inner_pathVector one_pos (hτ1 p) (hτ1 r),
        inner_pathVector hN' (hτ p) (hτ r), ← mul_assoc, Real.mul_self_sqrt hN'.le,
        min_div_div_right hN'.le]
      field_simp) hF
  calc _ = ∫⁻ ω, F (fun p => noise (timeBasis V) (√N • pathVector 1 (τ p / N) (a p.1)) ω)
        ∂bridgeProb V := by
        refine lintegral_congr_ae ?_
        have h1 : ∀ᵐ ω ∂bridgeProb V, ∀ i, _ := ae_all_iff.mpr fun i => ae_exp_lineMax hN (a i)
        have h2 : ∀ᵐ ω ∂bridgeProb V, ∀ p : κ,
            noise (timeBasis V) (√N • pathVector 1 (τ p / N) (a p.1)) ω =
              √N * value 1 (a p.1) (τ p / N) ω := by
          refine ae_all_iff.mpr fun p => ?_
          rw [map_smul]
          filter_upwards [Lp.coeFn_smul (√N) (noise (timeBasis V)
            (pathVector 1 (τ p / N) (a p.1)))] with ω h
          rw [h, Pi.smul_apply, smul_eq_mul, value]
        filter_upwards [h1, h2] with ω h3 h4
        simp only [F, h4]
        exact Finset.prod_congr rfl fun i _ => h3 i
    _ = _ := hgram
    _ = _ := by
        refine lintegral_congr fun ω => Finset.prod_congr rfl fun i _ => ?_
        rw [sup_range_eq_iSup]
        rfl

/-- The exponential moment as an exact finite sum over positions of the record cells. -/
theorem lintegral_exp_lineMax_eq_sum {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} (hN : 0 < N)
    (a : I → V) :
    ∫⁻ ω, ∏ i, ENNReal.ofReal (Real.exp (√N * lineMax (a i) ω)) ∂bridgeProb V =
      ∑ t : I → Fin N,
        ∫⁻ ω, ∏ i, record (fun j => cell N (a i) j ω) (t i) ∂bridgeProb V := by
  rw [lintegral_exp_lineMax hN]
  simp_rw [prod_sup_eq_sum_prod_record]
  exact lintegral_finsetSum _ fun t _ => Finset.measurable_fun_prod _ fun i _ =>
    measurable_record (fun k => measurable_cell _ _ k) _

end HearingTetrahedra.BridgeGerm
