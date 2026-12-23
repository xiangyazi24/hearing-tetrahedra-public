import HearingTetrahedra.BridgeGerm.AmplitudeLimit
import HearingTetrahedra.BridgeGerm.LatticeIntegral
import HearingTetrahedra.BridgeGerm.LineMoment

/-!
# The contribution of one anchor

The constant of one anchor is the squared length of its direction.  It is found by comparing the
sum over the position of a single anchor with the explicit exponential moments of one projected
maximum.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The rate of a single anchor. -/
theorem rate_unit {N : ℕ} (hN : 0 < N) (x : V) {t : ℕ} (ht : t ≤ N) :
    rate N (fun _ : Unit => x) (fun _ => t) =
      ‖x‖ ^ 2 * N / 4 - ‖x‖ ^ 2 * (((t : ℝ) - N / 2) ^ 2 / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (t : ℝ) ∈ Set.Icc (0 : ℝ) N := ⟨t.cast_nonneg, by exact_mod_cast ht⟩
  rw [rate, score, Fintype.sum_unique, ← real_inner_self_eq_norm_sq, inner_pathVector hN0 hm hm,
    min_self, real_inner_self_eq_norm_sq]
  field_simp
  ring

variable [MeasurableSpace V] [BorelSpace V]

/-- The summand of the single-anchor sum, indexed by all integers. -/
def singleTerm (x : V) (N : ℕ) (g : Unit → ℤ) : ℝ≥0∞ :=
  if 0 ≤ g () ∧ g () < N then
    ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2 * N / 4))) *
      ∫⁻ ω, ∏ _i : Unit, record (fun j => cell N x j ω) (g ()).toNat ∂bridgeProb V
  else 0

/-- The normalized exponential moment is the sum of the single-anchor terms. -/
theorem tsum_singleTerm {x : V} {N : ℕ} (hN : 0 < N) :
    ∑' g, singleTerm x N g = ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2 * N / 4))) *
      ∫⁻ ω, ENNReal.ofReal (Real.exp (√N * lineMax x ω)) ∂bridgeProb V := by
  have h := lintegral_exp_lineMax_eq_sum hN (fun _ : Unit => x)
  simp only [Finset.univ_unique, Finset.prod_singleton] at h
  rw [h, Finset.mul_sum]
  let e : (Unit → Fin N) → Unit → ℤ := fun t _ => ((t () : ℕ) : ℤ)
  have he : Function.Injective e := fun s t hst => by
    funext i
    have h1 := congrFun hst ()
    simp only [e] at h1
    exact Fin.ext (by exact_mod_cast h1)
  have hsupp : Function.support (singleTerm x N) ⊆ Set.range e := by
    intro g hg
    have h1 : 0 ≤ g () ∧ g () < N := by
      by_contra h2
      exact hg (if_neg h2)
    refine ⟨fun _ => ⟨(g ()).toNat, by omega⟩, ?_⟩
    funext i
    change (((g ()).toNat : ℕ) : ℤ) = g ()
    omega
  rw [← he.tsum_eq hsupp, tsum_fintype]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 := (t ()).2
  rw [singleTerm, if_pos (by simp only [e]; omega)]
  simp [e]

/-- **The contribution of one anchor is the squared length of its direction.** -/
theorem anchorConst_eq {x : V} (hx : x ≠ 0) : anchorConst x = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set r := ‖x‖ with hrdef
  obtain ⟨C, hC, hCle⟩ := exists_amplitude_le fun _ : Unit => x
  have hterm {N : ℕ} (hN : 0 < N) {g : Unit → ℤ} (hg : 0 ≤ g () ∧ g () < N) :
      singleTerm x N g = ENNReal.ofReal (Real.exp (-(r ^ 2 * (((g () : ℝ) - N / 2) ^ 2 / N)))) *
        amplitude N (fun _ : Unit => x) fun _ => (g ()).toNat := by
    have hc : (((g ()).toNat : ℕ) : ℝ) = (g () : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hg.1
    rw [singleTerm, if_pos hg, lintegral_prod_record_eq N (fun _ : Unit => x)
      (fun _ => (g ()).toNat), rate_unit hN x (by omega), hc, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  have hsqrt : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hgauss {b : ℝ} (hb : 0 < b) : ∫⁻ y : Unit → ℝ, ENNReal.ofReal (Real.exp (-(b * y () ^ 2))) =
      ENNReal.ofReal √(Real.pi / b) := by
    rw [← lintegral_exp_neg_mul_sq hb]
    exact (volume_preserving_funUnique Unit ℝ).lintegral_comp
      (f := fun s : ℝ => ENNReal.ofReal (Real.exp (-(b * s ^ 2)))) (by fun_prop)
  have hlim := tendsto_tsum_of_scaled (Φ := singleTerm x)
    (c := fun N _ => (N : ℝ) / 2) (s := fun N _ => √(N : ℝ))
    (bound := fun y => ENNReal.ofReal (Real.exp (r ^ 2)) * C *
      ENNReal.ofReal (Real.exp (-(r ^ 2 / 2 * y () ^ 2))))
    (G := fun y => anchorConst x * ENNReal.ofReal (Real.exp (-(r ^ 2 * y () ^ 2))))
    ((hsqrt.eventually_gt_atTop 0).mono fun N h _ => h) ?_ ?_ ?_
  · have hprod (N : ℕ) : (∏ _j : Unit, ENNReal.ofReal √(N : ℝ)) = ENNReal.ofReal √N := by simp
    have h2 := (tendsto_lintegral_exp_lineMax hx).congr' (f₂ := fun N : ℕ =>
        (∏ _j : Unit, ENNReal.ofReal √(N : ℝ))⁻¹ * ∑' g, singleTerm x N g) (by
      filter_upwards [eventually_gt_atTop 0] with N hN
      rw [hprod, tsum_singleTerm hN])
    have h3 := tendsto_nhds_unique hlim h2
    rw [lintegral_const_mul _ (by fun_prop), hgauss (by positivity : 0 < r ^ 2)] at h3
    have h4 : √(Real.pi / r ^ 2) = √Real.pi / r := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hr.le]
    have h5 : 0 < √Real.pi / r := div_pos (Real.sqrt_pos.mpr Real.pi_pos) hr
    rw [h4] at h3
    have h6 : ENNReal.ofReal (r * √Real.pi) =
        ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (√Real.pi / r) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    rw [h6] at h3
    exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr h5).ne' ENNReal.ofReal_ne_top).mp h3
  · filter_upwards [eventually_gt_atTop 0] with N hN y
    by_cases hg : 0 ≤ ⌊(N : ℝ) / 2 + √N * y ()⌋ ∧ ⌊(N : ℝ) / 2 + √N * y ()⌋ < N
    · rw [hterm hN hg, mul_comm, mul_right_comm]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_comm]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
        (hCle _ _ fun _ => by omega)
      nlinarith [sq_floor_ge hN ((N : ℝ) / 2) (y ()), sq_nonneg r]
    · rw [singleTerm, if_neg hg]
      exact zero_le
  · rw [lintegral_const_mul _ (by fun_prop), hgauss (by positivity : 0 < r ^ 2 / 2)]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) ENNReal.ofReal_ne_top
  · refine Eventually.of_forall fun y => ?_
    have hgap (d : ℕ) : ∀ᶠ N : ℕ in atTop, (d : ℤ) ≤ ⌊(N : ℝ) / 2 + √N * y ()⌋ ∧
        ⌊(N : ℝ) / 2 + √N * y ()⌋ + d < N := by
      filter_upwards [hsqrt.eventually_ge_atTop (2 * |y ()| + 2), hsqrt.eventually_gt_atTop d,
        hsqrt.eventually_ge_atTop 1] with N h1 h2 h3
      have h4 : √(N : ℝ) * √N = N := Real.mul_self_sqrt N.cast_nonneg
      have h5 := abs_le.mp (le_refl |y ()|)
      have h6 : √(N : ℝ) ≤ N / 2 - √N * |y ()| := by nlinarith
      have h7 : -(√(N : ℝ) * |y ()|) ≤ √N * y () := by nlinarith
      have h8 : √(N : ℝ) * y () ≤ √N * |y ()| := by nlinarith
      constructor
      · rw [Int.le_floor]
        push_cast
        linarith
      · have h9 := Int.floor_le ((N : ℝ) / 2 + √N * y ())
        have h10 : ((⌊(N : ℝ) / 2 + √N * y ()⌋ + d : ℤ) : ℝ) < (N : ℤ) := by
          push_cast
          linarith
        exact_mod_cast h10
    let t : ℕ → Unit → ℕ := fun N _ => ⌊(N : ℝ) / 2 + √N * y ()⌋.toNat
    have hsep : Separates (fun N => N) t := fun d => by
      filter_upwards [hgap d] with N h
      refine ⟨fun _ => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
      simp only [t]
      omega
    have hsq := tendsto_sq_floor_scaled (fun N => (N : ℝ) / 2) (y ())
    have hamp := tendsto_amplitude (fun _ : Unit => x) (fun _ => hx) tendsto_id hsep
      (F := fun N => r ^ 2 * N / 4) (D := r ^ 2 * (y () ^ 2 + 1)) (by
        filter_upwards [eventually_gt_atTop 0] with N hN s hs
        have h1 := rate_unit hN x (hs ()).le
        change rate N (fun _ : Unit => x) (fun _ => s ()) ≤ _
        rw [h1]
        have : 0 ≤ r ^ 2 * (((s () : ℝ) - N / 2) ^ 2 / N) := by positivity
        linarith) (by
        filter_upwards [eventually_gt_atTop 0, hgap 0,
          hsq.eventually (gt_mem_nhds (lt_add_one _))] with N hN h1 h2
        have hc : ((⌊(N : ℝ) / 2 + √N * y ()⌋.toNat : ℕ) : ℝ) = (⌊(N : ℝ) / 2 + √N * y ()⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by simpa using h1.1)
        change _ ≤ rate N (fun _ : Unit => x) (fun _ => ⌊(N : ℝ) / 2 + √N * y ()⌋.toNat)
        rw [rate_unit hN x (by omega), hc]
        have := mul_le_mul_of_nonneg_left h2.le (sq_nonneg r)
        linarith)
    simp only [Finset.univ_unique, Finset.prod_singleton] at hamp
    have hexp : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.exp
        (-(r ^ 2 * (((⌊(N : ℝ) / 2 + √N * y ()⌋ : ℝ) - N / 2) ^ 2 / N))))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (-(r ^ 2 * y () ^ 2))))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp (hsq.const_mul (r ^ 2)).neg)
    have h := ENNReal.Tendsto.mul hexp (Or.inr (anchorConst_ne_top x)) hamp
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_comm]
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hgap 0] with N hN h1
    exact (hterm hN (g := fun _ => ⌊(N : ℝ) / 2 + √N * y ()⌋) ⟨by simpa using h1.1, by omega⟩).symm

end HearingTetrahedra.BridgeGerm
