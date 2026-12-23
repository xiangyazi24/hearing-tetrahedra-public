import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sums over integer points as integrals

A sum over integer points is the integral of the summand evaluated at the integer parts of the
coordinates.  After centering and scaling, the asymptotics of such a sum follow from dominated
convergence.
-/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace HearingTetrahedra.BridgeGerm

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Taking integer parts in all coordinates is measurable. -/
theorem measurable_floor_pi : Measurable fun (y : ι → ℝ) (j : ι) => ⌊y j⌋ :=
  measurable_pi_lambda _ fun j => Int.measurable_floor.comp (measurable_pi_apply j)

/-- Integer parts carry Lebesgue measure to counting measure. -/
theorem map_floor_volume :
    Measure.map (fun (y : ι → ℝ) (j : ι) => ⌊y j⌋) volume = Measure.count := by
  refine Measure.ext_of_singleton fun g => ?_
  rw [Measure.map_apply measurable_floor_pi (measurableSet_singleton g), Measure.count_singleton]
  have h : (fun (y : ι → ℝ) (j : ι) => ⌊y j⌋) ⁻¹' {g} =
      Set.pi Set.univ fun j => Set.Ico (g j : ℝ) (g j + 1) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Ico, funext_iff, Int.floor_eq_iff]
  rw [h, volume_pi_pi]
  simp

/-- A sum over integer points is an integral over the space. -/
theorem tsum_eq_lintegral_floor (Φ : (ι → ℤ) → ℝ≥0∞) :
    ∑' g, Φ g = ∫⁻ y : ι → ℝ, Φ fun j => ⌊y j⌋ := by
  rw [← lintegral_count, ← map_floor_volume, lintegral_map (measurable_of_countable _)
    measurable_floor_pi]

/-- Centering and scaling the coordinates of an integral. -/
theorem lintegral_center_scale {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) (c : ι → ℝ) {s : ι → ℝ}
    (hs : ∀ j, 0 < s j) :
    ∫⁻ y, f y = (∏ j, ENNReal.ofReal (s j)) * ∫⁻ y : ι → ℝ, f fun j => c j + s j * y j := by
  classical
  have hdet : Matrix.det (Matrix.diagonal s) ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_pos fun j _ => hs j).ne'
  have hm : Measurable (Matrix.toLin' (Matrix.diagonal s)) :=
    (LinearMap.continuous_on_pi _).measurable
  have hf' : Measurable fun y => f (c + y) := hf.comp (measurable_const_add c)
  rw [← lintegral_add_left_eq_self f c]
  conv_lhs => rw [← Real.smul_map_diagonal_volume_pi hdet]
  rw [lintegral_smul_measure, lintegral_map hf' hm, Matrix.det_diagonal,
    abs_of_pos (Finset.prod_pos fun j _ => hs j),
    ENNReal.ofReal_prod_of_nonneg fun j _ => (hs j).le, smul_eq_mul]
  congr 1
  refine lintegral_congr fun y => ?_
  congr 1
  funext j
  rw [Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

/-- Asymptotics of a sum over integer points by dominated convergence in scaled coordinates. -/
theorem tendsto_tsum_of_scaled {Φ : ℕ → (ι → ℤ) → ℝ≥0∞} {c s : ℕ → ι → ℝ}
    (hs : ∀ᶠ n in atTop, ∀ j, 0 < s n j) {bound G : (ι → ℝ) → ℝ≥0∞}
    (hb : ∀ᶠ n in atTop, ∀ y, Φ n (fun j => ⌊c n j + s n j * y j⌋) ≤ bound y)
    (hfin : ∫⁻ y, bound y ≠ ⊤)
    (hlim : ∀ᵐ y : ι → ℝ, Tendsto (fun n => Φ n fun j => ⌊c n j + s n j * y j⌋) atTop (𝓝 (G y))) :
    Tendsto (fun n => (∏ j, ENNReal.ofReal (s n j))⁻¹ * ∑' g, Φ n g) atTop (𝓝 (∫⁻ y, G y)) := by
  have hm (n : ℕ) : Measurable fun y : ι → ℝ => Φ n fun j => ⌊c n j + s n j * y j⌋ :=
    (measurable_of_countable (Φ n)).comp (measurable_floor_pi.comp (by fun_prop))
  have h := tendsto_lintegral_filter_of_dominated_convergence bound
    (Eventually.of_forall hm) (hb.mono fun n h => Eventually.of_forall h) hfin hlim
  refine h.congr' ?_
  filter_upwards [hs] with n hn
  have h1 := lintegral_center_scale
    (f := fun y : ι → ℝ => Φ n fun j => ⌊y j⌋)
    ((measurable_of_countable (Φ n)).comp measurable_floor_pi) (c n) hn
  have h2 : ∏ j, ENNReal.ofReal (s n j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (ENNReal.ofReal_pos.mpr (hn j)).ne'
  have h3 : ∏ j, ENNReal.ofReal (s n j) ≠ ⊤ := ENNReal.prod_ne_top fun j _ => ENNReal.ofReal_ne_top
  rw [tsum_eq_lintegral_floor, h1, ← mul_assoc, ENNReal.inv_mul_cancel h2 h3, one_mul]

/-- Rounding costs at most a bounded factor in a Gaussian weight. -/
theorem sq_floor_ge {N : ℕ} (hN : 0 < N) (c z : ℝ) :
    z ^ 2 / 2 - 1 ≤ ((⌊c + √N * z⌋ : ℝ) - c) ^ 2 / N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 := Int.floor_le (c + √N * z)
  have h2 := Int.lt_floor_add_one (c + √N * z)
  have h3 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt (by linarith)
  set f : ℝ := (⌊c + √N * z⌋ : ℝ)
  rw [le_div_iff₀ (by linarith)]
  set e := c + √N * z - f
  have h4 : f - c = √N * z - e := by
    simp only [e]
    ring
  have h5 : e ^ 2 ≤ 1 := by
    have h6 : 0 ≤ e := by linarith
    have h7 : e ≤ 1 := by linarith
    nlinarith
  have h8 : (√(N : ℝ) * z) ^ 2 = N * z ^ 2 := by rw [mul_pow, h3]
  rw [h4]
  nlinarith [sq_nonneg (√(N : ℝ) * z - 2 * e)]

/-- The rounding error vanishes after scaling. -/
theorem tendsto_floor_scaled (c : ℕ → ℝ) (z : ℝ) :
    Tendsto (fun N : ℕ => ((⌊c N + √N * z⌋ : ℝ) - c N) / √N) atTop (𝓝 z) := by
  have hsqrt : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => z - 1 / √(N : ℝ)) atTop (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
  · filter_upwards [hsqrt.eventually_gt_atTop 0] with N hN
    rw [le_div_iff₀ hN, sub_mul, one_div_mul_cancel hN.ne']
    linarith [Int.lt_floor_add_one (c N + √N * z)]
  · filter_upwards [hsqrt.eventually_gt_atTop 0] with N hN
    rw [div_le_iff₀ hN]
    linarith [Int.floor_le (c N + √N * z)]

/-- The squared rounded displacement converges after scaling. -/
theorem tendsto_sq_floor_scaled (c : ℕ → ℝ) (z : ℝ) :
    Tendsto (fun N : ℕ => ((⌊c N + √N * z⌋ : ℝ) - c N) ^ 2 / N) atTop (𝓝 (z ^ 2)) := by
  refine ((tendsto_floor_scaled c z).pow 2).congr fun N => ?_
  rw [div_pow, Real.sq_sqrt N.cast_nonneg]

/-- An integral of a product of a function of the first coordinate and one of the others. -/
theorem lintegral_first_mul_rest {n : ℕ} {f : ℝ → ℝ≥0∞} {h : (Fin n → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hh : Measurable h) :
    ∫⁻ y : Fin (n + 1) → ℝ, f (y 0) * h (fun j => y j.succ) = (∫⁻ x, f x) * ∫⁻ z, h z := by
  rw [← lintegral_prod_mul hf.aemeasurable hh.aemeasurable]
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).lintegral_comp
    (f := fun p : ℝ × (Fin n → ℝ) => f p.1 * h p.2)
    ((hf.comp measurable_fst).mul (hh.comp measurable_snd))
  exact h1

/-- Isotropic Gaussian weights have finite integral. -/
theorem lintegral_exp_neg_sum_sq_ne_top {n : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (-(b * ∑ j, z j ^ 2))) ≠ ⊤ := by
  have h1 : Integrable fun z : Fin n → ℝ => ∏ j, Real.exp (-b * z j ^ 2) :=
    Integrable.fintype_prod (f := fun _ s => Real.exp (-b * s ^ 2))
      fun _ => integrable_exp_neg_mul_sq hb
  have h2 (z : Fin n → ℝ) : Real.exp (-(b * ∑ j, z j ^ 2)) = ∏ j, Real.exp (-b * z j ^ 2) := by
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp only [neg_mul]
  simp_rw [h2]
  exact h1.lintegral_lt_top.ne

end HearingTetrahedra.BridgeGerm
